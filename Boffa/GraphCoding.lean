import Boffa.RecordCollection

/-!
# The actual two graph coding maps on the intended tuple types

Both maps now use exactly `X_u = List (Region u)`. The injection is the
literal repeated-neighborhood encoding. The decoder is the actual rank-coded
vertex/support decoder. Its range theorem covers every subset with a finite
graph support. It does not assert that all ambient subsets have a support,
or that all internal subsets of the eventual model have supported pullbacks.
-/

namespace Boffa.GraphCoding

universe u

abbrev Vertex := RecordCollection.Vertex.{u}
abbrev X (v : IndexedGraph.Index) := List (IndexedGraph.Region IndexedGraph.RankedLabel.{u} v)

def toRaw {v : IndexedGraph.Index} (x : X.{u} v) : List Vertex.{u} :=
  x.map Subtype.val

theorem toRaw_injective (v : IndexedGraph.Index) :
    Function.Injective (@toRaw.{u} v) :=
  List.map_injective_iff.mpr Subtype.val_injective

theorem toRaw_in_inputs {v : IndexedGraph.Index} (x : X.{u} v) :
    toRaw x ∈ RecordCollection.Inputs v := by
  intro w hw
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
  exact z.property

theorem exists_toRaw (v : IndexedGraph.Index) (xs : List Vertex.{u})
    (hxs : xs ∈ RecordCollection.Inputs v) :
    ∃ x : X.{u} v, toRaw x = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
      have hx := hxs x (by simp)
      have htail : xs ∈ RecordCollection.Inputs v := fun y hy => hxs y (by simp [hy])
      obtain ⟨ys, hys⟩ := ih htail
      exact ⟨⟨x, hx⟩ :: ys, by simpa [toRaw] using congrArg (List.cons x) hys⟩

def encode (v : IndexedGraph.Index) : X.{u} (IndexedGraph.tailIndex v) → Set (X.{u} v) :=
  Boffa.encodeNeighborhoodList (IndexedGraph.regionAdj v)

theorem encode_injective (v : IndexedGraph.Index) : Function.Injective (encode.{u} v) :=
  IndexedGraph.ranked_encoding_injective v

noncomputable def decode (v : IndexedGraph.Index)
    (code : X.{u} (IndexedGraph.tailIndex v)) : Set (X.{u} v) :=
  {x | toRaw x ∈ RecordCollection.decodeRaw v (toRaw code)}

/-- An actual code exists for every subset whose raw tuple image has the
specified finite support. All graph, record, and rank hypotheses have been
discharged by the preceding construction. -/
theorem exists_decode_of_supported (v : IndexedGraph.Index)
    (b : List Vertex.{u}) (Y : Set (X.{u} v))
    (hY : TupleRecords.ListSupported StagedGraph.color StagedGraph.Adj b (toRaw '' Y)) :
    ∃ code : X.{u} (IndexedGraph.tailIndex v), decode v code = Y := by
  have hYU : toRaw '' Y ⊆ RecordCollection.Inputs v := by
    rintro _ ⟨x, _, rfl⟩
    exact toRaw_in_inputs x
  obtain ⟨raw, hraw, hdecode⟩ := RecordCollection.exists_code_of_supported v b (toRaw '' Y) hYU hY
  obtain ⟨code, hcode⟩ := exists_toRaw (IndexedGraph.tailIndex v) raw hraw
  refine ⟨code, ?_⟩
  ext x
  change toRaw x ∈ RecordCollection.decodeRaw v (toRaw code) ↔ x ∈ Y
  rw [hcode, hdecode]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact toRaw_injective v hyx ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end Boffa.GraphCoding
