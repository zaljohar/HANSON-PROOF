import Boffa.RecordRanks
import Boffa.GraphHomogeneity

/-!
# Collecting supported-subset records into an actual color label

The record family is small by the cumulative-hierarchy argument in
`RecordRanks`. We therefore collect its realized codes into an actual `ZFSet`
`H`, prove `rank H ≤ γ_u < γ_tail(u)`, and construct an actual graph vertex
of color `(tail(u), H)`. With the trimmed support appended to that vertex,
the resulting tuple lies in `U_tail(u)` and decodes to the given supported
subset of input tuples.

No rank-map, smallness, graph-homogeneity, color-availability, or tag-vertex
existence premise is assumed. Support invariance of the subset is an explicit
hypothesis. These are ambient set-code and graph theorems; they do not prove
Lemma 2 or identify every internal subset of a model with such a supported
ambient subset.
-/

namespace Boffa.RecordCollection

universe u

abbrev Vertex := IndexedGraph.Vertex IndexedGraph.RankedLabel.{u}
abbrev Record := TupleRecords.ListRecord (IndexedGraph.Color IndexedGraph.RankedLabel.{u})

/-- All input lists in the specified actual graph region. -/
def Inputs (v : IndexedGraph.Index) : Set (List Vertex.{u}) :=
  TupleRecords.ListsIn (IndexedGraph.U IndexedGraph.RankedLabel v)

/-- The actual records realized by the subset relative to the fixed support. -/
noncomputable def realizedRecords (b : List Vertex.{u}) (Y : Set (List Vertex.{u})) :
    Set Record.{u} :=
  Boffa.recordSet (TupleRecords.listRecord StagedGraph.color StagedGraph.Adj) b Y

/-- Collect the actual set codes of realized records. The required smallness
instance is proved in `RecordRanks`, not supplied by the caller. -/
noncomputable def collection (b : List Vertex.{u}) (Y : Set (List Vertex.{u})) : ZFSet.{u} :=
  ZFSet.range fun r : realizedRecords b Y => RecordRanks.recordCode r.val

/-- Injectivity of the concrete record code gives exact membership recovery. -/
theorem code_mem_collection_iff (b : List Vertex.{u}) (Y : Set (List Vertex.{u}))
    (r : Record.{u}) :
    RecordRanks.recordCode r ∈ collection b Y ↔ r ∈ realizedRecords b Y := by
  constructor
  · intro hr
    obtain ⟨s, hs⟩ := ZFSet.mem_range.mp hr
    have hsr : s.val = r := RecordRanks.recordCode_injective hs
    exact hsr ▸ s.property
  · intro hr
    exact ZFSet.mem_range.mpr ⟨⟨r, hr⟩, rfl⟩

/-- The collection has rank at most the input bound. The support is arbitrary:
its colors are omitted from the concrete records. -/
theorem rank_collection_le (v : IndexedGraph.Index) (b : List Vertex.{u})
    (Y : Set (List Vertex.{u})) (hYU : Y ⊆ Inputs v) :
    ZFSet.rank (collection b Y) ≤ IndexedGraph.rankBound v := by
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨r, rfl⟩ := ZFSet.mem_range.mp hz
  obtain ⟨x, hx, hxr⟩ := r.property
  change ZFSet.rank (RecordRanks.recordCode r.val) < IndexedGraph.rankBound v
  rw [← hxr]
  exact RecordRanks.rank_recordCode_of_inputs v x b (hYU hx)

/-- The same collection is an allowed label at the tail index. -/
noncomputable def collectionLabel (v : IndexedGraph.Index) (b : List Vertex.{u})
    (Y : Set (List Vertex.{u})) (hYU : Y ⊆ Inputs v) :
    IndexedGraph.RankedLabel.{u} (IndexedGraph.tailIndex v) :=
  ⟨collection b Y, (rank_collection_le v b Y hYU).trans_lt
    (RecordRanks.rankBound_lt_tail v)⟩

/-- An actual staged vertex has the constructed collection as its label. -/
theorem exists_collection_vertex (v : IndexedGraph.Index) (b : List Vertex.{u})
    (Y : Set (List Vertex.{u})) (hYU : Y ⊆ Inputs v) :
    ∃ z : Vertex.{u},
      StagedGraph.color z = ⟨IndexedGraph.tailIndex v, collectionLabel v b Y hYU⟩ ∧
        z ∈ IndexedGraph.U IndexedGraph.RankedLabel (IndexedGraph.tailIndex v) := by
  obtain ⟨z, hz⟩ := IndexedGraph.exists_vertex_of_color
    (⟨IndexedGraph.tailIndex v, collectionLabel v b Y hYU⟩ :
      IndexedGraph.Color IndexedGraph.RankedLabel.{u})
  refine ⟨z, hz, ?_⟩
  change IndexedGraph.belowColor (IndexedGraph.tailIndex v) (StagedGraph.color z)
  rw [hz]
  exact fun _ => le_rfl

/-- Actual graph homogeneity and support trimming identify membership in the
collected set of codes with membership in the supported subset. -/
theorem mem_tail_collection_iff (v : IndexedGraph.Index) (b : List Vertex.{u})
    (Y : Set (List Vertex.{u})) (hYU : Y ⊆ Inputs v)
    (hY : TupleRecords.ListSupported StagedGraph.color StagedGraph.Adj b Y)
    (x : List Vertex.{u}) (hx : x ∈ Inputs v) :
    RecordRanks.recordCode
        (TupleRecords.listRecord StagedGraph.color StagedGraph.Adj x
          (RecordRegions.trimToTail v b)) ∈
        collection (RecordRegions.trimToTail v b) Y ↔ x ∈ Y := by
  exact (code_mem_collection_iff (RecordRegions.trimToTail v b) Y _).trans
    (RecordRegions.mem_tail_recordSet_iff v b Y hYU hY x hx)

/-- The total raw decoder. A nonempty code supplies a tag vertex and a support
tuple; an invalid tag index or an empty code decodes to the empty set. -/
noncomputable def decodeRaw (v : IndexedGraph.Index) :
    List Vertex.{u} → Set (List Vertex.{u}) := by
  classical
  exact fun code => match code with
    | [] => ∅
    | z :: b =>
        if IndexedGraph.index z = IndexedGraph.tailIndex v then
          {x | x ∈ Inputs v ∧
            RecordRanks.recordCode
              (TupleRecords.listRecord StagedGraph.color StagedGraph.Adj x b) ∈
                (StagedGraph.color z).2.val}
        else ∅

@[simp] theorem decodeRaw_nil (v : IndexedGraph.Index) :
    decodeRaw.{u} v [] = ∅ := rfl

theorem decodeRaw_cons_of_index (v : IndexedGraph.Index) (z : Vertex.{u})
    (b : List Vertex.{u}) (hz : IndexedGraph.index z = IndexedGraph.tailIndex v) :
    decodeRaw v (z :: b) =
      {x | x ∈ Inputs v ∧
        RecordRanks.recordCode
          (TupleRecords.listRecord StagedGraph.color StagedGraph.Adj x b) ∈
            (StagedGraph.color z).2.val} := by
  simp only [decodeRaw, if_pos hz]

theorem decodeRaw_cons_of_invalid_index (v : IndexedGraph.Index) (z : Vertex.{u})
    (b : List Vertex.{u}) (hz : IndexedGraph.index z ≠ IndexedGraph.tailIndex v) :
    decodeRaw v (z :: b) = ∅ := by
  simp only [decodeRaw, if_neg hz]

/-- Every decoded subset is a subset of the intended input region. -/
theorem decodeRaw_subset_inputs (v : IndexedGraph.Index) (code : List Vertex.{u}) :
    decodeRaw v code ⊆ Inputs v := by
  classical
  cases code with
  | nil => exact Set.empty_subset _
  | cons z b =>
      by_cases hz : IndexedGraph.index z = IndexedGraph.tailIndex v
      · rw [decodeRaw_cons_of_index v z b hz]
        exact fun _ hx => hx.1
      · rw [decodeRaw_cons_of_invalid_index v z b hz]
        exact Set.empty_subset _

/-- Every supported subset of input-region lists has a single finite code
consisting entirely of tail-region vertices. The code is the actual tag
vertex followed by the support with invisible entries removed. -/
theorem exists_code_of_supported (v : IndexedGraph.Index) (b : List Vertex.{u})
    (Y : Set (List Vertex.{u})) (hYU : Y ⊆ Inputs v)
    (hY : TupleRecords.ListSupported StagedGraph.color StagedGraph.Adj b Y) :
    ∃ code : List Vertex.{u}, code ∈ Inputs (IndexedGraph.tailIndex v) ∧
      decodeRaw v code = Y := by
  let c : List Vertex.{u} := RecordRegions.trimToTail v b
  obtain ⟨z, hzcolor, hzregion⟩ := exists_collection_vertex v c Y hYU
  have hzindex : IndexedGraph.index z = IndexedGraph.tailIndex v := by
    change (StagedGraph.color z).1 = _
    rw [hzcolor]
  have hzlabel : (StagedGraph.color z).2.val = collection c Y := by
    rw [hzcolor]
    rfl
  refine ⟨z :: c, ?_, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hzregion
    · exact RecordRegions.trimToTail_in_region v b w hw
  · rw [decodeRaw_cons_of_index v z c hzindex, hzlabel]
    ext x
    constructor
    · rintro ⟨hx, hm⟩
      exact (mem_tail_collection_iff v b Y hYU hY x hx).mp hm
    · intro hx
      exact ⟨hYU hx, (mem_tail_collection_iff v b Y hYU hY x (hYU hx)).mpr hx⟩

end Boffa.RecordCollection
