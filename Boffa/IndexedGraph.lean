import Boffa.StagedGraph
import Boffa.GraphCombinatorics
import Mathlib.SetTheory.ZFC.Rank

/-!
# The manuscript's sequence-indexed graph regions

The color indices are strictly increasing sequences of natural numbers.
A color pairs an index with a label from a specified family. Nonempty label
fibers suffice to prove the manuscript's color-availability claim using the
explicit pointwise-minimum witness. The actual finite-stage graph then gives
the exact possible-neighbor characterization, neighborhood separation, and
injectivity of the literal repeated-tuple encoding without an abstract
color-availability or graph-existence hypothesis.

The final section instantiates labels with ambient `ZFSet` values of rank
below `ω * (v(0) + 2)`. This is an external combinatorial/rank component. It
does not identify `ZFSet` with the possibly nonstandard ground model `W`, or
replace internal finite tuples and construction stages with external ones.
-/

namespace Boffa.IndexedGraph

universe u

/-- The strictly increasing natural-number sequences indexing the colors. -/
abbrev Index := {v : ℕ → ℕ // Boffa.StrictSequence v}

/-- The tail is again an allowed color index. -/
def tailIndex (u : Index) : Index :=
  ⟨Boffa.tail u.val, Boffa.strict_tail u.val u.property⟩

/-- A color consists of its sequence index and its dependent label. -/
abbrev Color (Label : Index → Type u) := Σ v : Index, Label v

/-- Color compatibility is exactly the two inequalities in the manuscript. -/
def compatible {Label : Index → Type u} (a b : Color Label) : Prop :=
  Boffa.Compatible a.1.val b.1.val

theorem compatible_symm {Label : Index → Type u} :
    Symmetric (@compatible Label) := by
  intro a b h
  exact ⟨h.2, h.1⟩

/-- The actual finite-stage graph on these colors. -/
abbrev Vertex (Label : Index → Type u) :=
  StagedGraph.Vertex (@compatible Label)

/-- The sequence index of a concrete graph vertex. -/
def index {Label : Index → Type u} (v : Vertex Label) : Index :=
  (StagedGraph.color v).1

/-- The color condition selecting the region at index `u`. -/
def belowColor {Label : Index → Type u} (u : Index) (c : Color Label) : Prop :=
  Boffa.pointwiseLE c.1.val u.val

/-- The paper's region `U_u`, as a set of concrete graph vertices. -/
def U (Label : Index → Type u) (u : Index) : Set (Vertex Label) :=
  {v | belowColor u (StagedGraph.color v)}

/-- The subtype of actual vertices belonging to the region `U_u`. -/
abbrev Region (Label : Index → Type u) (u : Index) :=
  StagedGraph.Region (@compatible Label) (belowColor u)

theorem mem_U_iff {Label : Index → Type u} (u : Index) (v : Vertex Label) :
    v ∈ U Label u ↔ Boffa.pointwiseLE (index v).val u.val := Iff.rfl

/-- The input region is contained in the tail region. -/
theorem U_subset_tail (Label : Index → Type u) (u : Index) :
    U Label u ⊆ U Label (tailIndex u) := by
  intro v hv n
  exact (hv n).trans (Boffa.le_tail u.val u.property n)

/-- Every color is actually realized, even at stage zero. -/
theorem exists_vertex_of_color {Label : Index → Type u} (c : Color Label) :
    ∃ v : Vertex Label, StagedGraph.color v = c := by
  classical
  refine ⟨StagedGraph.makeVertex 0 c ∅ 0 ?_ ?_, ?_⟩
  · intro v hv
    simp at hv
  · intro v hv
    simp at hv
  · exact StagedGraph.color_makeVertex ..

/-- The index `min(u,v)` supplies an available input color compatible with
any color whose index lies below the tail of `u`. -/
theorem available_color_below {Label : Index → Type u}
    [∀ v, Nonempty (Label v)] (u : Index) (c : Color Label)
    (hc : belowColor (tailIndex u) c) :
    ∃ d : Color Label, belowColor u d ∧ compatible d c := by
  obtain ⟨w, hw, hwu, hwc⟩ := Boffa.exists_compatible_below
    u.val c.1.val u.property c.1.property hc
  obtain ⟨label⟩ := (inferInstance : Nonempty (Label ⟨w, hw⟩))
  exact ⟨⟨⟨w, hw⟩, label⟩, hwu, hwc⟩

/-- Any actual adjacency to an input vertex forces the other vertex into
the tail region. This direction needs no assumption about available labels. -/
theorem mem_tail_of_adj_input {Label : Index → Type u} (u : Index)
    {x v : Vertex Label} (hx : x ∈ U Label u) (hxv : StagedGraph.Adj x v) :
    v ∈ U Label (tailIndex u) := by
  have hcomp : compatible (StagedGraph.color v) (StagedGraph.color x) :=
    StagedGraph.compatible_of_adj compatible_symm
      ((StagedGraph.adj_symm x v).mp hxv)
  exact Boffa.compatible_below_implies_below_tail
    u.val (index v).val (index x).val hx hcomp

/-- Exact possible-neighbor characterization for the constructed graph. -/
theorem exists_neighbor_in_U_iff {Label : Index → Type u}
    [∀ v, Nonempty (Label v)] (u : Index) (v : Vertex Label) :
    (∃ x : Vertex Label, x ∈ U Label u ∧ StagedGraph.Adj x v) ↔
      v ∈ U Label (tailIndex u) := by
  constructor
  · rintro ⟨x, hx, hxv⟩
    exact mem_tail_of_adj_input u hx hxv
  · intro hv
    obtain ⟨c, hc, hcomp⟩ := available_color_below u (StagedGraph.color v) hv
    obtain ⟨x, hxcolor, hxv⟩ := StagedGraph.exists_neighbor_of_color c v hcomp
    refine ⟨x, ?_, hxv⟩
    change belowColor u (StagedGraph.color x)
    rwa [hxcolor]

/-- A vertex outside `U_tail(u)` cannot equal or neighbor an input vertex.
This is the exact invisibility fact used to trim finite supporting tuples. -/
theorem outside_tail_invisible {Label : Index → Type u} (u : Index)
    {x v : Vertex Label} (hx : x ∈ U Label u)
    (hv : v ∉ U Label (tailIndex u)) :
    x ≠ v ∧ ¬ StagedGraph.Adj x v := by
  constructor
  · intro heq
    apply hv
    rw [← heq]
    exact U_subset_tail Label u hx
  · exact fun h => hv (mem_tail_of_adj_input u hx h)

/-- Adjacency between the input and target region subtypes. -/
def regionAdj {Label : Index → Type u} (u : Index)
    (x : Region Label u) (v : Region Label (tailIndex u)) : Prop :=
  StagedGraph.Adj x.val v.val

/-- Every vertex of the tail region has an actual neighbor in the input region. -/
theorem region_neighbor_nonempty {Label : Index → Type u}
    [∀ v, Nonempty (Label v)] (u : Index) (v : Region Label (tailIndex u)) :
    ∃ x : Region Label u, regionAdj u x v :=
  StagedGraph.region_neighbor_nonempty (belowColor u) (belowColor (tailIndex u))
    (available_color_below u) v

/-- Distinct tail-region vertices have different input-region neighborhoods. -/
theorem region_neighborhood_separating {Label : Index → Type u}
    [∀ v, Nonempty (Label v)] (u : Index) :
    Boffa.NeighborhoodSeparating (regionAdj (Label := Label) u) :=
  StagedGraph.region_neighborhood_separating (belowColor u) (belowColor (tailIndex u))
    (available_color_below u)

/-- The literal variable-length code is injective on this concrete graph.
The graph and compatible colors are constructed; neither is an input premise. -/
theorem encoding_injective {Label : Index → Type u}
    [∀ v, Nonempty (Label v)] (u : Index) :
    Function.Injective (Boffa.encodeNeighborhoodList (regionAdj (Label := Label) u)) :=
  StagedGraph.region_encoding_injective (belowColor u) (belowColor (tailIndex u))
    (available_color_below u)

/-! ## Ambient rank-bounded labels

This example discharges label nonemptiness for the actual displayed rank
bound. It is not a replacement for interpreting the construction in `W`.
-/

/-- The manuscript's bound `γ_(v(0)) = ω * (v(0) + 2)`. -/
noncomputable def rankBound (v : Index) : Ordinal.{u} :=
  Ordinal.omega0 * ((v.val 0 + 2 : ℕ) : Ordinal.{u})

theorem rankBound_pos (v : Index) : (0 : Ordinal.{u}) < rankBound v := by
  apply Ordinal.mul_pos Ordinal.omega0_pos
  exact_mod_cast (show 0 < v.val 0 + 2 by omega)

/-- Ambient labels of precisely the rank prescribed in the graph definition. -/
def RankedLabel (v : Index) := {d : ZFSet.{u} // ZFSet.rank d < rankBound v}

/-- The empty set supplies a label at every color index. -/
instance rankedLabel_nonempty (v : Index) : Nonempty (RankedLabel.{u} v) :=
  ⟨⟨∅, by simpa using rankBound_pos.{u} v⟩⟩

/-- No free label-availability hypothesis remains for the rank-bounded colors. -/
theorem ranked_encoding_injective (u : Index) :
    Function.Injective
      (Boffa.encodeNeighborhoodList (regionAdj (Label := RankedLabel.{u}) u)) :=
  encoding_injective u

end Boffa.IndexedGraph
