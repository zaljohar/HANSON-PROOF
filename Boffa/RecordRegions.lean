import Boffa.TupleRecords
import Boffa.IndexedGraph
import Boffa.GraphHomogeneity

/-!
# Trimming actual graph supports to the tail region

This module applies the concrete tuple-record construction to the manuscript's
sequence-indexed graph. A support entry outside `U_tail(u)` has no equality or
adjacency incidence with any input entry in `U_u`; this is proved by
`IndexedGraph.outside_tail_invisible`, rather than postulated here.

As a result, equality of records after deleting such support entries implies
equality of the full records. The final representation theorem uses the actual
proved finite homogeneity of this graph, so its remaining support-invariance
premise concerns the subset being encoded. Rank bounds and internal-model
interpretation are separate from this module.
-/

namespace Boffa.RecordRegions

open TupleRecords

universe u
variable {Label : IndexedGraph.Index → Type u}

/-- The actual graph satisfies precisely the finite homogeneity interface used
by the list-record theorems. No extension principle is an input premise. -/
theorem finiteListHomogeneous :
    FiniteListHomogeneous (StagedGraph.color (compatible := @IndexedGraph.compatible Label))
      StagedGraph.Adj := by
  intro n k a c h
  exact StagedGraph.finite_homogeneity IndexedGraph.compatible_symm a c h

/-- The support tuple with all vertices outside the tail region deleted. -/
noncomputable def trimToTail (u : IndexedGraph.Index)
    (b : List (IndexedGraph.Vertex Label)) : List (IndexedGraph.Vertex Label) :=
  trimSupport (fun v => v ∈ IndexedGraph.U Label (IndexedGraph.tailIndex u)) b

/-- Every retained support entry lies in the tail region. -/
theorem trimToTail_in_region (u : IndexedGraph.Index)
    (b : List (IndexedGraph.Vertex Label)) :
    trimToTail u b ∈ ListsIn (IndexedGraph.U Label (IndexedGraph.tailIndex u)) := by
  intro v hv
  exact ((mem_trimSupport _ b v).mp hv).2

/-- Equal trimmed records of input-region lists recover their full records.
The required invisibility is supplied by the actual sequence-indexed graph. -/
theorem record_eq_of_tail_trim (u : IndexedGraph.Index)
    (x y b : List (IndexedGraph.Vertex Label))
    (hx : x ∈ ListsIn (IndexedGraph.U Label u))
    (hy : y ∈ ListsIn (IndexedGraph.U Label u))
    (h : listRecord StagedGraph.color StagedGraph.Adj x (trimToTail u b) =
      listRecord StagedGraph.color StagedGraph.Adj y (trimToTail u b)) :
    listRecord StagedGraph.color StagedGraph.Adj x b =
      listRecord StagedGraph.color StagedGraph.Adj y b := by
  exact listRecord_eq_of_trimmed_support StagedGraph.color StagedGraph.Adj
    (IndexedGraph.U Label u)
    (fun v => v ∈ IndexedGraph.U Label (IndexedGraph.tailIndex u))
    (fun _ hw _ hv => IndexedGraph.outside_tail_invisible u hw hv) x y b hx hy h

/-- Concrete tail-trimmed records represent a supported subset of input-region
lists, conditional exactly on the displayed finite homogeneity statement. -/
theorem mem_tail_recordSet_iff_of_supported
    (extend : FiniteListHomogeneous (StagedGraph.color (compatible := @IndexedGraph.compatible Label))
      StagedGraph.Adj)
    (u : IndexedGraph.Index) (b : List (IndexedGraph.Vertex Label))
    (Y : Set (List (IndexedGraph.Vertex Label)))
    (hYU : Y ⊆ ListsIn (IndexedGraph.U Label u))
    (hY : ListSupported StagedGraph.color StagedGraph.Adj b Y)
    (x : List (IndexedGraph.Vertex Label)) (hx : x ∈ ListsIn (IndexedGraph.U Label u)) :
    listRecord StagedGraph.color StagedGraph.Adj x (trimToTail u b) ∈
        Boffa.recordSet (listRecord StagedGraph.color StagedGraph.Adj) (trimToTail u b) Y ↔
      x ∈ Y := by
  exact mem_trimmed_recordSet_iff_of_supported StagedGraph.color StagedGraph.Adj
    (fun _ _ h => (StagedGraph.adj_symm _ _).mp h) extend (IndexedGraph.U Label u)
    (fun v => v ∈ IndexedGraph.U Label (IndexedGraph.tailIndex u))
    (fun _ hw _ hv => IndexedGraph.outside_tail_invisible u hw hv) b Y hYU hY x hx

/-- The record representation for the actual graph: finite homogeneity,
support trimming, and record comparison have all been established. -/
theorem mem_tail_recordSet_iff
    (u : IndexedGraph.Index) (b : List (IndexedGraph.Vertex Label))
    (Y : Set (List (IndexedGraph.Vertex Label)))
    (hYU : Y ⊆ ListsIn (IndexedGraph.U Label u))
    (hY : ListSupported StagedGraph.color StagedGraph.Adj b Y)
    (x : List (IndexedGraph.Vertex Label)) (hx : x ∈ ListsIn (IndexedGraph.U Label u)) :
    listRecord StagedGraph.color StagedGraph.Adj x (trimToTail u b) ∈
        Boffa.recordSet (listRecord StagedGraph.color StagedGraph.Adj) (trimToTail u b) Y ↔
      x ∈ Y :=
  mem_tail_recordSet_iff_of_supported finiteListHomogeneous u b Y hYU hY x hx

end Boffa.RecordRegions
