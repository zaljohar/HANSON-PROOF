import Boffa.HomogeneityExtension
import Boffa.GraphBackAndForth

/-!
# Finite homogeneity of the actual staged colored graph

The initial tuple match may repeat vertices. Equality, color, and adjacency
agreement are exactly the hypotheses needed to define its finite partial
isomorphism. Whole-stage back-and-forth then extends it globally without any
restriction on the cardinality of the color type.
-/

namespace Boffa.StagedGraph

universe u v
variable {Color : Type u} {compatible : Color → Color → Prop}
variable {Index : Type v} [Fintype Index]

noncomputable def tupleRange (a : Index → Vertex compatible) :
    Finset (Vertex compatible) := by
  classical
  exact Finset.univ.image a

theorem mem_tupleRange (a : Index → Vertex compatible) (x : Vertex compatible) :
    x ∈ tupleRange a ↔ ∃ i, a i = x := by
  classical
  simp only [tupleRange, Finset.mem_image, Finset.mem_univ, true_and]

/-- The finite matching specified by two tuples with the same graph pattern. -/
noncomputable def initialMatch (a b : Index → Vertex compatible)
    (h : ColoredGraph.SamePattern color Adj a b) :
    BoundedMatch (tupleRange a) (tupleRange b) where
  rel := fun x y => ∃ i, a i = x ∧ b i = y
  right_unique := by
    rintro x y z ⟨i, hai, hbi⟩ ⟨j, haj, hbj⟩
    exact hbi.symm.trans (((h.eq_iff i j).mp (hai.trans haj.symm)).trans hbj)
  left_unique := by
    rintro x y z ⟨i, hai, hbi⟩ ⟨j, haj, hbj⟩
    exact hai.symm.trans (((h.eq_iff i j).mpr (hbi.trans hbj.symm)).trans haj)
  color_eq := by
    rintro x y ⟨i, rfl, rfl⟩
    exact h.color_eq i
  adj_iff := by
    rintro x y x' y' ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    exact h.adj_iff i j
  source_bound := by
    obtain ⟨n, hn⟩ := exists_stage_above (tupleRange a)
    refine ⟨n, ?_⟩
    rintro x y ⟨i, rfl, rfl⟩
    exact hn (a i) ((mem_tupleRange a (a i)).mpr ⟨i, rfl⟩)
  target_bound := by
    obtain ⟨n, hn⟩ := exists_stage_above (tupleRange b)
    refine ⟨n, ?_⟩
    rintro x y ⟨i, rfl, rfl⟩
    exact hn (b i) ((mem_tupleRange b (b i)).mpr ⟨i, rfl⟩)
  source_initial := by
    intro x hx
    obtain ⟨i, rfl⟩ := (mem_tupleRange a x).mp hx
    exact ⟨b i, i, rfl, rfl⟩
  target_initial := by
    intro y hy
    obtain ⟨i, rfl⟩ := (mem_tupleRange b y).mp hy
    exact ⟨a i, i, rfl, rfl⟩
  source_closed := by
    rintro x y ⟨i, rfl, rfl⟩ hx
    exact False.elim (hx ((mem_tupleRange a (a i)).mpr ⟨i, rfl⟩))
  target_closed := by
    rintro x y ⟨i, rfl, rfl⟩ hy
    exact False.elim (hy ((mem_tupleRange b (b i)).mpr ⟨i, rfl⟩))

theorem initialMatch_rel (a b : Index → Vertex compatible)
    (h : ColoredGraph.SamePattern color Adj a b) (i : Index) :
    (initialMatch a b h).rel (a i) (b i) := ⟨i, rfl, rfl⟩

/-- Every finite color-preserving graph partial isomorphism of the actual
staged graph extends to a global color-preserving graph automorphism.

The color type is arbitrary; neither countability nor an abstract extension
or homogeneity principle occurs among the assumptions. -/
theorem finite_homogeneity (hsymm : Symmetric compatible)
    (a b : Index → Vertex compatible)
    (h : ColoredGraph.SamePattern color Adj a b) :
    ∃ g : ColoredGraph.Automorphism color Adj, ∀ i, g (a i) = b i := by
  obtain ⟨g, hg⟩ := BoundedMatch.exists_automorphism_extension (initialMatch a b h)
    (BoundedMatch.extend_source hsymm) (BoundedMatch.extend_source hsymm)
  exact ⟨g, fun i => hg (a i) (b i) (initialMatch_rel a b h i)⟩

end Boffa.StagedGraph
