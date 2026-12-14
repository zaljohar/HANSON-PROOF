import Boffa.RecordCoding

/-!
# Explicit finite-support vocabulary for Lemma 2

This file is deliberately an interface, not a proof of the `L(A)` theorem.
`Supported` is a definition in a ground-level abstract group action.
We prove only formal closure under finite unions and intersections.
-/

namespace Boffa

universe u v
variable {V : Type u} {X : Type v}

/-- A finite set of vertex coordinates, fixed pointwise by an automorphism. -/
def FixesFinite (S : Finset V) (g : V → V) : Prop :=
  ∀ v ∈ S, g v = v

/-- Action of a permutation of vertices on subsets of tuples / inputs. -/
def Supported (G : Set (V → V)) (act : (V → V) → X → X)
    (Y : Set X) : Prop :=
  ∃ S : Finset V, ∀ g : V → V, g ∈ G → FixesFinite S g →
    ∀ x : X, (x ∈ Y ↔ act g x ∈ Y)

/-- The empty subset has empty support. -/
theorem supported_empty (G : Set (V → V)) (act : (V → V) → X → X) :
    Supported G act (∅ : Set X) := by
  refine ⟨∅, ?_⟩
  intro g hg hfix x
  simp

/-- Complement preserves finite support. -/
theorem supported_compl (G : Set (V → V)) (act : (V → V) → X → X)
    {Y : Set X} (hY : Supported G act Y) :
    Supported G act Yᶜ := by
  obtain ⟨S, hS⟩ := hY
  refine ⟨S, ?_⟩
  intro g hg hfix x
  simp only [Set.mem_compl_iff]
  exact not_congr (hS g hg hfix x)

/-- A union of two supported subsets has the union of the supports. -/
theorem supported_union (G : Set (V → V)) (act : (V → V) → X → X)
    {Y Z : Set X} (hY : Supported G act Y) (hZ : Supported G act Z) :
    Supported G act (Y ∪ Z) := by
  classical
  obtain ⟨SY, hSY⟩ := hY
  obtain ⟨SZ, hSZ⟩ := hZ
  refine ⟨SY ∪ SZ, ?_⟩
  intro g hg hfix x
  have hfY : FixesFinite SY g := by
    intro v hv
    exact hfix v (Finset.mem_union.mpr (Or.inl hv))
  have hfZ : FixesFinite SZ g := by
    intro v hv
    exact hfix v (Finset.mem_union.mpr (Or.inr hv))
  simp only [Set.mem_union]
  exact or_congr (hSY g hg hfY x) (hSZ g hg hfZ x)

/-- Intersections preserve finite support. -/
theorem supported_inter (G : Set (V → V)) (act : (V → V) → X → X)
    {Y Z : Set X} (hY : Supported G act Y) (hZ : Supported G act Z) :
    Supported G act (Y ∩ Z) := by
  classical
  obtain ⟨SY, hSY⟩ := hY
  obtain ⟨SZ, hSZ⟩ := hZ
  refine ⟨SY ∪ SZ, ?_⟩
  intro g hg hfix x
  have hfY : FixesFinite SY g := by
    intro v hv
    exact hfix v (Finset.mem_union.mpr (Or.inl hv))
  have hfZ : FixesFinite SZ g := by
    intro v hv
    exact hfix v (Finset.mem_union.mpr (Or.inr hv))
  simp only [Set.mem_inter_iff]
  exact and_congr (hSY g hg hfY x) (hSZ g hg hfZ x)

end Boffa
