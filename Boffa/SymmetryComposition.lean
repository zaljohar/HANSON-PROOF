import Boffa.TransportedEvaluation

/-!
# Composition of atomic forcing symmetries

This module proves that successive condition/name symmetries still satisfy
both atomic forcing laws, and that preservation of a specified set of names
is closed under composition.  This is the abstract group-action step needed
before specializing to the manuscript's vertex-fixing fiber permutations.

It does not construct a symmetry of the actual internal set-name forcing.
-/

namespace Boffa.SymmetryComposition

open Boffa.ForcingSymmetry Boffa.ForcingSemantics

universe u v
variable {P : Type u} {Name : Type v} [Preorder P]
variable {F : AtomicForcing P Name}

/-- Composition of two atomic forcing symmetries, in application order. -/
def compose (s t : Symmetry F) : Symmetry F where
  condition := s.condition.trans t.condition
  names := s.names.trans t.names
  eqv_iff := by
    intro p a b
    exact (t.eqv_iff (s.condition p) (s.names a) (s.names b)).trans
      (s.eqv_iff p a b)
  member_iff := by
    intro p a b
    exact (t.member_iff (s.condition p) (s.names a) (s.names b)).trans
      (s.member_iff p a b)

/-- The ground collection of name indices fixed pointwise by a symmetry. -/
def Fixes (s : Symmetry F) (B : Set Name) : Prop :=
  ∀ x, x ∈ B → s.names x = x

/-- A composition of two parameter-fixing symmetries fixes the same inputs. -/
theorem fixes_compose (s t : Symmetry F) (B : Set Name)
    (hs : Fixes s B) (ht : Fixes t B) : Fixes (compose s t) B := by
  intro x hx
  change t.names (s.names x) = x
  rw [hs x hx, ht x hx]

/-- Fixing a collection of names is also preserved on taking inverses. -/
theorem fixes_inverse (s : Symmetry F) (B : Set Name)
    (hs : Fixes s B) : Fixes s.symm B := by
  intro x hx
  apply s.names.injective
  exact (s.names.apply_symm_apply x).trans (hs x hx).symm

/-- The image of a filter under a composite is exactly its successive image. -/
theorem transport_compose (s t : Symmetry F) (G : Set P) :
    transport (compose s t) G = transport t (transport s G) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨s.condition q, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, rfl⟩

end Boffa.SymmetryComposition
