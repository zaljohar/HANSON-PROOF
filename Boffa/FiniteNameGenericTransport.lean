import Boffa.RankBoundedNameAction

/-!
# Generic transport on finite-rank hereditary forcing names

This module proves the *semantic* covariance of the concrete rank-bounded
name action with the transported generic predicate. Unlike a bare name
bijection, the theorem tracks exactly which condition-labelled children
survive a generic filter. Its finite-rank domain is deliberate: arbitrary
internal name ranks and externally nonstandard ground models remain outside
its scope.
-/

namespace Boffa.FiniteNameGenericTransport

open Boffa.RankBoundedNameAction

universe u
variable {P : Type u}

/-- The generic predicate obtained by moving a filter along a permutation. -/
def transported (σ : P ≃ P) (G : P → Prop) (q : P) : Prop :=
  G (σ.symm q)

@[simp] theorem transported_apply (σ : P ≃ P) (G : P → Prop) (p : P) :
    transported σ G (σ p) ↔ G p := by
  simp [transported]

/-- A child of a name is active when at least one of its labels is in the
specified generic predicate. This definition does not identify two names
modulo forcing equality. -/
def ActiveChild {n : Nat} (G : P → Prop)
    (a : Name P n) (b : Name P (n + 1)) : Prop :=
  ∃ p : P, G p ∧ Child a p b

/-- A concrete name permutation carries an active child into an active
child for the transported generic. -/
theorem activeChild_map (σ : P ≃ P) (G : P → Prop) {n : Nat}
    {a : Name P n} {b : Name P (n + 1)}
    (h : ActiveChild G a b) :
    ActiveChild (transported σ G) (act σ n a) (act σ (n+1) b) := by
  obtain ⟨p, hp, hchild⟩ := h
  refine ⟨σ p, ?_, child_map σ hchild⟩
  simpa [transported] using hp

/-- Conversely, every active child of the transported name comes from
one in the original name; no extra semantic membership witnesses appear. -/
theorem activeChild_iff (σ : P ≃ P) (G : P → Prop) (n : Nat)
    (a : Name P n) (b : Name P (n + 1)) :
    ActiveChild (transported σ G) (act σ n a) (act σ (n+1) b) ↔
      ActiveChild G a b := by
  constructor
  · rintro ⟨q, hq, hchild⟩
    refine ⟨σ.symm q, hq, ?_⟩
    have hc := child_map σ.symm hchild
    simpa only [act_symm_act] using hc
  · exact activeChild_map σ G

/-- The predicate transport is compatible with composition of permutations. -/
theorem transported_trans (σ τ : P ≃ P) (G : P → Prop) (q : P) :
    transported τ (transported σ G) q ↔
      transported (σ.trans τ) G q := by
  rfl

/-- Transport by the identity is identity. -/
theorem transported_refl (G : P → Prop) (q : P) :
    transported (Equiv.refl P) G q ↔ G q := by
  rfl

end Boffa.FiniteNameGenericTransport
