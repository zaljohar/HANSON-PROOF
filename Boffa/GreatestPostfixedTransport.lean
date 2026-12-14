import Boffa.InternalAtomicSymmetry

/-!
# Equivariance of greatest postfixed relations

The equality relation in the full-name forcing construction is defined as
an existential union of postfixed witness relations. Transport of the raw
forcing clauses is not by itself enough: the *greatest postfixed relation*
must also be transported. This module proves the required order-theoretic
step without any choice of a particular witness relation.

The remaining concrete obligation is to instantiate `step_transport` with
the actual internal hereditary-name action and the actual raw equality
clause. No assertion that such an action already exists is made here.
-/

namespace Boffa.GreatestPostfixedTransport

universe u
variable {M : Type u}

/-- A forcing equality candidate relates a condition and two name codes. -/
abbrev Relation3 (M : Type u) := M → M → M → Prop

/-- Predicate implication on ternary relations. -/
def LeRel (R S : Relation3 M) : Prop :=
  ∀ p a b, R p a b → S p a b

/-- Closure condition for a candidate in a coinductive definition. -/
def Postfixed (step : Relation3 M → Relation3 M) (R : Relation3 M) : Prop :=
  LeRel R (step R)

/-- Union of every postfixed candidate, as in the manuscript's equality. -/
def Greatest (step : Relation3 M → Relation3 M) : Relation3 M :=
  fun p a b => ∃ R : Relation3 M, Postfixed step R ∧ R p a b

/-- Monotonicity of a recursive forcing clause. -/
def MonotoneStep (step : Relation3 M → Relation3 M) : Prop :=
  ∀ R S, LeRel R S → LeRel (step R) (step S)

/-- The greatest postfixed candidate is itself postfixed, if the clause is monotone. -/
theorem greatest_postfixed (step : Relation3 M → Relation3 M)
    (hmono : MonotoneStep step) : Postfixed step (Greatest step) := by
  intro p a b h
  obtain ⟨R, hR, hRab⟩ := h
  apply (hmono R (Greatest step) ?_ p a b)
    (hR p a b hRab)
  intro q x y hRxy
  exact ⟨R, hR, hRxy⟩

/-- Every postfixed relation is included in the greatest one. -/
theorem postfixed_le_greatest (step : Relation3 M → Relation3 M)
    (R : Relation3 M) (hR : Postfixed step R) :
    LeRel R (Greatest step) := by
  intro p a b h
  exact ⟨R, hR, h⟩

/-- Conjugation of a relation by a permutation of conditions and names. -/
def transport (condition name : M ≃ M) (R : Relation3 M) : Relation3 M :=
  fun p a b => R (condition.symm p) (name.symm a) (name.symm b)

@[simp] theorem transport_at_image (condition name : M ≃ M)
    (R : Relation3 M) (p a b : M) :
    transport condition name R (condition p) (name a) (name b) ↔ R p a b := by
  simp [transport]

/-- Monotonicity of conjugation on ternary relations. -/
theorem transport_mono (condition name : M ≃ M)
    {R S : Relation3 M} (h : LeRel R S) :
    LeRel (transport condition name R) (transport condition name S) := by
  intro p a b hp
  exact h _ _ _ hp

/-- The only non-order-theoretic requirement on the recursive clause:
   conjugation commutes with the forcing clause. -/
def StepCovariant (step : Relation3 M → Relation3 M)
    (condition name : M ≃ M) : Prop :=
  ∀ R p a b,
    step (transport condition name R) p a b ↔
      transport condition name (step R) p a b

/-- Any postfixed relation remains postfixed after a covariant renaming. -/
theorem transport_postfixed
    (step : Relation3 M → Relation3 M) (condition name : M ≃ M)
    (hcov : StepCovariant step condition name)
    {R : Relation3 M} (hR : Postfixed step R) :
    Postfixed step (transport condition name R) := by
  intro p a b h
  apply (hcov R p a b).mpr
  exact hR _ _ _ h

/-- Renaming the largest postfixed relation is included in the largest one. -/
theorem greatest_transport_forward
    (step : Relation3 M → Relation3 M) (condition name : M ≃ M)
    (hcov : StepCovariant step condition name) :
    LeRel (transport condition name (Greatest step)) (Greatest step) := by
  intro p a b h
  obtain ⟨R, hR, hmem⟩ := h
  refine ⟨transport condition name R,
    transport_postfixed step condition name hcov hR, hmem⟩

/-- If the inverse renaming is also covariant, greatest postfixed equality
    is preserved *in both directions*, without a selected invariant witness. -/
theorem greatest_equivariant
    (step : Relation3 M → Relation3 M) (condition name : M ≃ M)
    (hforward : StepCovariant step condition name)
    (hbackward : StepCovariant step condition.symm name.symm)
    (p a b : M) :
    Greatest step (condition p) (name a) (name b) ↔
      Greatest step p a b := by
  constructor
  · intro h
    have ht : transport condition.symm name.symm (Greatest step) p a b := by
      simpa [transport] using h
    exact greatest_transport_forward step condition.symm name.symm
      hbackward p a b ht
  · intro h
    have ht : transport condition name (Greatest step)
        (condition p) (name a) (name b) := by
      simpa [transport] using h
    exact greatest_transport_forward step condition name hforward
      (condition p) (name a) (name b) ht

end Boffa.GreatestPostfixedTransport
