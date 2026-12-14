import Boffa.MembershipLanguage

/-!
# Definable induction inside arbitrary ground sets

Separation and Foundation prove induction for a first-order definable
predicate over the members of any represented set. The members may be
externally ill-founded, since no separation of arbitrary external predicates
is asserted. In particular an internal ordinal or finite node bound is kept
as one object of the membership structure, not replaced by an external Nat.

This supplies the correct form of internal induction needed for coded
evaluation arguments. It does not construct the code system or prove the
existence of its recursive evaluation assignments.
-/

namespace Boffa.InternalInduction

open MembershipLanguage

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A counterexample to a definable predicate in a represented set has a
membership-minimal counterexample. The bad set is actually constructed by
Separation before applying the ground structure's Foundation axiom. -/
theorem exists_minimal_counterexample (hZF : ZFModel E) (A : M)
    {n : ℕ} (φ : Formula (n + 1)) (params : Fin n → M)
    (hbad : ∃ x : M, E x A ∧ ¬ Realize E φ (extend x params)) :
    ∃ x : M, E x A ∧ ¬ Realize E φ (extend x params) ∧
      ∀ y : M, E y A → E y x → Realize E φ (extend y params) := by
  classical
  obtain ⟨B, hB⟩ := hZF.separation n φ.neg params A
  have hnonempty : ∃ x : M, E x B := by
    obtain ⟨x, hxA, hxBad⟩ := hbad
    exact ⟨x, (hB x).mpr ⟨hxA, hxBad⟩⟩
  obtain ⟨x, hxB, hminimal⟩ := hZF.foundation B hnonempty
  have hx := (hB x).mp hxB
  refine ⟨x, hx.1, hx.2, ?_⟩
  intro y hyA hyx
  by_contra hyBad
  exact hminimal y hyx ((hB y).mpr ⟨hyA, hyBad⟩)

/-- Bounded internal induction for every standard formula with arbitrary
ground parameters. The bound A may be nonstandard or externally ill-founded.
No external well-foundedness of the membership relation is inferred. -/
theorem bounded_induction (hZF : ZFModel E) (A : M)
    {n : ℕ} (φ : Formula (n + 1)) (params : Fin n → M)
    (step : ∀ x : M, E x A →
      (∀ y : M, E y A → E y x → Realize E φ (extend y params)) →
        Realize E φ (extend x params)) :
    ∀ x : M, E x A → Realize E φ (extend x params) := by
  classical
  intro x hxA
  by_contra hxBad
  obtain ⟨y, hyA, hyBad, hpred⟩ :=
    exists_minimal_counterexample hZF A φ params ⟨x, hxA, hxBad⟩
  exact hyBad (step y hyA hpred)

/-- If each represented member contains only represented members, the
predecessor premise may use all its members. This is the form used for a
transitive internal ordinal bound. -/
theorem transitive_bound_induction (hZF : ZFModel E) (A : M)
    (htrans : ∀ x y : M, E x A → E y x → E y A)
    {n : ℕ} (φ : Formula (n + 1)) (params : Fin n → M)
    (step : ∀ x : M, E x A →
      (∀ y : M, E y x → Realize E φ (extend y params)) →
        Realize E φ (extend x params)) :
    ∀ x : M, E x A → Realize E φ (extend x params) := by
  apply bounded_induction hZF A φ params
  intro x hxA ih
  exact step x hxA (fun y hyx => ih y (htrans x y hxA hyx) hyx)

/-- A coded dependency relation which decreases the membership index can
use the same internal induction. The predicate proved remains an actual
first-order formula, so no arbitrary external induction scheme is smuggled
in through the dependency relation. -/
theorem dependency_induction (hZF : ZFModel E) (A : M)
    (child : M → M → Prop)
    (hchild : ∀ x y : M, E x A → child y x → E y A ∧ E y x)
    {n : ℕ} (φ : Formula (n + 1)) (params : Fin n → M)
    (step : ∀ x : M, E x A →
      (∀ y : M, child y x → Realize E φ (extend y params)) →
        Realize E φ (extend x params)) :
    ∀ x : M, E x A → Realize E φ (extend x params) := by
  apply bounded_induction hZF A φ params
  intro x hxA ih
  apply step x hxA
  intro y hyx
  exact ih y (hchild x y hxA hyx).1 (hchild x y hxA hyx).2

end Boffa.InternalInduction
