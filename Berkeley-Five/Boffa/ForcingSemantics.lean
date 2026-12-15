import Boffa.MembershipLanguage
import Mathlib.Order.Basic

/-!
# Recursive forcing from persistent, density-stable atomic relations

This module defines forcing for every pure-membership formula over an
arbitrary preorder of conditions. Smaller conditions are stronger. The
atomic interface specifies persistence, density stability, equality laws,
and membership congruence; it does not postulate forcing truth, preservation,
or a model of set theory. The recursion derives persistence and density
stability for all formulas, together with the dense sets used by the generic
truth theorem.

Constructing this atomic interface for the manuscript's internal set names
over an arbitrary possibly nonstandard ground model is separate work.
-/

namespace Boffa.ForcingSemantics

open MembershipLanguage

universe u v

/-- The local atomic requirements for recursive forcing. These fields are
explicit semantic data, not axioms asserting any model or truth theorem. -/
structure AtomicForcing (P : Type u) (Name : Type v) [Preorder P] where
  eqv : P → Name → Name → Prop
  member : P → Name → Name → Prop
  eqv_mono : ∀ {p q a b}, q ≤ p → eqv p a b → eqv q a b
  member_mono : ∀ {p q a b}, q ≤ p → member p a b → member q a b
  eqv_stable : ∀ p a b, (∀ q, q ≤ p → ∃ r, r ≤ q ∧ eqv r a b) → eqv p a b
  member_stable : ∀ p a b,
    (∀ q, q ≤ p → ∃ r, r ≤ q ∧ member r a b) → member p a b
  eqv_refl : ∀ p a, eqv p a a
  eqv_symm : ∀ p a b, eqv p a b → eqv p b a
  eqv_trans : ∀ p a b c, eqv p a b → eqv p b c → eqv p a c
  member_congr : ∀ p a b a' b', eqv p a a' → eqv p b b' →
    (member p a b ↔ member p a' b')

variable {P : Type u} {Name : Type v} [Preorder P]

/-- Forcing is defined recursively, not supplied as a relation satisfying
the desired truth lemma. Quantifiers range over the specified name carrier. -/
def Forces (F : AtomicForcing P Name) (p : P) :
    {n : ℕ} → Formula n → (Fin n → Name) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, env => F.eqv p (env i) (env j)
  | _, .member i j, env => F.member p (env i) (env j)
  | _, .implies a b, env => ∀ q, q ≤ p → Forces F q a env → Forces F q b env
  | _, .all a, env => ∀ x : Name, Forces F p a (extend x env)

/-- Every formula persists under strengthening. -/
theorem forces_mono (F : AtomicForcing P Name) {p q : P} (hqp : q ≤ p)
    {n : ℕ} (a : Formula n) (env : Fin n → Name)
    (hp : Forces F p a env) : Forces F q a env := by
  induction a generalizing p q with
  | falsum => exact hp
  | equal i j => exact F.eqv_mono hqp hp
  | member i j => exact F.member_mono hqp hp
  | implies a b iha ihb =>
      intro r hrq hr
      exact hp r (hrq.trans hqp) hr
  | all a ih =>
      intro x
      exact ih hqp (extend x env) (hp x)

/-- Density stability propagates from atoms to all formulas. -/
theorem forces_stable (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula n) (env : Fin n → Name) (p : P)
    (h : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ Forces F r a env) :
    Forces F p a env := by
  induction a generalizing p with
  | falsum =>
      obtain ⟨_, _, hf⟩ := h p le_rfl
      exact hf
  | equal i j => exact F.eqv_stable p (env i) (env j) h
  | member i j => exact F.member_stable p (env i) (env j) h
  | implies a b iha ihb =>
      intro q hqp hqa
      apply ihb env q
      intro r hrq
      obtain ⟨s, hsr, hs⟩ := h r (hrq.trans hqp)
      refine ⟨s, hsr, ?_⟩
      exact hs s le_rfl (forces_mono F (hsr.trans hrq) a env hqa)
  | all a ih =>
      intro x
      apply ih (extend x env) p
      intro q hqp
      obtain ⟨r, hrq, hr⟩ := h q hqp
      exact ⟨r, hrq, hr x⟩

theorem forces_neg_iff (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula n) (env : Fin n → Name) (p : P) :
    Forces F p a.neg env ↔ ∀ q, q ≤ p → ¬ Forces F q a env := Iff.rfl

/-- A condition cannot force a formula and its negation. -/
theorem forces_not_neg (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula n) (env : Fin n → Name) {p : P}
    (ha : Forces F p a env) (hneg : Forces F p a.neg env) : False :=
  hneg p le_rfl ha

/-- Failure of forcing has a stronger condition forcing negation. The
nontrivial direction uses the proved density stability for the formula. -/
theorem not_forces_iff (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula n) (env : Fin n → Name) (p : P) :
    ¬ Forces F p a env ↔ ∃ q, q ≤ p ∧ Forces F q a.neg env := by
  classical
  constructor
  · intro hnot
    by_contra hno
    apply hnot
    apply forces_stable F a env p
    intro q hqp
    by_contra hnone
    apply hno
    refine ⟨q, hqp, ?_⟩
    intro r hrq hra
    exact hnone ⟨r, hrq, hra⟩
  · rintro ⟨q, hqp, hq⟩ hp
    exact forces_not_neg F a env (forces_mono F hqp a env hp) hq

/-- Dense predicates use the forcing convention that smaller is stronger. -/
def Dense (D : P → Prop) : Prop := ∀ p, ∃ q, q ≤ p ∧ D q

def Decision (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula n) (env : Fin n → Name) (p : P) : Prop :=
  Forces F p a env ∨ Forces F p a.neg env

/-- Decisions are dense for every formula and valuation. -/
theorem decision_dense (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula n) (env : Fin n → Name) : Dense (Decision F a env) := by
  classical
  intro p
  by_cases h : Forces F p a env
  · exact ⟨p, le_rfl, Or.inl h⟩
  · obtain ⟨q, hqp, hq⟩ := (not_forces_iff F a env p).mp h
    exact ⟨q, hqp, Or.inr hq⟩

/-- A universal formula is forced, or one named instance is refuted. -/
def UniversalTest (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula (n + 1)) (env : Fin n → Name) (p : P) : Prop :=
  Forces F p (.all a) env ∨ ∃ x : Name, Forces F p a.neg (extend x env)

/-- The witness tests needed for quantifier truth are actually dense. -/
theorem forall_test_dense (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula (n + 1)) (env : Fin n → Name) : Dense (UniversalTest F a env) := by
  classical
  intro p
  by_cases h : Forces F p (.all a) env
  · exact ⟨p, le_rfl, Or.inl h⟩
  · change ¬ ∀ x : Name, Forces F p a (extend x env) at h
    obtain ⟨x, hx⟩ := not_forall.mp h
    obtain ⟨q, hqp, hq⟩ := (not_forces_iff F a (extend x env) p).mp hx
    exact ⟨q, hqp, Or.inr ⟨x, hq⟩⟩

/-- The derived existential quantifier has the genuine dense-witness
forcing clause, rather than requiring one fixed witness at the condition. -/
theorem forces_exists_iff (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula (n + 1)) (env : Fin n → Name) (p : P) :
    Forces F p a.exists_ env ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ x : Name, Forces F r a (extend x env) := by
  classical
  change (∀ q, q ≤ p → ¬ ∀ x : Name, Forces F q a.neg (extend x env)) ↔ _
  constructor
  · intro h q hqp
    by_contra hnone
    apply h q hqp
    intro x r hrq hra
    exact hnone ⟨r, hrq, x, hra⟩
  · intro h q hqp hneg
    obtain ⟨r, hrq, x, hrx⟩ := h q hqp
    exact hneg x r hrq hrx

/-- A displayed forced witness suffices for the derived existential. -/
theorem forces_exists_of_witness (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula (n + 1)) (env : Fin n → Name) (p : P) (x : Name)
    (hx : Forces F p a (extend x env)) : Forces F p a.exists_ env := by
  apply (forces_exists_iff F a env p).mpr
  intro q hqp
  exact ⟨q, le_rfl, x, forces_mono F hqp a (extend x env) hx⟩

theorem decision_mono (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula n) (env : Fin n → Name) {p q : P} (hqp : q ≤ p)
    (h : Decision F a env p) : Decision F a env q :=
  h.elim (fun h => Or.inl (forces_mono F hqp a env h))
    (fun h => Or.inr (forces_mono F hqp a.neg env h))

theorem universalTest_mono (F : AtomicForcing P Name) {n : ℕ}
    (a : Formula (n + 1)) (env : Fin n → Name) {p q : P} (hqp : q ≤ p)
    (h : UniversalTest F a env p) : UniversalTest F a env q := by
  rcases h with ha | ⟨x, hx⟩
  · exact Or.inl (forces_mono F hqp (.all a) env ha)
  · exact Or.inr ⟨x, forces_mono F hqp a.neg (extend x env) hx⟩

end Boffa.ForcingSemantics
