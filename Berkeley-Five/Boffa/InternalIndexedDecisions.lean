import Boffa.InternalDecisionSequence

/-!
# Transporting definable decisions along actual internal injections

An actual ground injection from X into an internal ordinal I converts a
standard first-order family indexed by X to one indexed by I. A target index
has at most one preimage; absent preimages yield a vacuous predicate. Thus
per-index density and monotonicity transfer without any external enumeration
or assumption that the ground domain is externally well-founded.
-/

namespace Boffa.InternalIndexedDecisions

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalForcing InternalOrdinals InternalChoice InternalDecisionSequence

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The valuation under `[x,i,p,X,e,params]` for the source predicate
with slots `[x,p,params]`. -/
def indexedVariables {n : ℕ} : Fin (n + 2) → Fin (n + 5) :=
  Fin.cases 0 (Fin.cases 2 (fun i => i.succ.succ.succ.succ.succ))

theorem indexed_valuation {n : ℕ} (x i p X e : M) (params : Fin n → M) :
    (fun j => extend x (extend i (extend p (extend X (extend e params))))
      (indexedVariables j)) = extend x (extend p params) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

/-- Slots `[i,p,X,e,params]`: every member of X sent to i by the internal
map e satisfies the source predicate at condition p. -/
def indexedFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 4) :=
  .all ((Formula.member 0 3).implies
    ((relAt 4 0 1).implies (φ.rename indexedVariables)))

@[simp]
theorem realize_indexedFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (i p X e : M) :
    Realize E (indexedFormula φ) (extend i (extend p (extend X (extend e params)))) ↔
      ∀ x : M, E x X → Rel E e x i →
        Realize E φ (extend x (extend p params)) := by
  simp only [indexedFormula, Realize, realize_relAt, realize_rename, indexed_valuation]
  rfl

/-- At most one source index can impose a requirement at a target index.
Consequently the lifted predicate is dense whenever every source predicate
is dense. A target index outside the range imposes no requirement. -/
theorem indexed_dense {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M)
    {X I e : M} (he : IsInjection E e X I)
    (S : GroundPoset.Poset E)
    (hdense : ∀ x : M, E x X → ∀ p : GroundPoset.Condition S,
      ∃ q : GroundPoset.Condition S, q ≤ p ∧
        Realize E φ (extend x (extend q.val params))) :
    ∀ i : M, E i I → ∀ p : GroundPoset.Condition S,
      ∃ q : GroundPoset.Condition S, q ≤ p ∧
        Realize E (indexedFormula φ)
          (extend i (extend q.val (extend X (extend e params)))) := by
  classical
  intro i _ p
  by_cases hpre : ∃ x : M, E x X ∧ Rel E e x i
  · obtain ⟨x, hx, hxi⟩ := hpre
    obtain ⟨q, hqp, hφ⟩ := hdense x hx p
    refine ⟨q, hqp, (realize_indexedFormula E φ params i q.val X e).mpr ?_⟩
    intro y _ hyi
    have hyx : y = x := he.2 y x i hyi hxi
    exact hyx.symm ▸ hφ
  · refine ⟨p, le_refl p, (realize_indexedFormula E φ params i p.val X e).mpr ?_⟩
    intro x hx hxi
    exact False.elim (hpre ⟨x, hx, hxi⟩)

/-- Monotonicity under strengthening transfers pointwise to the lifted
formula. This implication does not need injectivity. -/
theorem indexed_monotone {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (X e : M)
    (S : GroundPoset.Poset E)
    (hmono : ∀ x : M, E x X → ∀ p q : GroundPoset.Condition S,
      q ≤ p → Realize E φ (extend x (extend p.val params)) →
        Realize E φ (extend x (extend q.val params))) :
    ∀ i : M, ∀ p q : GroundPoset.Condition S, q ≤ p →
      Realize E (indexedFormula φ)
        (extend i (extend p.val (extend X (extend e params)))) →
      Realize E (indexedFormula φ)
        (extend i (extend q.val (extend X (extend e params)))) := by
  intro i p q hqp hφ
  apply (realize_indexedFormula E φ params i q.val X e).mpr
  intro x hx hxi
  exact hmono x hx p q hqp
    ((realize_indexedFormula E φ params i p.val X e).mp hφ x hx hxi)

/-- Totality of the actual internal map sends each source index to a
represented target index, so simultaneous target requirements give all
source requirements. Surjectivity is unnecessary. -/
theorem indexed_all (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M)
    {X I e p : M} (he : IsFunction E e X I)
    (hall : ∀ i : M, E i I →
      Realize E (indexedFormula φ)
        (extend i (extend p (extend X (extend e params))))) :
    ∀ x : M, E x X → Realize E φ (extend x (extend p params)) := by
  intro x hx
  obtain ⟨i, hxi⟩ := he.2 x hx
  have hi : E i I := (rel_typed hZF he.1.1 hxi).2
  exact (realize_indexedFormula E φ params i p X e).mp (hall i hi) x hx hxi

/-- A genuinely internal injection into an internally short ordinal is
sufficient for simultaneous definable refinement over an arbitrary ground
index set X. The index set is not replaced by an external enumeration. -/
theorem exists_simultaneous_indexed_extension
    (hZF : ZFModel E) (hAC : Choice E)
    {X I e A B κ μ s : M} (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ f : M, IsInjection E f β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (he : IsInjection E e X I) (p0 : Condition hZF A B κ)
    {n : ℕ} (φ : Formula (n + 2)) (params : Fin n → M)
    (hdense : ∀ x : M, E x X → ∀ p : M, E p (conditions hZF A B κ) →
      ∃ q : M, E q (conditions hZF A B κ) ∧ Subset E p q ∧
        Realize E φ (extend x (extend q params)))
    (hmono : ∀ x : M, E x X → ∀ p q : M,
      E p (conditions hZF A B κ) → E q (conditions hZF A B κ) →
        Subset E p q → Realize E φ (extend x (extend p params)) →
          Realize E φ (extend x (extend q params))) :
    ∃ q : Condition hZF A B κ, q ≤ p0 ∧ ∀ x : M, E x X →
      Realize E φ (extend x (extend q.val params)) := by
  have hdense' : ∀ x : M, E x X → ∀ p : Condition hZF A B κ,
      ∃ q : Condition hZF A B κ, q ≤ p ∧
        Realize E φ (extend x (extend q.val params)) := by
    intro x hx p
    obtain ⟨q, hq, hpq, hφ⟩ := hdense x hx p.val p.property
    exact ⟨⟨q, hq⟩, hpq, hφ⟩
  have hmono' : ∀ x : M, E x X → ∀ p q : Condition hZF A B κ,
      q ≤ p → Realize E φ (extend x (extend p.val params)) →
        Realize E φ (extend x (extend q.val params)) := by
    intro x hx p q hpq hφ
    exact hmono x hx p.val q.val p.property q.property hpq hφ
  have hliftDense : ∀ i : M, E i I → ∀ p : M, E p (conditions hZF A B κ) →
      ∃ q : M, E q (conditions hZF A B κ) ∧ Subset E p q ∧
        Realize E (indexedFormula φ)
          (extend i (extend q (extend X (extend e params)))) := by
    intro i hi p hp
    obtain ⟨q, hqp, hψ⟩ := indexed_dense φ params he (poset hZF A B κ)
      hdense' i hi ⟨p, hp⟩
    exact ⟨q.val, q.property, hqp, hψ⟩
  have hliftMono : ∀ i : M, E i I → ∀ p q : M,
      E p (conditions hZF A B κ) → E q (conditions hZF A B κ) →
        Subset E p q → Realize E (indexedFormula φ)
          (extend i (extend p (extend X (extend e params)))) →
        Realize E (indexedFormula φ)
          (extend i (extend q (extend X (extend e params)))) := by
    intro i _ p q hp hq hpq hψ
    exact indexed_monotone φ params X e (poset hZF A B κ) hmono'
      i ⟨p, hp⟩ ⟨q, hq⟩ hpq hψ
  obtain ⟨q, hq, hall⟩ := exists_simultaneous_definable_extension hZF hAC
    hκ hI hμ hcommon hsquare p0 (indexedFormula φ) (extend X (extend e params))
    hliftDense hliftMono
  exact ⟨q, hq, indexed_all hZF φ params he.1 hall⟩

end Boffa.InternalIndexedDecisions
