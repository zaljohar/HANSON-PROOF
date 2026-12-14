import Boffa.CountableSyntax
import Boffa.GeneralFilters
import Boffa.ForcingTruth

/-!
# Constructing truth-adequate generic filters

For a countable name carrier, the actual external formula grammar and finite
valuations give countably many decision and universal-witness requirements.
Their density has been proved from the atomic forcing interface. An actual
filter through any condition therefore satisfies all the hypotheses of the
generic quotient truth theorem. Additional countably many dense predicates
can be included in the same construction.

The condition preorder need not be countable. No externally well-founded
membership relation is required. The atomic forcing structure is explicit
input data; this theorem does not itself construct the set-forcing/name
structure of an arbitrary ZF ground model.
-/

namespace Boffa.TruthGeneric

open MembershipLanguage ForcingSemantics GenericQuotient ForcingTruth

universe u v w
variable {P : Type u} [Preorder P] {Name : Type v} {Index : Type w}

/-- Both kinds of requirement, with actual formulas and finite valuations. -/
abbrev Requirement (Name : Type v) :=
  Sum (FormulaInstance Name) (UniversalInstance Name)

instance [Countable Name] : Countable (Requirement Name) := by
  unfold Requirement
  infer_instance

def requirement (F : AtomicForcing P Name) : Requirement Name → P → Prop
  | .inl r => Decision F r.2.1 r.2.2
  | .inr r => UniversalTest F r.2.1 r.2.2

theorem requirement_dense (F : AtomicForcing P Name) (r : Requirement Name) :
    Dense (requirement F r) := by
  cases r with
  | inl r => exact decision_dense F r.2.1 r.2.2
  | inr r => exact forall_test_dense F r.2.1 r.2.2

theorem adequate_of_meets (F : AtomicForcing P Name) (G : Set P)
    (hmeets : ∀ r : Requirement Name, ∃ p ∈ G, requirement F r p) :
    Adequate F G := by
  constructor
  · intro n φ env
    exact hmeets (.inl ⟨n, φ, env⟩)
  · intro n φ env
    exact hmeets (.inr ⟨n, φ, env⟩)

/-- Every starting condition lies in an actual truth-adequate filter. -/
theorem exists_adequate_filter [Countable Name]
    (F : AtomicForcing P Name) (p : P) :
    ∃ G : Set P, OrderFilter G ∧ p ∈ G ∧ Adequate F G := by
  obtain ⟨G, hG, hp, hmeet⟩ := GeneralFilters.exists_filter_meeting
    p (requirement F) (requirement_dense F)
  exact ⟨G, hG, hp, adequate_of_meets F G hmeet⟩

/-- Additional countably many dense predicates can be met without losing
any formula or universal-witness requirement. -/
theorem exists_adequate_filter_meeting [Countable Name] [Countable Index]
    (F : AtomicForcing P Name) (p : P)
    (D : Index → P → Prop) (hdense : ∀ i, Dense (D i)) :
    ∃ G : Set P, OrderFilter G ∧ p ∈ G ∧ Adequate F G ∧
      ∀ i, ∃ q ∈ G, D i q := by
  let E : Sum (Requirement Name) Index → P → Prop
    | .inl r => requirement F r
    | .inr i => D i
  have hE : ∀ i, Dense (E i) := by
    intro i
    cases i with
    | inl r => exact requirement_dense F r
    | inr i => exact hdense i
  obtain ⟨G, hG, hp, hmeet⟩ := GeneralFilters.exists_filter_meeting p E hE
  exact ⟨G, hG, hp, adequate_of_meets F G (fun r => hmeet (.inl r)),
    fun i => hmeet (.inr i)⟩

/-- The constructed filter carries an actual quotient membership structure
with the proved truth equivalence for every external formula and valuation. -/
theorem exists_quotient_with_truth [Countable Name]
    (F : AtomicForcing P Name) (p : P) :
    ∃ (G : Set P) (hG : OrderFilter G), p ∈ G ∧ Adequate F G ∧
      ∀ (n : ℕ) (φ : Formula n) (env : Fin n → Name),
        Realize (GenericQuotient.relation F G hG) φ
          (fun i => nameClass F G hG (env i)) ↔ ∃ q ∈ G, Forces F q φ env := by
  obtain ⟨G, hG, hp, hA⟩ := exists_adequate_filter F p
  exact ⟨G, hG, hp, hA, fun _ φ env => ForcingTruth.truth F G hG hA φ env⟩

/-- If a condition does not force a formula, an actual adequate quotient
through that condition makes the formula false. This is a counterexample
membership structure, not an assertion that the structure satisfies ZF. -/
theorem exists_adequate_counterexample [Countable Name]
    (F : AtomicForcing P Name) (p : P) {n : ℕ}
    (φ : Formula n) (env : Fin n → Name) (hnot : ¬ Forces F p φ env) :
    ∃ (G : Set P) (hG : OrderFilter G), p ∈ G ∧ Adequate F G ∧
      ¬ Realize (GenericQuotient.relation F G hG) φ
        (fun i => nameClass F G hG (env i)) := by
  obtain ⟨q, hqp, hneg⟩ := (not_forces_iff F φ env p).mp hnot
  obtain ⟨G, hG, hqG, hA⟩ := exists_adequate_filter F q
  refine ⟨G, hG, hG.upward q hqG p hqp, hA, ?_⟩
  exact ForcingTruth.sound F G hG hA φ.neg env hqG hneg

/-- Forcing is exactly truth in every actual adequate quotient containing
the condition. The reverse implication uses a constructed counterexample;
the universal assertion is not accepted through an empty filter class. -/
theorem forces_iff_all_adequate [Countable Name]
    (F : AtomicForcing P Name) (p : P) {n : ℕ}
    (φ : Formula n) (env : Fin n → Name) :
    Forces F p φ env ↔
      ∀ (G : Set P) (hG : OrderFilter G), Adequate F G → p ∈ G →
        Realize (GenericQuotient.relation F G hG) φ
          (fun i => nameClass F G hG (env i)) := by
  constructor
  · intro hp G hG hA hpG
    exact ForcingTruth.sound F G hG hA φ env hpG hp
  · intro hall
    by_contra hnot
    obtain ⟨G, hG, hpG, hA, hfalse⟩ := exists_adequate_counterexample F p φ env hnot
    exact hfalse (hall G hG hA hpG)

end Boffa.TruthGeneric
