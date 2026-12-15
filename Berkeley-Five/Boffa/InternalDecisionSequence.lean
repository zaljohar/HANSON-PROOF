import Boffa.InternalChoiceRecursion
import Boffa.InternalHistoryInvariant
import Boffa.InternalDenseFamilies
import Boffa.InternalFamilyClosure

/-!
# Actual internal decision sequences and simultaneous refinement

The sequence of conditions is constructed here as an actual ground object
by bounded internal recursion and ordinary internal Choice. Internal
induction proves that the constructed histories are increasing under graph
inclusion. The previously proved union-closure theorem then supplies one
condition refining every member of the sequence.

The ordinal and cardinal-arithmetic witnesses remain explicit hypotheses.
They have not yet been constructed for the manuscript's particular κ.
All density predicates below refer to actual ground sets or one fixed
standard first-order formula. No external sequence is assumed to be coded.
-/

namespace Boffa.InternalDecisionSequence

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionFamilies InternalForcing InternalFamilyClosure InternalChoice
  InternalOrdinals InternalFunctionRestrictions InternalChoiceRecursion
  InternalHistoryInvariant InternalDenseFamilies

universe u
variable {M : Type u} {E : M → M → Prop}

/-- An actual short increasing history, each member extending p₀, has
an actual common extension that also extends p₀. The empty history is
handled by p₀ itself. -/
theorem history_has_extension (hZF : ZFModel E) (hAC : Choice E)
    {g i I A B κ μ s : M} (hκ : IsOrdinal E κ) (hI : E I κ)
    (hi : E i I) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ e : M, IsInjection E e β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (p0 : Condition hZF A B κ)
    (hg : IsFunction E g i (conditions hZF A B κ))
    (hgood : GoodHistory E g i p0.val) :
    ∃ r : Condition hZF A B κ, Subset E p0.val r.val ∧
      ∀ j p : M, E j i → Rel E g j p → Subset E p r.val := by
  classical
  by_cases hne : ∃ j : M, E j i
  · obtain ⟨j, hj⟩ := hne
    obtain ⟨p, hjp⟩ := hg.2 j hj
    have hp : E p (conditions hZF A B κ) := (rel_typed hZF hg.1.1 hjp).2
    obtain ⟨r, _, hr⟩ := exists_chain_lowerBound_of_cardinal_witnesses hZF hAC
      hκ (hκ.1 I hI i hi) hμ hcommon hsquare hg hgood.1
    have hpr : Subset E p r.val := hr ⟨p, hp⟩ ⟨j, hj, hjp⟩
    refine ⟨r, ?_, ?_⟩
    · intro z hz
      exact hpr z (hgood.2 j p hj hjp z hz)
    · intro k q hk hkq
      exact hr ⟨q, (rel_typed hZF hg.1.1 hkq).2⟩ ⟨k, hk, hkq⟩
  · refine ⟨p0, (fun _ hz => hz), ?_⟩
    intro j p hj _
    exact False.elim (hne ⟨j, hj⟩)

/-- The decision step is genuinely total. For good histories, closure
and density produce a next condition. Other histories have the explicit
default p₀; the internal induction later proves that those defaults are
never used along the resulting recursion. -/
theorem decisionStep_total (hZF : ZFModel E) (hAC : Choice E)
    {D I A B κ μ s : M} (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ e : M, IsInjection E e β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (p0 : Condition hZF A B κ)
    (hD : IsFunction E D I (power hZF (conditions hZF A B κ)))
    (hdense : ∀ i d : M, E i I → Rel E D i d →
      Dense E (conditions hZF A B κ) d) :
    ∀ i : M, E i I → ∀ g : M,
      IsFunction E g i (conditions hZF A B κ) →
        ∃ y : M, E y (conditions hZF A B κ) ∧ DecisionStep E D g i p0.val y := by
  classical
  intro i hi g hg
  by_cases hgood : GoodHistory E g i p0.val
  · obtain ⟨r, hp0r, hr⟩ := history_has_extension hZF hAC hκ hI hi hμ
      hcommon hsquare p0 hg hgood
    obtain ⟨d, hid⟩ := hD.2 i hi
    obtain ⟨y, hy, hry, hyd⟩ := hdense i d hi hid r.val r.property
    refine ⟨y, hy, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_, d, hid, hyd⟩
      · intro z hz
        exact hry z (hp0r z hz)
      · intro j p hj hjp z hz
        exact hry z (hr j p hj hjp z hz)
    · intro hbad
      exact False.elim (hbad hgood)
  · exact ⟨p0.val, p0.property, (fun h => False.elim (hgood h)), fun _ => rfl⟩

 /-- Construct the entire sequence as one actual ground graph. The
 initial condition, increasing histories, and membership in every chosen
 dense set are conclusions of this construction. -/
theorem exists_decision_sequence (hZF : ZFModel E) (hAC : Choice E)
    {D I A B κ μ s : M} (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ e : M, IsInjection E e β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (p0 : Condition hZF A B κ)
    (hD : IsFunction E D I (power hZF (conditions hZF A B κ)))
    (hdense : ∀ i d : M, E i I → Rel E D i d →
      Dense E (conditions hZF A B κ) d) :
    ∃ F : M, IsFunction E F I (conditions hZF A B κ) ∧
      GoodHistory E F I p0.val ∧
      ∀ i y : M, E i I → Rel E F i y → ∃ d : M, Rel E D i d ∧ E y d := by
  let params : Fin 2 → M := params2 D p0.val
  have hstep : ∀ i : M, E i I → ∀ g : M,
      IsFunction E g i (conditions hZF A B κ) → ∃ y : M,
        E y (conditions hZF A B κ) ∧
          Realize E decisionStepFormula (extend i (extend g (extend y params))) := by
    intro i hi g hg
    obtain ⟨y, hy, hnext⟩ := decisionStep_total hZF hAC hκ hI hμ
      hcommon hsquare p0 hD hdense i hi g hg
    exact ⟨y, hy, (realize_decisionStepFormula E _).mpr hnext⟩
  obtain ⟨F, hF, hrec⟩ := exists_bounded_choice_recursion hZF hAC
    (isOrdinal_of_mem hκ hI) decisionStepFormula params (conditions hZF A B κ) hstep
  have hrec' : ∀ i y : M, E i I → Rel E F i y →
      DecisionStep E D (restrict hZF F i) i p0.val y := by
    intro i y hi hiy
    exact (realize_decisionStepFormula E _).mp (hrec i y hi hiy)
  exact ⟨F, hF, decision_history hZF (isOrdinal_of_mem hκ hI) hrec',
    decision_meets hZF (isOrdinal_of_mem hκ hI) hrec'⟩

/-- Every internally short, internally coded family of dense open subsets
of the constructed condition poset has dense intersection, under the
displayed cardinal witnesses. The decision sequence is constructed in
the proof, rather than supplied as a hypothesis. -/
theorem exists_simultaneous_extension (hZF : ZFModel E) (hAC : Choice E)
    {D I A B κ μ s : M} (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ e : M, IsInjection E e β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (p0 : Condition hZF A B κ)
    (hD : IsFunction E D I (power hZF (conditions hZF A B κ)))
    (hdense : ∀ i d : M, E i I → Rel E D i d →
      Dense E (conditions hZF A B κ) d)
    (hopen : ∀ i d : M, E i I → Rel E D i d →
      DownwardClosed E (conditions hZF A B κ) d) :
    ∃ q : Condition hZF A B κ, q ≤ p0 ∧
      ∀ i d : M, E i I → Rel E D i d → E q.val d := by
  classical
  by_cases hne : ∃ i : M, E i I
  · obtain ⟨F, hF, hgood, hmeet⟩ := exists_decision_sequence hZF hAC hκ hI hμ
      hcommon hsquare p0 hD hdense
    obtain ⟨q, _, hq⟩ := exists_chain_lowerBound_of_cardinal_witnesses hZF hAC
      hκ hI hμ hcommon hsquare hF hgood.1
    refine ⟨q, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hne
      obtain ⟨p, hip⟩ := hF.2 i hi
      have hp := (rel_typed hZF hF.1.1 hip).2
      have hpq : Subset E p q.val := hq ⟨p, hp⟩ ⟨i, hi, hip⟩
      intro z hz
      exact hpq z (hgood.2 i p hi hip z hz)
    · intro i d hi hid
      obtain ⟨p, hip⟩ := hF.2 i hi
      obtain ⟨d', hid', hpd'⟩ := hmeet i p hi hip
      have heq : d' = d := hD.1.2 i d' d hid' hid
      subst d'
      have hp := (rel_typed hZF hF.1.1 hip).2
      exact hopen i d hi hid p q.val hpd' q.property (hq ⟨p, hp⟩ ⟨i, hi, hip⟩)
  · refine ⟨p0, (fun _ hz => hz), ?_⟩
    intro i d hi _
    exact False.elim (hne ⟨i, hi⟩)

/-- A uniform first-order family of dense persistent requirements has
one simultaneous stronger condition. Its ground family and decision
sequence are both constructed, not assumed. -/
theorem exists_simultaneous_definable_extension (hZF : ZFModel E) (hAC : Choice E)
    {I A B κ μ s : M} (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ e : M, IsInjection E e β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (p0 : Condition hZF A B κ) {n : ℕ} (φ : Formula (n + 2)) (params : Fin n → M)
    (hdense : ∀ i : M, E i I → ∀ p : M, E p (conditions hZF A B κ) →
      ∃ q : M, E q (conditions hZF A B κ) ∧ Subset E p q ∧
        Realize E φ (extend i (extend q params)))
    (hmono : ∀ i : M, E i I → ∀ p q : M,
      E p (conditions hZF A B κ) → E q (conditions hZF A B κ) →
        Subset E p q → Realize E φ (extend i (extend p params)) →
          Realize E φ (extend i (extend q params))) :
    ∃ q : Condition hZF A B κ, q ≤ p0 ∧ ∀ i : M, E i I →
      Realize E φ (extend i (extend q.val params)) := by
  let C := conditions hZF A B κ
  let D := definableFamily hZF φ params I C
  have hD : IsFunction E D I (power hZF C) := definableFamily_function hZF φ params I C
  obtain ⟨q, hq, hmeet⟩ := exists_simultaneous_extension hZF hAC hκ hI hμ
    hcommon hsquare p0 hD (definableFamily_dense hZF hdense)
    (definableFamily_downwardClosed hZF hmono)
  refine ⟨q, hq, ?_⟩
  intro i hi
  obtain ⟨d, hid⟩ := hD.2 i hi
  exact ((definableFamily_members hZF hid q.val).mp (hmeet i d hi hid)).2

end Boffa.InternalDecisionSequence
