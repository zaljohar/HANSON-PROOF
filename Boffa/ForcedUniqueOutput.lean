import Boffa.CommonConditionStabilizer
import Boffa.UniqueEvaluation

/-!
# Equality of two forced evaluator outputs

The common-condition stabilizer theorem in v22 takes forced equality of its
output names as an explicit hypothesis. This module shows how to obtain such
an equality from a *single* condition forcing unique evaluation and forcing
both names to satisfy the same evaluator.

We use the already proved semantic characterization of forcing by all actual
ground-generic quotients. In particular this argument does not identify the
two quotients arising from a forcing permutation and does not postulate an
invariant syntactic name.

It remains necessary to show that the transformed evaluation and original
evaluation have the same input parameters and are both forced at the common
condition. The manuscript's specific name symmetry is not built here.
-/

namespace Boffa.ForcedUniqueOutput

open Boffa.MembershipLanguage Boffa.ForcingSemantics
open Boffa.GenericQuotient Boffa.GroundPoset Boffa.ForcingTranslation

universe u v
variable {M : Type u} {Name : Type v} {E : M → M → Prop}
variable {S : Poset E} {k : ℕ} {L : Language k}
variable {params : Fin k → M}
variable {F : AtomicForcing (Condition S) Name} {nval : Name → M}

/-- Two names forced to satisfy one uniquely-valued formula at the same
condition are forced equal at that condition.  The formula code and the
parameter tuple are identical in both evaluation assertions. -/
theorem eqv_of_forced_unique_evaluation [Countable M]
    (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (p : Condition S) {n : ℕ} (eval : Formula (n + 1))
    (env : Fin n → Name) (a b : Name)
    (hUnique : Forces F p eval.existsUnique env)
    (ha : Forces F p eval (extend a env))
    (hb : Forces F p eval (extend b env)) :
    F.eqv p a b := by
  let pairEnv : Fin 2 → Name := fun i => if i = 0 then a else b
  have hForced : Forces F p (Formula.equal 0 1) pairEnv := by
    apply (Boffa.GroundForcing.forces_iff_all_ground_generic hZF R p
      (Formula.equal 0 1) pairEnv).mpr
    intro G hG hpG
    let qenv : Fin n → Carrier F G hG.filter :=
      fun i => nameClass F G hG.filter (env i)
    have hu : Realize (relation F G hG.filter) eval.existsUnique qenv :=
      (Boffa.GroundForcing.forces_iff_all_ground_generic hZF R p
        eval.existsUnique env).mp hUnique G hG hpG
    have hA : Realize (relation F G hG.filter) eval
        (extend (nameClass F G hG.filter a) qenv) := by
      simpa only [map_extend] using (Boffa.GroundForcing.forces_iff_all_ground_generic hZF R p
        eval (extend a env)).mp ha G hG hpG
    have hB : Realize (relation F G hG.filter) eval
        (extend (nameClass F G hG.filter b) qenv) := by
      simpa only [map_extend] using (Boffa.GroundForcing.forces_iff_all_ground_generic hZF R p
        eval (extend b env)).mp hb G hG hpG
    obtain ⟨z, hz, huniq⟩ :=
      (Boffa.MembershipLanguage.realize_existsUnique eval qenv).mp hu
    have hEq : nameClass F G hG.filter a = nameClass F G hG.filter b :=
      (huniq _ hA).trans (huniq _ hB).symm
    simpa [Realize, pairEnv] using hEq
  exact hForced


/-- A direct link to v22's common-condition criterion: forced unique
 evaluation replaces the previously independent forced-output-equality
 hypothesis. The concrete input-name action, common extension, and forcing
 of both evaluation instances are still explicit obligations. -/
theorem invariant_of_common_condition_and_unique_evaluation [Countable M]
    (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (σ : Boffa.ForcingSymmetry.Symmetry F)
    {X : Type*} (g : X ≃ X) (input : X → Name)
    (output : Name) (Y : X → Prop) (p q : Condition S)
    (hqOriginal : q ≤ p)
    (hqTransformed : q ≤ σ.condition p)
    (hInput : ∀ x, σ.names (input x) = input (g x))
    {n : ℕ} (eval : Formula (n + 1)) (env : Fin n → Name)
    (hUnique : Forces F q eval.existsUnique env)
    (hOriginalEval : Forces F q eval (extend output env))
    (hTransportedEval : Forces F q eval (extend (σ.names output) env))
    (hPositive : ∀ x, Y x → F.member p (input x) output)
    (hNegative : ∀ x, ¬ Y x →
      ∀ r, r ≤ p → ¬ F.member r (input x) output) :
    ∀ x, Y (g x) ↔ Y x := by
  have hEq : F.eqv q (σ.names output) output :=
    eqv_of_forced_unique_evaluation hZF R q eval env
      (σ.names output) output hUnique hTransportedEval hOriginalEval
  exact Boffa.CommonConditionStabilizer.invariant_of_common_condition
    σ g input output Y p q hqOriginal hqTransformed
    hInput hEq hPositive hNegative

end Boffa.ForcedUniqueOutput
