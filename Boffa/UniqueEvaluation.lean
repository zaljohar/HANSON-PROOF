import Boffa.ForcingPullback
import Boffa.GroundForcing

/-!
# Unique evaluation turns ordinary decisions into pullback descriptions

An actual standard formula expresses existence and uniqueness of the value
of a fixed evaluator. In every membership structure, negating the assertion
that this unique value contains an input implies the corresponding universal
nonmembership assertion. The ground-generic characterization of forcing
transfers this logical fact to the recursively defined forcing relation.

The ground carrier may be externally ill-founded or omega-nonstandard. Its
external countability supplies the generic quotients used by the proved
characterization; no countability of the name type is required. The intended
internal evaluator and its unique-value theorem still need construction.
-/

namespace Boffa.MembershipLanguage

/-- The existing pure syntax expresses one and only one value satisfying
the evaluator. The inner binder compares a candidate value with the outer
existential witness and retains the same parameter tuple. -/
def Formula.existsUnique {n : ℕ} (eval : Formula (n + 1)) : Formula n :=
  (eval.and (.all ((eval.rename ForcingPullback.evaluatorVars).implies
    (Formula.equal (n := n + 2) 0 1)))).exists_

universe u
variable {M : Type u}

@[simp]
theorem realize_existsUnique {E : M → M → Prop} {n : ℕ}
    (eval : Formula (n + 1)) (env : Fin n → M) :
    Realize E eval.existsUnique env ↔
      ∃! z : M, Realize E eval (extend z env) := by
  simp only [Formula.existsUnique, realize_exists, realize_and, Realize,
    realize_rename, ForcingPullback.evaluator_valuation, ExistsUnique]
  rfl

end Boffa.MembershipLanguage

namespace Boffa.ForcingPullback

open MembershipLanguage

universe u
variable {M : Type u}

/-- The assertion's semantics is ordinary membership in every evaluator
value, over the whole carrier of the given structure. -/
theorem realize_memberAssertion {E : M → M → Prop} {n : ℕ}
    (eval : Formula (n + 1)) (env : Fin n → M) (x : M) :
    Realize E (memberAssertion eval) (extend x env) ↔
      ∀ z : M, Realize E eval (extend z env) → E x z := by
  simp only [memberAssertion, Realize, realize_rename, evaluator_valuation]
  rfl

/-- The negative assertion denies membership in every evaluator value. -/
theorem realize_nonmemberAssertion {E : M → M → Prop} {n : ℕ}
    (eval : Formula (n + 1)) (env : Fin n → M) (x : M) :
    Realize E (nonmemberAssertion eval) (extend x env) ↔
      ∀ z : M, Realize E eval (extend z env) → ¬ E x z := by
  simp only [nonmemberAssertion, Realize, realize_rename,
    evaluator_valuation, realize_neg]
  rfl

end Boffa.ForcingPullback

namespace Boffa.UniqueEvaluation

open MembershipLanguage ForcingSemantics GenericQuotient ForcingPullback
open GroundPoset ForcingTranslation

universe u v
variable {M : Type u} {Name : Type v} {E : M → M → Prop}

/-- Unique evaluation has an actual evaluator value. -/
theorem existence_of_unique {n : ℕ} (eval : Formula (n + 1)) (env : Fin n → M)
    (hunique : Realize E eval.existsUnique env) :
    Realize E eval.exists_ env := by
  obtain ⟨z, hz, _⟩ := (realize_existsUnique eval env).mp hunique
  exact (realize_exists eval env).mpr ⟨z, hz⟩

/-- When evaluation is unique, its membership assertion is exactly actual
membership in any displayed evaluator value. -/
theorem memberAssertion_iff_at_unique {n : ℕ} (eval : Formula (n + 1))
    (env : Fin n → M) (x z : M)
    (hunique : Realize E eval.existsUnique env)
    (hz : Realize E eval (extend z env)) :
    Realize E (memberAssertion eval) (extend x env) ↔ E x z := by
  obtain ⟨v, _hv, huniq⟩ := (realize_existsUnique eval env).mp hunique
  have hzv := huniq z hz
  constructor
  · intro h
    exact (realize_memberAssertion eval env x).mp h z hz
  · intro hxz
    apply (realize_memberAssertion eval env x).mpr
    intro w hw
    have hwz : w = z := (huniq w hw).trans hzv.symm
    simpa only [hwz] using hxz

/-- With a unique evaluator value, failure of its universal membership
assertion gives its universal nonmembership assertion. -/
theorem nonmember_of_unique {n : ℕ} (eval : Formula (n + 1))
    (env : Fin n → M) (x : M) (hunique : Realize E eval.existsUnique env)
    (hnot : ¬ Realize E (memberAssertion eval) (extend x env)) :
    Realize E (nonmemberAssertion eval) (extend x env) := by
  obtain ⟨z, _hz, huniq⟩ := (realize_existsUnique eval env).mp hunique
  have hnz : ¬ E x z := by
    intro hxz
    apply hnot
    apply (realize_memberAssertion eval env x).mpr
    intro w hw
    simpa only [huniq w hw] using hxz
  apply (realize_nonmemberAssertion eval env x).mpr
  intro w hw
  simpa only [huniq w hw] using hnz

variable {S : Poset E} {k : ℕ} {L : Language k} {params : Fin k → M}
variable {F : AtomicForcing (Condition S) Name} {nval : Name → M}

/-- Forced unique evaluation entails forced existence. The semantic
characterization is proved using actual ground-generic quotients. -/
theorem forces_exists_of_unique [Countable M] (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (p : Condition S) {n : ℕ} (eval : Formula (n + 1)) (env : Fin n → Name)
    (hunique : Forces F p eval.existsUnique env) :
    Forces F p eval.exists_ env := by
  apply (GroundForcing.forces_iff_all_ground_generic hZF R p eval.exists_ env).mpr
  intro G hG hpG
  have hu := (GroundForcing.forces_iff_all_ground_generic hZF R p
    eval.existsUnique env).mp hunique G hG hpG
  exact existence_of_unique eval (fun i => nameClass F G hG.filter (env i)) hu

/-- A negative ordinary decision becomes the exact negative description
used by the forcing pullback comparison, provided unique evaluation is
forced at the same condition. -/
theorem forces_nonmember_of_unique [Countable M] (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (p : Condition S) {n : ℕ} (eval : Formula (n + 1))
    (env : Fin n → Name) (x : Name)
    (hunique : Forces F p eval.existsUnique env)
    (hnot : Forces F p (memberAssertion eval).neg (extend x env)) :
    Forces F p (nonmemberAssertion eval) (extend x env) := by
  apply (GroundForcing.forces_iff_all_ground_generic hZF R p
    (nonmemberAssertion eval) (extend x env)).mpr
  intro G hG hpG
  have hu := (GroundForcing.forces_iff_all_ground_generic hZF R p
    eval.existsUnique env).mp hunique G hG hpG
  have hn := (GroundForcing.forces_iff_all_ground_generic hZF R p
    (memberAssertion eval).neg (extend x env)).mp hnot G hG hpG
  have hneg : ¬ Realize (relation F G hG.filter) (memberAssertion eval)
      (extend (nameClass F G hG.filter x) (fun i => nameClass F G hG.filter (env i))) := by
    simpa only [realize_neg, map_extend] using hn
  have hout := nonmember_of_unique eval (fun i => nameClass F G hG.filter (env i))
    (nameClass F G hG.filter x) hu hneg
  simpa only [map_extend] using hout

end Boffa.UniqueEvaluation
