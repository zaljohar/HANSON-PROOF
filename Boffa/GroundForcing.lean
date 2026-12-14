import Boffa.ForcingTranslation
import Boffa.GroundPoset
import Boffa.ForcingTruth

/-!
# Forcing truth for actual ground-generic filters

The first-order translation and ZF Separation construct the decision and
universal-test dense sets as objects of an arbitrary ground membership
structure. Consequently every ground-generic filter is truth-adequate; no
extra adequacy or ground-code closure hypothesis is supplied.

External countability of the ground carrier constructs the required generic
filters. The name carrier itself need not be assumed countable. The atomic
forcing laws and their actual first-order definitions remain explicit input;
this module does not yet construct the manuscript's internal set names.
-/

namespace Boffa.GroundForcing

open MembershipLanguage ForcingSemantics GenericQuotient ForcingTruth
open GroundPoset ForcingTranslation

universe u v
variable {M : Type u} {Name : Type v} {E : M → M → Prop}
variable {S : Poset E} {k : ℕ} {L : Language k} {params : Fin k → M}
variable {F : AtomicForcing (Condition S) Name} {nval : Name → M}

/-- ZF Separation turns the constructed defining formulas into actual dense
ground codes. Ground genericity therefore supplies every truth requirement. -/
theorem generic_adequate (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    {G : Set (Condition S)} (hG : Generic S G) : Adequate F G := by
  constructor
  · intro n a env
    let values : Fin (k + n) → M := Fin.addCases params (fun i : Fin n => nval (env i))
    exact hG.meets_definable hZF (L.decision a)
      values (Decision F a env)
      (fun p => by
        change Decision F a env p ↔ Realize E (L.decision a)
          (valuation params p.val (fun i => nval (env i)))
        exact (realize_decision R p a env).symm) (decision_dense F a env)
  · intro n a env
    let values : Fin (k + n) → M := Fin.addCases params (fun i : Fin n => nval (env i))
    exact hG.meets_definable hZF (L.universalTest a)
      values (UniversalTest F a env)
      (fun p => by
        change UniversalTest F a env p ↔ Realize E (L.universalTest a)
          (valuation params p.val (fun i => nval (env i)))
        exact (realize_universalTest R p a env).symm) (forall_test_dense F a env)

/-- The actual quotient truth theorem applies to every ground-generic
filter, with adequacy derived from first-order definitions and Separation. -/
theorem truth (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (G : Set (Condition S)) (hG : Generic S G)
    {n : ℕ} (a : Formula n) (env : Fin n → Name) :
    Realize (relation F G hG.filter) a (fun i => nameClass F G hG.filter (env i)) ↔
      ∃ p ∈ G, Forces F p a env :=
  ForcingTruth.truth F G hG.filter (generic_adequate hZF R hG) a env

/-- An externally countable ground carrier gives a genuine ground-generic
quotient through any starting condition, satisfying all standard truth
instances. No countability hypothesis on the name type is required. -/
theorem exists_generic_with_truth [Countable M] (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval) (p : Condition S) :
    ∃ (G : Set (Condition S)) (hG : Generic S G), p ∈ G ∧
      ∀ (n : ℕ) (a : Formula n) (env : Fin n → Name),
        Realize (relation F G hG.filter) a
          (fun i => nameClass F G hG.filter (env i)) ↔ ∃ q ∈ G, Forces F q a env := by
  obtain ⟨G, hG, hpG⟩ := GroundPoset.exists_generic S p
  exact ⟨G, hG, hpG, fun _ a env => truth hZF R G hG a env⟩

/-- Nonforcing has an actual counterexample among the ground-generic
quotients. Thus restricting the semantic characterization to ground generics
does not make it vacuous. -/
theorem exists_generic_counterexample [Countable M] (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval) (p : Condition S)
    {n : ℕ} (a : Formula n) (env : Fin n → Name) (hnot : ¬ Forces F p a env) :
    ∃ (G : Set (Condition S)) (hG : Generic S G), p ∈ G ∧
      ¬ Realize (relation F G hG.filter) a
        (fun i => nameClass F G hG.filter (env i)) := by
  obtain ⟨q, hqp, hneg⟩ := (not_forces_iff F a env p).mp hnot
  obtain ⟨G, hG, hqG⟩ := GroundPoset.exists_generic S q
  refine ⟨G, hG, hG.filter.upward q hqG p hqp, ?_⟩
  exact ForcingTruth.sound F G hG.filter (generic_adequate hZF R hG) a.neg env hqG hneg

/-- Forcing is exactly truth in every actual ground-generic quotient
through the condition. The reverse direction constructs a counterexample. -/
theorem forces_iff_all_ground_generic [Countable M] (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval) (p : Condition S)
    {n : ℕ} (a : Formula n) (env : Fin n → Name) :
    Forces F p a env ↔
      ∀ (G : Set (Condition S)) (hG : Generic S G), p ∈ G →
        Realize (relation F G hG.filter) a
          (fun i => nameClass F G hG.filter (env i)) := by
  constructor
  · intro hp G hG hpG
    exact ForcingTruth.sound F G hG.filter (generic_adequate hZF R hG) a env hpG hp
  · intro hall
    by_contra hnot
    obtain ⟨G, hG, hpG, hfalse⟩ := exists_generic_counterexample hZF R p a env hnot
    exact hfalse (hall G hG hpG)

/-- The truth value in a specified ground generic is determined by one of
its actual conditions, uniformly across all ground-generic comparisons. -/
theorem local_decision (hZF : ZFModel E)
    (R : Representation L E params F Subtype.val nval)
    (G : Set (Condition S)) (hG : Generic S G)
    {n : ℕ} (a : Formula n) (env : Fin n → Name) :
    ∃ p ∈ G, ∀ (H : Set (Condition S)) (hH : Generic S H), p ∈ H →
      (Realize (relation F H hH.filter) a
          (fun i => nameClass F H hH.filter (env i)) ↔
        Realize (relation F G hG.filter) a
          (fun i => nameClass F G hG.filter (env i))) := by
  obtain ⟨p, hpG, hp⟩ := ForcingTruth.local_decision F G hG.filter
    (generic_adequate hZF R hG) a env
  exact ⟨p, hpG, fun H hH hpH => hp H hH.filter (generic_adequate hZF R hH) hpH⟩

end Boffa.GroundForcing
