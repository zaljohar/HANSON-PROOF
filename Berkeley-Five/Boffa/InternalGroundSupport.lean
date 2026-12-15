import Boffa.InternalForcingDecisions
import Boffa.GroundSupport

/-!
# Ground pullbacks with simultaneous-decision density discharged

The internally constructed decision sequence now supplies the density premise
used by the earlier ground-pullback and symmetry theorems. These endpoints use
the actual internal condition poset, explicit cardinal witnesses, and an
actual injection of the original ground index set into a short ordinal.

The remaining atomic/name presentation and its first-order representation
are explicit inputs. The unique evaluator and the compatible symmetry data
are also still required by the invariant conclusion. In particular these
theorems do not construct the full set-name extension, its ZF schemas, the
manuscript evaluator through L(A), or its internally finite stabilizer.
-/

namespace Boffa.InternalGroundSupport

open MembershipLanguage InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalChoice InternalForcingDecisions
  ForcingSemantics GenericQuotient ForcingTranslation GroundNameMap GroundSupport

universe u v
variable {M : Type u} {Name : Type v} {E : M → M → Prop}

/-- A ground generic has an actual ground truth pullback on an internally
small definably named ground domain. Both the simultaneous-decision density
and the ground subset are proved rather than supplied as assumptions. -/
theorem generic_has_uniform_ground_pullback
    (hZF : ZFModel E) (hAC : Choice E)
    {A B κ I μ s D e : M} (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ f : M, IsInjection E f β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (he : IsInjection E e D I)
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (InternalForcing.Condition hZF A B κ) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (G : Set (InternalForcing.Condition hZF A B κ))
    (hG : GroundPoset.Generic (InternalForcing.poset hZF A B κ) G) :
    ∃ p ∈ G, ∃ Y : M, IsForcingPullback F p τ a env Y ∧
      ∀ (H : Set (InternalForcing.Condition hZF A B κ))
        (hH : GroundPoset.Generic (InternalForcing.poset hZF A B κ) H), p ∈ H →
        ∀ x : Domain E D,
          (E x.val Y ↔ Realize (relation F H hH.filter) a
            (fun i => nameClass F H hH.filter (extend (τ x) env i))) :=
  GroundNameMap.generic_has_uniform_ground_pullback hZF R dτ a env
    (indexed_decisions_dense hZF hAC hκ hI hμ hcommon hsquare he R dτ a env) G hG

/-- In particular the truth trace in the originally supplied generic
quotient is an actual ground subset of D. No countability hypothesis is
needed once that generic is supplied. -/
theorem exists_ground_truth_pullback
    (hZF : ZFModel E) (hAC : Choice E)
    {A B κ I μ s D e : M} (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ f : M, IsInjection E f β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (he : IsInjection E e D I)
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (InternalForcing.Condition hZF A B κ) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (G : Set (InternalForcing.Condition hZF A B κ))
    (hG : GroundPoset.Generic (InternalForcing.poset hZF A B κ) G) :
    ∃ Y : M, Subset E Y D ∧ ∀ x : Domain E D,
      E x.val Y ↔ Realize (relation F G hG.filter) a
        (fun i => nameClass F G hG.filter (extend (τ x) env i)) := by
  obtain ⟨p, hpG, Y, hY, hUniform⟩ := generic_has_uniform_ground_pullback
    hZF hAC hκ hI hμ hcommon hsquare he R dτ a env G hG
  exact ⟨Y, hY.1, hUniform G hG hpG⟩

/-- The general invariant-pullback endpoint on the actual internal poset
no longer assumes dense simultaneous decisions. The actual cardinal
witnesses, atomic representation, unique evaluator, and symmetry premises
remain explicit and must be instantiated for manuscript Lemma 2. -/
theorem exists_ground_invariant_pullback [Countable M]
    (hZF : ZFModel E) (hAC : Choice E)
    {A B κ I μ s D e : M} (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ f : M, IsInjection E f β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (he : IsInjection E e D I)
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (InternalForcing.Condition hZF A B κ) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (eval : Formula (n + 1)) (env : Fin n → Name)
    (G : Set (InternalForcing.Condition hZF A B κ))
    (hG : GroundPoset.Generic (InternalForcing.poset hZF A B κ) G)
    (hUnique : Realize (relation F G hG.filter) eval.existsUnique
      (fun i => nameClass F G hG.filter (env i)))
    (z : Carrier F G hG.filter)
    (hz : Realize (relation F G hG.filter) eval
      (extend z (fun i => nameClass F G hG.filter (env i)))) :
    ∃ p ∈ G, ∃ Y : M, Subset E Y D ∧
      (∀ x : Domain E D,
        E x.val Y ↔ relation F G hG.filter (nameClass F G hG.filter (τ x)) z) ∧
      InvariantAt F τ env p Y :=
  GroundSupport.exists_ground_invariant_pullback hZF R dτ eval env
    (indexed_decisions_dense hZF hAC hκ hI hμ hcommon hsquare he R dτ
      (ForcingPullback.memberAssertion eval) env) G hG hUnique z hz

end Boffa.InternalGroundSupport
