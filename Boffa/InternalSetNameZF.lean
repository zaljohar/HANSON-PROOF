import Boffa.InternalSetNamePowerSet
import Boffa.InternalSetNameSeparation
import Boffa.InternalSetNameReplacement
import Boffa.InternalSetNameInfinity
import Boffa.InternalSetNameFoundation
import Boffa.InternalNoNewSubsets

/-!
# A full ZF generic extension at the manuscript's exact forcing cardinal

All nine fields, including complete standard Separation and Replacement,
are assembled from the actual full name quotient. An arbitrary possibly
externally ill-founded ground model is allowed. External countability is
used only in the wrapper that constructs a ground-generic filter.

The exact manuscript specialization constructs its order representation,
largest condition, faithful ground embedding, and no-new-subsets theorem.
This is an extension-model theorem. It does not construct the copied graph,
L(A), finite-support evaluator, or the final consistency interpretation.
-/

namespace Boffa.InternalSetNameZF

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalSetNameForcing GroundPoset GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Every axiom and every standard schema instance holds on the entire
actual generic quotient. None of the ZF fields is an input hypothesis. -/
theorem zfModel (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G) :
    ZFModel (relation (atomic hZF S r horder) G hG.filter) where
  extensionality := InternalSetNameQuotient.extensionality hZF S r horder G hG
  empty_set := InternalSetNameQuotient.empty_set hZF S r horder G hG.filter
  pairing := InternalSetNameQuotient.pairing hZF S r horder G hG
  union := InternalSetNameQuotient.union_axiom hZF S r horder G hG
  power_set := InternalSetNamePowerSet.power_set hZF S r horder G hG
  infinity := InternalSetNameInfinity.quotient_infinity hZF S r horder t htop G hG
  separation := InternalSetNameSeparation.separation hZF S r horder G hG
  replacement := InternalSetNameReplacement.replacement hZF S r horder G hG
  foundation := InternalSetNameFoundation.quotient_foundation hZF S r horder G hG

theorem exists_generic_zfModel [Countable M] (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t) (p : Condition S) :
    ∃ (G : Set (Condition S)) (hG : Generic S G), p ∈ G ∧
      ZFModel (relation (atomic hZF S r horder) G hG.filter) := by
  obtain ⟨G, hG, hpG⟩ := GroundPoset.exists_generic S p
  exact ⟨G, hG, hpG, zfModel hZF S r horder t htop G hG⟩

theorem quotient_countable [Countable M] (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : OrderFilter G) :
    Countable (Carrier (atomic hZF S r horder) G hG) := by
  infer_instance

/-- The full ZF theorem for the actual exact-cardinal triple forcing.
The ground model's ordinary internal Choice supplies the cardinal witnesses;
all name and atomic interfaces have already been constructed. -/
theorem manuscript_zfModel (hZF : ZFModel E) (hAC : InternalChoice.Choice E) (I : M)
    (G : Set (InternalFullNameDecisions.Condition hZF hAC I))
    (hG : Generic (InternalManuscriptDecisions.forcing hZF hAC I) G) :
    ZFModel (relation (InternalFullNameDecisions.atomic hZF hAC I) G hG.filter) :=
  zfModel hZF (InternalManuscriptDecisions.forcing hZF hAC I)
    (InternalFullNameDecisions.orderGraph hZF hAC I)
    (InternalFullNameDecisions.order_representation hZF hAC I)
    (InternalFullNameDecisions.topCondition hZF hAC I)
    (InternalFullNameDecisions.le_topCondition hZF hAC I) G hG

/-- A constructed countable full ZF extension, with a faithful ground copy
and no new subsets of any old subset of the manuscript reservoir. These are
simultaneous facts about the same poset, filter, quotient, and embedding. -/
theorem exists_manuscript_extension [Countable M] (hZF : ZFModel E)
    (hAC : InternalChoice.Choice E) (I : M) :
    ∃ (G : Set (InternalFullNameDecisions.Condition hZF hAC I))
      (hG : Generic (InternalManuscriptDecisions.forcing hZF hAC I) G),
      Countable (Carrier (InternalFullNameDecisions.atomic hZF hAC I) G hG.filter) ∧
      ZFModel (relation (InternalFullNameDecisions.atomic hZF hAC I) G hG.filter) ∧
      Function.Injective (InternalNoNewSubsets.embedding hZF hAC I G hG) ∧
      (∀ x y : M, relation (InternalFullNameDecisions.atomic hZF hAC I) G hG.filter
        (InternalNoNewSubsets.embedding hZF hAC I G hG x)
        (InternalNoNewSubsets.embedding hZF hAC I G hG y) ↔ E x y) ∧
      (∀ X : M, Subset E X (InternalRankReservoir.reservoir hZF) →
        ∀ z : Carrier (InternalFullNameDecisions.atomic hZF hAC I) G hG.filter,
          (∀ w, relation (InternalFullNameDecisions.atomic hZF hAC I) G hG.filter w z →
            relation (InternalFullNameDecisions.atomic hZF hAC I) G hG.filter w
              (InternalNoNewSubsets.embedding hZF hAC I G hG X)) →
          ∃ Y : M, Subset E Y X ∧
            z = InternalNoNewSubsets.embedding hZF hAC I G hG Y) := by
  obtain ⟨G, hG⟩ := InternalManuscriptDecisions.exists_generic hZF hAC I
  refine ⟨G, hG, ?_, manuscript_zfModel hZF hAC I G hG,
    InternalNoNewSubsets.embedding_injective hZF hAC I G hG,
    InternalNoNewSubsets.embedding_member hZF hAC I G hG, ?_⟩
  · infer_instance
  · intro X hX z hz
    exact InternalNoNewSubsets.no_new_subsets hZF hAC hX G hG z hz

end Boffa.InternalSetNameZF
