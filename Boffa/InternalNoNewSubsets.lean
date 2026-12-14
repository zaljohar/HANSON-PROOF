import Boffa.InternalFullNameDecisions
import Boffa.InternalNameInterpretation
import Boffa.InternalSetNameQuotient

/-!
# No new subsets at the exact manuscript reservoir

The actual ground embedding is injective and membership preserving.
Every quotient subset of a checked subset of V_(omega squared) is proved
equal to a checked ground set, using the derived trace, the actual name
interpretation equation, and quotient Extensionality. All atomic, name,
cardinality, closure, and simultaneous-decision inputs are instantiated.
-/

namespace Boffa.InternalNoNewSubsets

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalRankReservoir InternalFullNameDecisions GroundNameMap GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def embedding (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x : M) : Carrier (atomic hZF hAC I) G hG.filter :=
  InternalCheckEmbedding.groundMap hZF (InternalManuscriptDecisions.forcing hZF hAC I)
    (orderGraph hZF hAC I) (order_representation hZF hAC I)
    (topCondition hZF hAC I) G hG.filter x

theorem embedding_injective (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G) :
    Function.Injective (embedding hZF hAC I G hG) :=
  InternalCheckEmbedding.groundMap_injective hZF
    (InternalManuscriptDecisions.forcing hZF hAC I) (orderGraph hZF hAC I)
    (order_representation hZF hAC I) (topCondition hZF hAC I)
    (le_topCondition hZF hAC I) G hG.filter

theorem embedding_member (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x y : M) :
    relation (atomic hZF hAC I) G hG.filter
      (embedding hZF hAC I G hG x) (embedding hZF hAC I G hG y) ↔ E x y :=
  InternalCheckEmbedding.groundMap_member_iff hZF
    (InternalManuscriptDecisions.forcing hZF hAC I) (orderGraph hZF hAC I)
    (order_representation hZF hAC I) (topCondition hZF hAC I)
    (le_topCondition hZF hAC I) G hG.filter x y

theorem member_embedding (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (z : Carrier (atomic hZF hAC I) G hG.filter) (X : M) :
    relation (atomic hZF hAC I) G hG.filter z (embedding hZF hAC I G hG X) ↔
      ∃ x : M, E x X ∧ z = embedding hZF hAC I G hG x :=
  InternalNameInterpretation.member_check_iff_ground hZF
    (InternalManuscriptDecisions.forcing hZF hAC I) (orderGraph hZF hAC I)
    (order_representation hZF hAC I) (topCondition hZF hAC I)
    (le_topCondition hZF hAC I) G hG z X

/-- Every subset in the entire name quotient is an old set whenever its
checked ground bound is contained in the actual manuscript reservoir. -/
theorem no_new_subsets (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (z : Carrier (atomic hZF hAC I) G hG.filter)
    (hz : ∀ w, relation (atomic hZF hAC I) G hG.filter w z →
      relation (atomic hZF hAC I) G hG.filter w (embedding hZF hAC I G hG X)) :
    ∃ Y : M, Subset E Y X ∧ z = embedding hZF hAC I G hG Y := by
  obtain ⟨Y, hYX, htrace⟩ := ground_member_trace hZF hAC hX G hG z
  refine ⟨Y, hYX, ?_⟩
  apply InternalSetNameQuotient.extensionality hZF
    (InternalManuscriptDecisions.forcing hZF hAC I) (orderGraph hZF hAC I)
    (order_representation hZF hAC I) G hG
  intro w
  constructor
  · intro hwz
    obtain ⟨x, hxX, rfl⟩ := (member_embedding hZF hAC I G hG w X).mp (hz w hwz)
    exact (embedding_member hZF hAC I G hG x Y).mpr ((htrace ⟨x, hxX⟩).mpr hwz)
  · intro hwY
    obtain ⟨x, hxY, rfl⟩ := (member_embedding hZF hAC I G hG w Y).mp hwY
    exact (htrace ⟨x, hYX x hxY⟩).mp hxY

theorem no_new_subsets_reservoir (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (z : Carrier (atomic hZF hAC I) G hG.filter)
    (hz : ∀ w, relation (atomic hZF hAC I) G hG.filter w z →
      relation (atomic hZF hAC I) G hG.filter w
        (embedding hZF hAC I G hG (reservoir hZF))) :
    ∃ Y : M, Subset E Y (reservoir hZF) ∧ z = embedding hZF hAC I G hG Y :=
  no_new_subsets hZF hAC (fun _ h => h) G hG z hz

/-- The old power set is the power set of the old bound in the full
quotient; no general Power Set axiom for the quotient is assumed. -/
theorem preserved_power_set (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G) :
    IsPowerset (relation (atomic hZF hAC I) G hG.filter)
      (embedding hZF hAC I G hG X) (embedding hZF hAC I G hG (power hZF X)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨Y, hYP, rfl⟩ := (member_embedding hZF hAC I G hG z (power hZF X)).mp hz
    have hYX := (mem_power hZF Y X).mp hYP
    intro w hw
    obtain ⟨x, hx, rfl⟩ := (member_embedding hZF hAC I G hG w Y).mp hw
    exact (embedding_member hZF hAC I G hG x X).mpr (hYX x hx)
  · intro hz
    obtain ⟨Y, hYX, rfl⟩ := no_new_subsets hZF hAC hX G hG z hz
    exact (embedding_member hZF hAC I G hG Y (power hZF X)).mpr
      ((mem_power hZF Y X).mpr hYX)

end Boffa.InternalNoNewSubsets
