import Boffa.InitialEmbedding
import Boffa.InternalSetNameZF

/-!
# The actual check map as an initial membership embedding

All fields come from the proved full-name quotient and its occurrence
interpretation. Abstract transport results now apply without any extra
embedding, ordinal, or function-preservation assumption.
-/

namespace Boffa.InternalCheckTransport

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalSetNameForcing GroundPoset GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def checkEmbedding (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G) :
    InitialEmbedding E (relation (atomic hZF S r horder) G hG.filter) where
  toFun := InternalCheckEmbedding.groundMap hZF S r horder t G hG.filter
  injective := InternalCheckEmbedding.groundMap_injective hZF S r horder t htop G hG.filter
  mem_iff := InternalCheckEmbedding.groundMap_member_iff hZF S r horder t htop G hG.filter
  members := fun X z hz =>
    (InternalNameInterpretation.member_check_iff_ground hZF S r horder t htop G hG z X).mp hz

theorem checkEmbedding_apply (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G) (x : M) :
    checkEmbedding hZF S r horder t htop G hG x =
      InternalCheckEmbedding.groundMap hZF S r horder t G hG.filter x := rfl

end Boffa.InternalCheckTransport
