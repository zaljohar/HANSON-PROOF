import Boffa.InternalGraphAction
import Boffa.InternalGroundFiniteEvaluation

namespace Boffa.InternalManuscriptAction
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFullNameDecisions InternalChoice InternalRankReservoir InternalGenericRows
  InternalGenericVertices GenericQuotient InternalNoNewSubsets InternalCopiedGraph
  InternalTupleTransport InternalRowTupleRecovery InternalRowEnumeration InternalFiniteSequences
  InternalPackedTermEvaluation

universe u
variable {M N : Type u} {E : M → M → Prop} {D : N → N → Prop}

variable {hZF : ZFModel E} {hAC : Choice E} {I C F R B L : M} {π : M ≃ M} {g : M → M}
  (l : Lift hZF hAC I C F π) (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
local notation "T" => ForcingSymmetry.transport (Lift.action l) G
local notation "hT" => Lift.generic l G hG
local notation "J" => ForcingSymmetry.quotientEquiv (Lift.action l) G (GroundPoset.Generic.filter hG)
local notation "iso" => ForcingSymmetry.quotientIso (Lift.action l) G (GroundPoset.Generic.filter hG)
local notation "src" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG
local notation "dst" => InternalSetNameZF.manuscript_zfModel hZF hAC I T hT
local notation "V" => vertex hZF hAC I G hG
local notation "W" => vertex hZF hAC I T hT
local notation "j" => embedding hZF hAC I G hG
local notation "k" => embedding hZF hAC I T hT

local notation "srcE" => relation (atomic hZF hAC I) G (GroundPoset.Generic.filter hG)
local notation "dstE" => relation (atomic hZF hAC I) T (GroundPoset.Generic.filter hT)
local notation "keys" => product hZF I (kappa hZF hAC)

def FixesKeys (hZF : ZFModel E) (hAC : Choice E) (C b : M) : Prop :=
  ∀ a x i, Rel E b a (orderedPair hZF x i) → MovesRow hZF hAC C x i x i

theorem map_tuple {b : M} (hb : IsFiniteSequence E b keys)
    (fix : FixesKeys hZF hAC C b)
    {s t X Y} (hs : IsFiniteSequence srcE s X) (ht : IsFiniteSequence dstE t Y)
    (hu : TupleImage srcE (rowFunction hZF hAC I G hG) (j b) s)
    (hv : TupleImage dstE (rowFunction hZF hAC I T hT) (k b) t) :
    J s = t := by
  obtain ⟨_,_,hs⟩ := hs
  obtain ⟨_,_,ht⟩ := ht
  apply map_relation_eq iso src dst hs.1.1 ht.1.1
  · intro u v h
    obtain ⟨a,x,i,ha,hx,hi,rfl,rfl⟩ :=
      (rel_recovered_tuple hZF hAC I G hG hb hu u v).mp h
    exact (rel_recovered_tuple hZF hAC I T hT hb hv _ _).mpr
      ⟨a,x,i,ha,hx,hi,map_old l G hG a,map_row l G hG (fix a x i ha)⟩
  · intro u v h
    obtain ⟨a,x,i,ha,hx,hi,rfl,rfl⟩ :=
      (rel_recovered_tuple hZF hAC I T hT hb hv u v).mp h
    exact ⟨j a,row hZF hAC I G hG x i,
      (rel_recovered_tuple hZF hAC I G hG hb hu _ _).mpr ⟨a,x,i,ha,hx,hi,rfl,rfl⟩,
      map_old l G hG a,map_row l G hG (fix a x i ha)⟩

theorem map_evaluated (m : GraphMotion hZF hAC I C R B g) (hB : IsRelation E B I L)
    {b code : M} (hb : IsFiniteSequence E b keys) (fix : FixesKeys hZF hAC C b)
    {s t X Y} (hs : IsFiniteSequence srcE s X) (ht : IsFiniteSequence dstE t Y)
    (hu : TupleImage srcE (rowFunction hZF hAC I G hG) (j b) s)
    (hv : TupleImage dstE (rowFunction hZF hAC I T hT) (k b) t)
    {z w} (hz : Eval srcE (copiedGraph hZF hAC I G hG R B L) (j code) s z)
    (hw : Eval dstE (copiedGraph hZF hAC I T hT R B L) (k code) t w) :
    J z = w := by
  have he : Eval dstE (J (copiedGraph hZF hAC I G hG R B L)) (J (j code)) (J s) (J z) :=
    (eval_iso iso _ _ _ _).mpr hz
  rw [map_graph l G hG m hB,map_old l G hG code,map_tuple l G hG hb fix hs ht hu hv] at he
  exact eval_unique dst he hw

end Boffa.InternalManuscriptAction
