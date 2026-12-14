import Boffa.InternalSupportCondition

namespace Boffa.InternalSupportComparison
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFiniteSequences InternalTupleTransport InternalPackedTermEvaluation
  InternalChoice InternalRankReservoir InternalFullNameDecisions InternalGenericVertices
  GenericQuotient InternalCopiedGraph InternalCopiedTuples InternalNoNewSubsets
  InternalRowEnumeration InternalSupportAssertion InternalSupportCondition
  InternalManuscriptAction InternalConstructibleClass

universe u
variable {M : Type u} {E : M → M → Prop}

def TupleMoves (E : M → M → Prop) (g : M → M) (u v : M) : Prop :=
  ∀ i y, Rel E v i y ↔ ∃ x, Rel E u i x ∧ g x = y

variable {hZF : ZFModel E} {hAC : Choice E} {I C F R B L U Y b code : M}
  {π : M ≃ M} {g : M → M}
  (l : Lift hZF hAC I C F π) (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
local notation "T" => ForcingSymmetry.transport (Lift.action l) G
local notation "hT" => Lift.generic l G hG
local notation "J" => ForcingSymmetry.quotientEquiv (Lift.action l) G (GroundPoset.Generic.filter hG)
local notation "iso" => ForcingSymmetry.quotientIso (Lift.action l) G (GroundPoset.Generic.filter hG)
local notation "src" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG
local notation "dst" => InternalSetNameZF.manuscript_zfModel hZF hAC I T hT
local notation "j" => embedding hZF hAC I G hG
local notation "k" => embedding hZF hAC I T hT
local notation "srcE" => relation (atomic hZF hAC I) G (GroundPoset.Generic.filter hG)
local notation "dstE" => relation (atomic hZF hAC I) T (GroundPoset.Generic.filter hT)
local notation "X" => finiteSequences hZF U
local notation "keys" => product hZF I (kappa hZF hAC)

theorem trace_at {z} (tr : Trace srcE (copyFunction hZF hAC I G hG) (j X) (j Y) z)
    {u} (hu : IsFiniteSequence E u U) {v}
    (hv : Rel srcE (tupleCopy hZF hAC I G hG U) (j u) v) :
    E u Y ↔ srcE v z := by
  obtain ⟨⟨_,hV⟩,hI⟩ := copied_image hZF hAC I G hG hu hv
  have ht := tr (j u) ((embedding_member hZF hAC I G hG u X).mpr
    ((mem_finiteSequences hZF U u).mpr hu))
  rw [← embedding_member hZF hAC I G hG u Y,ht]
  constructor
  · rintro ⟨w,hw,⟨_,hW⟩,hi⟩
    exact image_unique src hW hV hi hI ▸ hw
  · exact fun h => ⟨v,h,⟨_,hV⟩,hI⟩

theorem map_copy (m : GraphMotion hZF hAC I C R B g) (hui : Subset E U I)
    {u v} (hu : IsFiniteSequence E u U) (hv : IsFiniteSequence E v U) (hm : TupleMoves E g u v)
    {a d} (ha : Rel srcE (tupleCopy hZF hAC I G hG U) (j u) a)
    (hd : Rel dstE (tupleCopy hZF hAC I T hT U) (k v) d) : J a = d := by
  obtain ⟨⟨_,_,_,ha'⟩,hia⟩ := copied_image hZF hAC I G hG hu ha
  obtain ⟨⟨_,_,_,hd'⟩,hid⟩ := copied_image hZF hAC I T hT hv hd
  apply map_relation_eq iso src dst ha'.1.1 hd'.1.1
  · intro z w hw
    obtain ⟨i,x,hi,hx,rfl,rfl⟩ := (copied_values hZF hAC I G hG hu hia z w).mp hw
    exact (copied_values hZF hAC I T hT hv hid _ _).mpr
      ⟨i,g x,(hm i _).mpr ⟨x,hi,rfl⟩,m.maps x hx,map_old l G hG i,map_vertex l G hG (m.vertices x hx)⟩
  · intro z w hw
    obtain ⟨i,y,hi,_,rfl,rfl⟩ := (copied_values hZF hAC I T hT hv hid z w).mp hw
    obtain ⟨x,hx,rfl⟩ := (hm i y).mp hi
    have hi' := hu
    obtain ⟨_,_,hfn⟩ := hi'
    have hxI := hui x (rel_typed hZF hfn.1.1 hx).2
    exact ⟨j i,vertex hZF hAC I G hG x,
      (copied_values hZF hAC I G hG hu hia _ _).mpr ⟨i,x,hx,hxI,rfl,rfl⟩,
      map_old l G hG i,map_vertex l G hG (m.vertices x hxI)⟩

theorem compare_traces (m : GraphMotion hZF hAC I C R B g) (hB : IsRelation E B I L)
    (hui : Subset E U I) (hb : IsFiniteSequence E b keys) (fix : FixesKeys hZF hAC C b)
    (h : Holds hZF hAC I G hG R B L b code X Y)
    (h' : Holds hZF hAC I T hT R B L b code X Y)
    {u v} (hu : IsFiniteSequence E u U) (hv : IsFiniteSequence E v U) (hm : TupleMoves E g u v) :
    E u Y ↔ E v Y := by
  obtain ⟨s,z,⟨_,hs⟩,hi,he,ht⟩ := h
  obtain ⟨t,w,⟨_,ht'⟩,hi',he',hw⟩ := h'
  obtain ⟨a,ha,_⟩ := exists_unique_copied_tuple hZF hAC I G hG hui hu
  obtain ⟨d,hd,_⟩ := exists_unique_copied_tuple hZF hAC I T hT hui hv
  have ez := map_evaluated l G hG m hB hb fix hs ht' hi hi' he he'
  have ea := map_copy l G hG m hui hu hv hm ha hd
  rw [trace_at G hG ht hu ha,trace_at T hT hw hv hd,← ea,← ez]
  exact (MembershipIso.map_mem iso a z).symm

include l in
theorem invariant [Countable M] (m : GraphMotion hZF hAC I C R B g) (hB : IsRelation E B I L)
    (hui : Subset E U I) (hb : IsFiniteSequence E b keys) (fix : FixesKeys hZF hAC C b)
    {p : Condition hZF hAC I}
    (disp : ∀ x y e d, Rel E C x y → Rel E p.val x e → Rel E p.val y d → x = y)
    (forced : ForcingSemantics.Forces (atomic hZF hAC I) p assertionFormula
      (names hZF hAC I R B L b code X Y))
    {u v} (hu : IsFiniteSequence E u U) (hv : IsFiniteSequence E v U) (hm : TupleMoves E g u v) :
    E u Y ↔ E v Y := by
  obtain ⟨q,_,hq,hq'⟩ := l.common p disp
  have hd := InternalNameAssignments.definable (InternalManuscriptDecisions.forcing hZF hAC I)
    (order_representation hZF hAC I) l.sym
  obtain ⟨H,G',_,hG',rfl,hp,hp'⟩ := GroundGenericTransport.exists_comparison_generics
    hZF l.action.condition hd p ⟨q,hq,hq'⟩
  have hpt : p ∈ ForcingSymmetry.transport l.action
      (l.action.condition.symm '' H) :=
    ⟨l.action.condition.symm p,⟨p,hp,rfl⟩,l.action.condition.apply_symm_apply p⟩
  exact compare_traces l _ hG' m hB hui hb fix
    ((InternalSupportCondition.truth hZF hAC I _ hG' hB R b code X Y).mpr ⟨p,hp',forced⟩)
    ((InternalSupportCondition.truth hZF hAC I _ (l.generic _ hG') hB R b code X Y).mpr
      ⟨p,hpt,forced⟩) hu hv hm

end Boffa.InternalSupportComparison
