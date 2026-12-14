import Boffa.InternalSupportAssertion

namespace Boffa.InternalSupportCondition
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFiniteSequences InternalGraphCopy InternalTupleTransport InternalPackedTermEvaluation
  InternalChoice InternalRankReservoir InternalFullNameDecisions InternalGenericVertices
  GenericQuotient InternalCopiedGraph InternalCopiedTuples InternalNoNewSubsets
  InternalRowEnumeration InternalSupportAssertion InternalConstructibleClass InternalGroundFiniteEvaluation

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
local notation "F" => atomic hZF hAC I

noncomputable def names (R B L b code X Y : M) : Fin 10 → Name hZF hAC I :=
  let c := checkName hZF hAC I
  extend (vertexSetName hZF hAC I) (extend (copyName hZF hAC I)
    (extend (c R) (extend (c B) (extend (c L) (extend (rowFunctionName hZF hAC I)
    (extend (c b) (extend (c code) (extend (c X) (extend (c Y) Fin.elim0)))))))))

variable (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "j" => embedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG
local notation "J" => initialEmbedding hZF hAC I G hG
local notation "f" => copyFunction hZF hAC I G hG
local notation "rows" => rowFunction hZF hAC I G hG

theorem copied_values {u : M} {U : M} (hu : IsFiniteSequence E u U)
    {v : Q} (hv : TupleImage EQ f (j u) v) (a d : Q) :
    Rel EQ v a d ↔ ∃ i x, Rel E u i x ∧ E x I ∧ a = j i ∧ d = vertex hZF hAC I G hG x := by
  rw [hv]
  constructor
  · rintro ⟨w,hw,hd⟩
    obtain ⟨x,hx,rfl,rfl⟩ := (rel_copyFunction hZF hAC I G hG w d).mp hd
    obtain ⟨n,_,hn⟩ := hu
    obtain ⟨i,_,rfl⟩ := (J).members n a
      (rel_typed hQ ((J).map_function hZF hQ hn).1.1 hw).1
    exact ⟨i,x,((J).rel_iff hZF hQ u i x).mp hw,hx,rfl,rfl⟩
  · rintro ⟨i,x,hi,hx,rfl,rfl⟩
    exact ⟨j x,((J).rel_iff hZF hQ u i x).mpr hi,copy_rel hZF hAC I G hG hx⟩

theorem copied_image {U u : M} (hu : IsFiniteSequence E u U) {v : Q}
    (ht : Rel EQ (tupleCopy hZF hAC I G hG U) (j u) v) :
    Sequence EQ v ∧ TupleImage EQ f (j u) v := by
  obtain ⟨_,hv,him⟩ := (rel_tupleCopy hZF hAC I G hG U _ _).mp ht
  obtain ⟨n,_,hn⟩ := hu
  refine ⟨⟨_,hv⟩,?_⟩
  intro a d
  rw [him]
  apply exists_congr
  intro w
  apply and_congr_right
  intro hw
  rw [subcopyFunction,InternalFunctionRestrictions.rel_restrict]
  exact and_iff_left (rel_typed hQ ((J).map_function hZF hQ hn).1.1 hw).2

theorem trace_of_pullback {U Y : M} (hui : Subset E U I) (Z : Q)
    (pull : ∀ u, IsFiniteSequence E u U → ∀ v,
      Rel EQ (tupleCopy hZF hAC I G hG U) (j u) v → (E u Y ↔ EQ v Z)) :
    Trace EQ f (j (finiteSequences hZF U)) (j Y) Z := by
  intro a ha
  obtain ⟨u,hu,rfl⟩ := (member_embedding hZF hAC I G hG a _).mp ha
  have hs := (mem_finiteSequences hZF U u).mp hu
  obtain ⟨v,hv,_⟩ := exists_unique_copied_tuple hZF hAC I G hG hui hs
  obtain ⟨⟨X,hX⟩,him⟩ := copied_image hZF hAC I G hG hs hv
  rw [embedding_member,pull u hs v hv]
  constructor
  · exact fun h => ⟨v,h,⟨X,hX⟩,him⟩
  · rintro ⟨w,hw,⟨_,hW⟩,hi⟩
    exact image_unique hQ hW hX hi him ▸ hw

def Holds (R B L b code X Y : M) : Prop :=
  ∃ s z : Q, Sequence EQ s ∧ TupleImage EQ rows (j b) s ∧
    Eval EQ (copiedGraph hZF hAC I G hG R B L) (j code) s z ∧ Trace EQ f (j X) (j Y) z

theorem truth {B L : M} (hB : IsRelation E B I L) (R b code X Y : M) :
    Holds hZF hAC I G hG R B L b code X Y ↔
      ∃ p ∈ G, ForcingSemantics.Forces F p assertionFormula (names hZF hAC I R B L b code X Y) := by
  rw [← InternalFullNameDecisions.truth hZF hAC I G hG,assertion_spec]
  change _ ↔ Assertion EQ (vertexSet hZF hAC I G hG) f (j R) (j B) (j L) rows
    (j b) (j code) (j X) (j Y)
  have eq : ∀ A, Graph EQ (vertexSet hZF hAC I G hG) f (j R) (j B) (j L) A ↔
      A = copiedGraph hZF hAC I G hG R B L :=
    fun _ => graph_eq hQ (copy_function hZF hAC I G hG).1.1 ((J).map_relation hZF hQ hB)
  constructor
  · rintro ⟨s,z,hs,hi,he,ht⟩
    exact ⟨_,s,z,(eq _).mpr rfl,hs,hi,he,ht⟩
  · rintro ⟨A,s,z,ha,hs,hi,he,ht⟩
    rw [(eq A).mp ha] at he
    exact ⟨s,z,hs,hi,he,ht⟩

theorem one_condition {R B L U : M} (hB : IsRelation E B I L)
    (hui : Subset E U I) (hud : Subset E U (reservoir hZF)) {Z : Q}
    (hz : InHierarchy EQ (copiedGraph hZF hAC I G hG R B L) Z) :
    ∃ Y b code, Subset E Y (finiteSequences hZF U) ∧
      (∀ u, IsFiniteSequence E u U → ∀ v,
        Rel EQ (tupleCopy hZF hAC I G hG U) (j u) v → (E u Y ↔ EQ v Z)) ∧
      IsFiniteSequence E b (product hZF I (kappa hZF hAC)) ∧
      ∃ p ∈ G, ForcingSemantics.Forces F p assertionFormula
        (names hZF hAC I R B L b code (finiteSequences hZF U) Y) := by
  obtain ⟨Y,hy,pull⟩ := exists_ground_tuple_pullback hZF hAC I G hG hui hud Z
  obtain ⟨code,b,s,hb,hs,hi,he,_⟩ :=
    exists_unique_ground_finite_evaluation hZF hAC I G hG R B L hz
  exact ⟨Y,b,code,hy,pull,hb,(truth hZF hAC I G hG hB R b code _ Y).mp
    ⟨s,Z,⟨_,hs⟩,hi,he,trace_of_pullback hZF hAC I G hG hui Z pull⟩⟩

end Boffa.InternalSupportCondition
