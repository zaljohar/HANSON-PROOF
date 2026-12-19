import Boffa.InternalTreeBranch

namespace Boffa.InternalTreeBranch

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalFiniteSequences InternalFreeUltrafilter InternalUltrafilterTrees InternalTreeNameForcing
  InternalSetNames InternalCheckNames InternalCheckTransport InternalNameInterpretation
  GroundPoset GenericQuotient ForcingSemantics SequenceCompactness InitialEmbedding
  InternalFunctionUpdates InternalStageMatching

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hz : ZFModel E) {U : M} (hU : Free E (omega hz) U)

local notation "w" => omega hz
local notation "P" => InternalTreeNameForcing.forcing hz U
local notation "topP" => InternalTreeNameForcing.top hz U hU
local notation "ord" => orderGraph hz U
local notation "hord" => order_spec hz U
local notation "F" => InternalTreeNameForcing.atomic hz U

variable (G : Set (Condition (InternalTreeNameForcing.forcing hz U)))
  (hG : Generic (InternalTreeNameForcing.forcing hz U) G)
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "hQ" => InternalSetNameZF.zfModel hz P ord hord topP (le_top hz U hU) G hG
local notation "j" => checkEmbedding hz P ord hord topP (le_top hz U hU) G hG
local notation "cl" => nameClass F G hG.filter

include G hG in
theorem branch_member {b : Name E (P).carrier}
    (hb : ∀ a p, Rel E b.val a p ↔ E p (P).carrier ∧
      ∃ x, E x (product hz w w) ∧ a = check hz (topP).val x ∧ StemPair E p x)
    (z : Q) :
    EQ z (cl b) ↔ ∃ p : Condition P, p ∈ G ∧ ∃ x,
      E x (product hz w w) ∧ StemPair E p.val x ∧ z = j x := by
  obtain ⟨a,rfl⟩ := nameClass_surjective F G hG.filter z
  refine (generic_occurrence hz P ord hord G hG a b).trans ?_
  constructor
  · rintro ⟨c,p,hcp,hp,he⟩
    obtain ⟨_,x,hx,hcx,hs⟩ := (hb c.val p.val).mp hcp
    have ec : c = InternalCheckNames.name hz (topP).property x := Subtype.ext hcx
    exact ⟨p,hp,x,hx,hs,he.trans (congrArg (nameClass F G hG.filter) ec)⟩
  · rintro ⟨p,hp,x,hx,hs,he⟩
    let c := InternalCheckNames.name hz (topP).property x
    exact ⟨c,p,(hb c.val p.val).mpr ⟨p.property,x,hx,rfl,hs⟩,hp,he⟩

include G hG in
theorem branch_rel {b : Name E (P).carrier}
    (hb : ∀ a p, Rel E b.val a p ↔ E p (P).carrier ∧
      ∃ x, E x (product hz w w) ∧ a = check hz (topP).val x ∧ StemPair E p x)
    (i y : Q) :
    Rel EQ (cl b) i y ↔ ∃ (p : Condition P) (k x s T : M),
      p ∈ G ∧ E k w ∧ E x w ∧ i = j k ∧ y = j x ∧
      IsOrderedPair E p.val s T ∧ Rel E s k x := by
  refine ((rel_iff_mem_orderedPair hQ (cl b) i y).trans (branch_member hz hU G hG hb _)).trans ?_
  constructor
  · rintro ⟨p,hp,z,hz',⟨s,T,hp',hs⟩,he⟩
    obtain ⟨k,hk,x,hx,rfl⟩ := (mem_product hz z w w).mp hz'
    rw [(j).map_orderedPair hz hQ] at he
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hQ _ _ _ _).mp he
    exact ⟨p,k,x,s,T,hp,hk,hx,rfl,rfl,hp',(rel_iff_mem_orderedPair hz s k x).mpr hs⟩
  · rintro ⟨p,k,x,s,T,hp,hk,hx,rfl,rfl,hp',hs⟩
    exact ⟨p,hp,orderedPair hz k x,InternalOmegaSquared.pair_mem_product hz hk hx,
      ⟨s,T,hp',(rel_iff_mem_orderedPair hz s k x).mp hs⟩,((j).map_orderedPair hz hQ k x).symm⟩

include G hG in
theorem generic_branch_increasing {b : Name E (P).carrier}
    (hb : ∀ a p, Rel E b.val a p ↔ E p (P).carrier ∧
      ∃ x, E x (product hz w w) ∧ a = check hz (topP).val x ∧ StemPair E p x) :
    IsFunction (M := Q) EQ (cl b) (omega hQ) (omega hQ) ∧ Increasing (M := Q) EQ (cl b) := by
  rw (transparency := .default) [← (j).map_omega hz hQ]
  have read (p : Condition P) {s T : M} (h : IsOrderedPair E p.val s T) : IsTree E w U (nodes hz w) s T := by
    obtain ⟨s',T',hp,ht⟩ := (condition_spec hz U p.val).mp p.property
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz s T s' T').mp
      (((isOrderedPair_iff hz _ _ _).mp h).symm.trans ((isOrderedPair_iff hz _ _ _).mp hp))
    exact ht
  have combine {i k x y s T t S : M} {p q : Condition P}
      (hp : p ∈ G) (hq : q ∈ G) (hs : IsOrderedPair E p.val s T) (ht : IsOrderedPair E q.val t S)
      (hix : Rel E s i x) (hky : Rel E t k y) :
      ∃ z, IsNode E w z ∧ Rel E z i x ∧ Rel E z k y := by
    obtain ⟨r,hr,hrp,hrq⟩ := hG.filter.directed p hp q hq
    obtain ⟨v,V,hV,rfl⟩ := read_condition hz U r
    have ep : p = ofTree hz U (read p hs) := Subtype.ext ((isOrderedPair_iff hz _ _ _).mp hs)
    have eq : q = ofTree hz U (read q ht) := Subtype.ext ((isOrderedPair_iff hz _ _ _).mp ht)
    rw [ep] at hrp
    rw [eq] at hrq
    exact ⟨v,(mem_nodes hz _ _).mp (hV.typed v hV.stem),
      rel_mono ((le_ofTree hz U (read p hs) hV).mp hrp).1 hix,
      rel_mono ((le_ofTree hz U (read q ht) hV).mp hrq).1 hky⟩
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro z hz'
    obtain ⟨_,_,a,ha,_,rfl⟩ := (branch_member hz hU G hG hb z).mp hz'
    obtain ⟨i,hi,x,hx,rfl⟩ := (mem_product hz a w w).mp ha
    exact ⟨j i,((j).mem_iff i w).mpr hi,j x,((j).mem_iff x w).mpr hx,
      ((j).orderedPair_iff hz hQ _ _ _).mpr ((isOrderedPair_iff hz _ _ _).mpr rfl)⟩
  · intro i x y hx hy
    obtain ⟨p,k,a,s,T,hp,_,_,rfl,rfl,hs,ha⟩ := (branch_rel hz hU G hG hb i x).mp hx
    obtain ⟨q,l,b,t,S,hq,_,_,e,rfl,ht,hb⟩ := (branch_rel hz hU G hG hb (j k) y).mp hy
    obtain ⟨z,hz',ha,hb⟩ := combine hp hq hs ht ha ((j).injective e ▸ hb)
    obtain ⟨_,_,hf⟩ := hz'.1
    exact congrArg j (hf.1.2 k a b ha hb)
  · intro i hi
    obtain ⟨k,hk,rfl⟩ := (j).members w i hi
    obtain ⟨p,hp,s,T,x,hp',hs⟩ := hG.meets_definable hz (hasValueAt 1 0) (extend k Fin.elim0)
      (fun p => HasValue E k p.val) (fun p => (realize_hasValueAt (E := E) 1 0 (extend p.val (extend k Fin.elim0))).symm) (branch_value_dense hz hU k hk)
    obtain ⟨n,_,hf⟩ := ((mem_nodes hz _ _).mp ((read p hp').typed _ (read p hp').stem)).1
    exact ⟨j x,(branch_rel hz hU G hG hb _ _).mpr
      ⟨p,k,x,s,T,hp,hk,(rel_typed hz hf.1.1 hs).2,rfl,rfl,hp',hs⟩⟩
  · intro i k x y hix hky hik
    obtain ⟨p,i',x',s,T,hp,_,_,rfl,rfl,hs,ha⟩ := (branch_rel hz hU G hG hb i x).mp hix
    obtain ⟨q,k',y',t,S,hq,_,_,rfl,rfl,ht,hb⟩ := (branch_rel hz hU G hG hb k y).mp hky
    obtain ⟨z,hz',ha,hb⟩ := combine hp hq hs ht ha hb
    exact ((j).mem_iff x' y').mpr (hz'.2 i' k' x' y' ha hb (((j).mem_iff i' k').mp hik))

end Boffa.InternalTreeBranch
