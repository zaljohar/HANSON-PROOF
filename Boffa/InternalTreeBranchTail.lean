import Boffa.InternalTreeBranchInterpretation
import Boffa.InternalTreeTailCones
import Boffa.InternalConeForcingTransport

/-! In a generic quotient through the prefixed cone, the transported
branch name denotes the tail of the ordinary branch. -/
namespace Boffa.InternalTreeBranch

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalFreeUltrafilter InternalUltrafilterTrees InternalTreeNameForcing
  InternalTreeTailCones InternalTreePureDecision InternalSequenceCons
  InternalSetNames InternalCheckNames InternalCheckTransport InternalNameInterpretation
  InternalSetNameForcing InternalGroundCones InternalConeNameTransport InternalWellOrdering
  InternalNameAssignments InternalFunctionUpdates
  InternalOmegaSquared GroundPoset GenericQuotient ForcingSemantics InitialEmbedding

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hz : ZFModel E) {U : M} (hU : Free E (omega hz) U)

local notation "w" => omega hz
local notation "P" => InternalTreeNameForcing.forcing hz U
local notation "topP" => InternalTreeNameForcing.top hz U hU
local notation "ord" => orderGraph hz U
local notation "hord" => order_spec hz U
local notation "F" => InternalTreeNameForcing.atomic hz U

theorem stem_pair_bounds (p : Condition P) {x : M} (h : StemPair E p.val x) :
    E x (product hz w w) := by
  obtain ⟨s,T,hp,hx⟩ := h
  obtain ⟨s',T',h',ht⟩ := (condition_spec hz U p.val).mp p.property
  obtain ⟨he,htree⟩ := (orderedPair_eq_iff hz s' T' s T).mp
    (((isOrderedPair_iff hz _ _ _).mp h').symm.trans ((isOrderedPair_iff hz _ _ _).mp hp))
  subst s'
  subst T'
  obtain ⟨n,hn,hs⟩ := (InternalFiniteSequences.finiteSequence_iff hz s w).mp ((mem_nodes hz _ _).mp (ht.typed _ ht.stem)).1
  obtain ⟨k,hk,y,hy,he⟩ := hs.1.1 x hx
  exact (mem_product hz x w w).mpr
    ⟨k,omega_transitive hz n hn k hk,y,hy,(isOrderedPair_iff hz _ _ _).mp he⟩

theorem stem_subset_of_le {p q : Condition P} (hpq : p ≤ q) {s t A B : M}
    (hp : IsOrderedPair E p.val s A) (hq : IsOrderedPair E q.val t B) : Subset E t s := by
  obtain ⟨s',A',t',B',hp',hq',hst,hab⟩ := (below_spec hz U p.val q.val).mp hpq
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz s' A' s A).mp
    (((isOrderedPair_iff hz _ _ _).mp hp').symm.trans ((isOrderedPair_iff hz _ _ _).mp hp))
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz t' B' t B).mp
    (((isOrderedPair_iff hz _ _ _).mp hq').symm.trans ((isOrderedPair_iff hz _ _ _).mp hq))
  exact hst

theorem stem_pair_mono {p q : Condition P} (hpq : q ≤ p) {x : M} (hx : StemPair E p.val x) :
    StemPair E q.val x := by
  obtain ⟨t,B,hp,hx⟩ := hx
  obtain ⟨s,A,hq,_⟩ := (condition_spec hz U q.val).mp q.property
  exact ⟨s,A,hq,stem_subset_of_le hz hpq hq hp x hx⟩

variable (G : Set (Condition (InternalTreeNameForcing.forcing hz U)))
  (hG : Generic (InternalTreeNameForcing.forcing hz U) G)

local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "hQ" => InternalSetNameZF.zfModel hz P ord hord topP (le_top hz U hU) G hG
local notation "j" => checkEmbedding hz P ord hord topP (le_top hz U hU) G hG
local notation "cl" => nameClass F G hG.filter

theorem check_image_class {C D f R : M}
    (hC : DownClosed E (P).carrier ord C) (hD : DownClosed E (P).carrier ord D)
    (hiso : IsConeIso E ord C D f) (hR : Spreads E (P).carrier ord f R)
    {p : Condition P} (hp : p ∈ G) (hpD : E p.val D) (a : M) :
    cl (mapName hz R (InternalCheckNames.name hz (topP).property a)) = j a := by
  have h := transport_check hz (OrderLaws.of_poset hord) hC hD hiso hR
    (topP).property (fun q hq => (hord ⟨q,hq⟩ topP).mpr (le_top hz U hU ⟨q,hq⟩)) a
  have hEq := h _ _ p.val (isCheck_check hz (topP).val a)
    (value_act hz R (check_isName hz (topP).property a)) hpD
  apply (nameClass_eq_iff F G hG.filter _ _).mpr
  exact ⟨p,hp,InternalCheckEmbedding.eqv_symmetry hz hEq⟩

theorem mapped_branch_member {C D f R : M} {p₀ : Condition P}
    (hp₀ : p₀ ∈ G) (hDcone : IsCone E (P).carrier ord p₀.val D)
    (hC : DownClosed E (P).carrier ord C) (hiso : IsConeIso E ord C D f)
    (hR : Spreads E (P).carrier ord f R) {b : Name E (P).carrier}
    (hb : ∀ a p, Rel E b.val a p ↔ E p (P).carrier ∧
      ∃ x, E x (product hz w w) ∧ a = check hz (topP).val x ∧ StemPair E p x)
    (z : Q) :
    EQ z (cl (mapName hz R b)) ↔
      ∃ p q : Condition P, q ∈ G ∧ Rel E f p.val q.val ∧
        ∃ x, StemPair E p.val x ∧ z = j x := by
  let laws := OrderLaws.of_poset hord
  have hD := DownClosed.of_cone laws p₀.property hDcone
  obtain ⟨c,rfl⟩ := nameClass_surjective F G hG.filter z
  refine (generic_occurrence hz P ord hord G hG c (mapName hz R b)).trans ⟨?_,?_⟩
  · rintro ⟨d,q,hd,hq,hdc⟩
    obtain ⟨v,hv,hvq,hv₀⟩ := hG.filter.directed q hq p₀ hp₀
    have hvD := (hDcone v.val).mpr ⟨v.property,(hord v p₀).mpr hv₀⟩
    obtain ⟨p,hpv⟩ := hiso.bijective.2 v.val hvD
    let pc : Condition P := ⟨p,hC.sub p (rel_typed hz hiso.bijective.1.1.1.1 hpv).1⟩
    have hac : Active E (P).carrier ord v.val (mapName hz R b).val d.val :=
      ⟨q.val,q.property,hd,(hord v q).mpr hvq⟩
    obtain ⟨e,⟨s,hs,hse,hps⟩,hed⟩ :=
      (mapped_active hz laws hC hD hiso hR hpv b.property d.val).mp hac
    obtain ⟨_,x,_,hex,hxs⟩ := (hb e s).mp hse
    have hx := stem_pair_mono hz ((hord pc ⟨s,hs⟩).mp hps) hxs
    have eq : d = mapName hz R (InternalCheckNames.name hz (topP).property x) :=
      Subtype.ext (hed.trans (congrArg (act hz (P).carrier R) hex))
    exact ⟨pc,v,hv,hpv,x,hx,hdc.trans ((congrArg (nameClass F G hG.filter) eq).trans
      (check_image_class hz hU G hG hC hD hiso hR hv hvD x))⟩
  · rintro ⟨p,q,hq,hpq,x,hx,hcx⟩
    let d := InternalCheckNames.name hz (topP).property x
    have hpb := (hb d.val p.val).mpr ⟨p.property,x,stem_pair_bounds hz p hx,rfl,hx⟩
    have hqD := (rel_typed hz hiso.bijective.1.1.1.1 hpq).2
    have hsp := (hR p.val q.val).mpr ⟨p.property,q.property,p.val,laws.refl p.property,hpq⟩
    exact ⟨mapName hz R d,q,(act_rel hz R b.property _ _).mpr
      ⟨q.property,d.val,p.val,hpb,rfl,hsp⟩,hq,
      hcx.trans (check_image_class hz hU G hG hC hD hiso hR hq hqD x).symm⟩

theorem mapped_branch_rel {C D f R : M} {p₀ : Condition P}
    (hp₀ : p₀ ∈ G) (hDcone : IsCone E (P).carrier ord p₀.val D)
    (hC : DownClosed E (P).carrier ord C) (hiso : IsConeIso E ord C D f)
    (hR : Spreads E (P).carrier ord f R) {b : Name E (P).carrier}
    (hb : ∀ a p, Rel E b.val a p ↔ E p (P).carrier ∧
      ∃ x, E x (product hz w w) ∧ a = check hz (topP).val x ∧ StemPair E p x)
    (i y : Q) :
    Rel EQ (cl (mapName hz R b)) i y ↔
      ∃ (p q : Condition P) (k x s T : M), q ∈ G ∧ Rel E f p.val q.val ∧
        E k w ∧ E x w ∧ i = j k ∧ y = j x ∧
        IsOrderedPair E p.val s T ∧ Rel E s k x := by
  refine ((rel_iff_mem_orderedPair hQ _ i y).trans
    (mapped_branch_member hz hU G hG hp₀ hDcone hC hiso hR hb _)).trans ⟨?_,?_⟩
  · rintro ⟨p,q,hq,hpq,z,hs,e⟩
    obtain ⟨k,hk,x,hx,rfl⟩ := (mem_product hz z w w).mp (stem_pair_bounds hz p hs)
    obtain ⟨s,T,hp,hs⟩ := hs
    rw [(j).map_orderedPair hz hQ] at e
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hQ _ _ _ _).mp e
    exact ⟨p,q,k,x,s,T,hq,hpq,hk,hx,rfl,rfl,hp,(rel_iff_mem_orderedPair hz _ _ _).mpr hs⟩
  · rintro ⟨p,q,k,x,s,T,hq,hpq,_,_,rfl,rfl,hp,hs⟩
    exact ⟨p,q,hq,hpq,orderedPair hz k x,⟨s,T,hp,(rel_iff_mem_orderedPair hz _ _ _).mp hs⟩,
      ((j).map_orderedPair hz hQ k x).symm⟩

theorem mapped_branch_tail {C D f R a : M} {p₀ : Condition P}
    (hp₀ : p₀ ∈ G) (hDcone : IsCone E (P).carrier ord p₀.val D)
    (hC : DownClosed E (P).carrier ord C) (hiso : IsConeIso E ord C D f)
    (hR : Spreads E (P).carrier ord f R)
    (hpair : ∀ p q, Rel E f p q → PairsLifted E (empty hz) a p q)
    {b : Name E (P).carrier}
    (hb : ∀ a p, Rel E b.val a p ↔ E p (P).carrier ∧
      ∃ x, E x (product hz w w) ∧ a = check hz (topP).val x ∧ StemPair E p x) :
    IsFunction EQ (cl (mapName hz R b)) (omega hQ) (omega hQ) ∧
      ∀ i, EQ i (omega hQ) → ∀ y, Rel EQ (cl (mapName hz R b)) i y ↔ Rel EQ (cl b) (succ hQ i) y := by
  have readout := mapped_branch_rel hz hU G hG hp₀ hDcone hC hiso hR hb
  have tail (k : M) (hk : E k w) (y : Q) :
      Rel EQ (cl (mapName hz R b)) (j k) y ↔ Rel EQ (cl b) (j (succ hz k)) y := by
    have hko := natural_isOrdinal hz hk
    constructor
    · intro h
      obtain ⟨p,q,k',x,s,T,hq,hpq,_,hx,e,rfl,hp,hs⟩ := (readout (j k) y).mp h
      have ek := (j).injective e
      subst k'
      obtain ⟨s',T',t,B,hp',hq',hc,hB⟩ := hpair _ _ hpq
      obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz s' T' s T).mp
        (((isOrderedPair_iff hz _ _ _).mp hp').symm.trans ((isOrderedPair_iff hz _ _ _).mp hp))
      exact (branch_rel hz hU G hG hb _ _).mpr
        ⟨q,succ hz k,x,t,B,hq,succ_mem_omega hz hk,hx,rfl,rfl,hq',(rel_cons_succ hz hko hc x).mpr hs⟩
    · intro h
      obtain ⟨q₁,k',x,t₁,B₁,hq₁,_,hx,e,rfl,hpair₁,ht₁⟩ := (branch_rel hz hU G hG hb _ _).mp h
      have ek := (j).injective e
      subst k'
      obtain ⟨q,hq,hqq₁,hq₀⟩ := hG.filter.directed q₁ hq₁ p₀ hp₀
      have hqD := (hDcone q.val).mpr ⟨q.property,(hord q p₀).mpr hq₀⟩
      obtain ⟨p,hpq⟩ := hiso.bijective.2 q.val hqD
      let pc : Condition P := ⟨p,hC.sub p (rel_typed hz hiso.bijective.1.1.1.1 hpq).1⟩
      obtain ⟨s,T,t,B,hp,ht,hc,hB⟩ := hpair p q.val hpq
      have hrel := rel_mono (stem_subset_of_le hz hqq₁ ht hpair₁) ht₁
      exact (readout (j k) _).mpr
        ⟨pc,q,k,x,s,T,hq,hpq,hk,hx,rfl,rfl,hp,(rel_cons_succ hz hko hc x).mp hrel⟩
  have shift (i : Q) (hi : EQ i (omega hQ)) (y : Q) :
      Rel EQ (cl (mapName hz R b)) i y ↔ Rel EQ (cl b) (succ hQ i) y := by
    rw (transparency := .default) [← (j).map_omega hz hQ] at hi
    obtain ⟨k,hk,rfl⟩ := (j).members w i hi
    rw (transparency := .default) [← (j).map_succ hz hQ]
    exact tail k hk y
  have rfunc := (generic_branch_increasing hz hU G hG hb).1
  refine ⟨⟨⟨?_,?_⟩,?_⟩,shift⟩
  · intro z hz'
    obtain ⟨c,rfl⟩ := nameClass_surjective F G hG.filter z
    -- Every member of the transported branch is a checked ordered pair of naturals.
    obtain ⟨p,q,hq,hpq,x,hx,e⟩ := (mapped_branch_member hz hU G hG hp₀ hDcone hC hiso hR hb _).mp hz'
    obtain ⟨k,hk,y,hy,rfl⟩ := (mem_product hz x w w).mp (stem_pair_bounds hz p hx)
    rw (transparency := .default) [← (j).map_omega hz hQ]
    exact ⟨j k,((j).mem_iff k w).mpr hk,j y,((j).mem_iff y w).mpr hy,
      (isOrderedPair_iff hQ _ _ _).mpr (e.trans ((j).map_orderedPair hz hQ k y))⟩
  · intro i y z hy hz'
    have hi : EQ i (omega hQ) := by
      obtain ⟨p,q,k,x,s,T,hq,hpq,hk,hx,rfl,_,hp,hs⟩ := (readout i y).mp hy
      rw (transparency := .default) [← (j).map_omega hz hQ]
      exact ((j).mem_iff k w).mpr hk
    exact rfunc.1.2 _ _ _ ((shift i hi y).mp hy) ((shift i hi z).mp hz')
  · intro i hi
    obtain ⟨y,hy⟩ := rfunc.2 (succ hQ i) (succ_mem_omega hQ hi)
    exact ⟨y,(shift i hi y).mpr hy⟩

end Boffa.InternalTreeBranch
