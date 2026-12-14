import Boffa.InternalGroundCones
import Boffa.InternalGlobalNameAction
import Boffa.InternalCheckEmbedding

/-! Transport of the actual hereditary names between ground cones.
The spreading relation sends an original condition to the images of its
strengthenings in the source cone. Equality is compared by definable
internal induction on child names, using its proved recursive equation. -/
namespace Boffa.InternalConeNameTransport

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalWellOrdering GroundPoset
  InternalSetNames InternalNameAssignments InternalNameInduction
  InternalSetNameForcing InternalSetNameForcingFormulas InternalCheckEmbedding
  InternalGroundCones

universe u
variable {M : Type u} {E : M → M → Prop}

structure OrderLaws (E : M → M → Prop) (P r : M) : Prop where
  refl : ∀ {p}, E p P → Rel E r p p
  trans : ∀ {p q s}, E p P → E q P → E s P → Rel E r p q → Rel E r q s → Rel E r p s

theorem OrderLaws.of_poset {P : Poset E} {r : M}
    (hr : ∀ p q : Condition P, Rel E r p.val q.val ↔ p ≤ q) : OrderLaws E P.carrier r := by
  refine ⟨fun hp => (hr ⟨_,hp⟩ ⟨_,hp⟩).mpr le_rfl,?_⟩
  intro p q s hp hq hs hpq hqs
  exact (hr ⟨p,hp⟩ ⟨s,hs⟩).mpr
    (((hr ⟨p,hp⟩ ⟨q,hq⟩).mp hpq).trans ((hr ⟨q,hq⟩ ⟨s,hs⟩).mp hqs))

structure DownClosed (E : M → M → Prop) (P r C : M) : Prop where
  sub : Subset E C P
  close : ∀ {p q}, E p C → E q P → Rel E r q p → E q C

theorem DownClosed.of_cone {P r b C : M} (laws : OrderLaws E P r)
    (hb : E b P) (hC : IsCone E P r b C) : DownClosed E P r C := by
  refine ⟨fun q hq => ((hC q).mp hq).1,?_⟩
  intro p q hp hq hqp
  obtain ⟨hpP,hpb⟩ := (hC p).mp hp
  exact (hC q).mpr ⟨hq,laws.trans hq hpP hb hqp hpb⟩

def Spreads (E : M → M → Prop) (P r f F : M) : Prop :=
  ∀ q p', Rel E F q p' ↔ E q P ∧ E p' P ∧
    ∃ p, Rel E r p q ∧ Rel E f p p'

theorem exists_spread (hz : ZFModel E) (P r f : M) : ∃ F, Spreads E P r f F := by
  let φ : Formula 4 := ((relAt 3 0 1).and (relAt 4 0 2)).exists_
  refine ⟨graph hz φ (extend r (extend f Fin.elim0)) P P,?_⟩
  intro q p'
  rw [rel_graph hz]
  simp only [φ,realize_exists,realize_and,realize_relAt]
  rfl

theorem act_isName (hz : ZFModel E) {P a : M} (F : M) (ha : IsName E P a) :
    IsName E P (act hz P F a) := by
  obtain ⟨D,H,h,hr⟩ := value_act hz F ha
  exact (h.2.2 _ _ hr).1

theorem value_source (hz : ZFModel E) {P F a b : M} (h : Value E P F a b) : IsName E P a := by
  obtain ⟨D,H,h,hr⟩ := h
  exact ⟨D,InternalUnboundedFunctions.functionOn_typed hz h.2.1 hr,h.1⟩

theorem act_rel (hz : ZFModel E) {P a : M} (F : M) (ha : IsName E P a) (b p : M) :
    Rel E (act hz P F a) b p ↔ E p P ∧
      ∃ c q, Rel E a c q ∧ b = act hz P F c ∧ Rel E F q p := by
  obtain ⟨D,H,h,hh⟩ := value_act hz F ha
  rw [(h.2.2 _ _ hh).2]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨c,q,hcq,hcb,hqp⟩
    exact ⟨c,q,hcq,unique hz ⟨D,H,h,hcb⟩ (value_act hz F (name_child hz ha hcq).1),hqp⟩
  · rintro ⟨c,q,hcq,rfl,hqp⟩
    have hc := (child_mem_closed hz h.1 (InternalUnboundedFunctions.functionOn_typed hz h.2.1 hh) hcq).1
    obtain ⟨d,hcd⟩ := h.2.1.2.2 c hc
    have e := unique hz (show Value E P F c d from ⟨D,H,h,hcd⟩)
      (value_act hz F (name_child hz ha hcq).1)
    exact ⟨c,q,hcq,e ▸ hcd,hqp⟩

/-- The pairs in a name whose conditions are already activated at p. -/
def Active (E : M → M → Prop) (P r p a c : M) : Prop :=
  ∃ q, E q P ∧ Rel E a c q ∧ Rel E r p q

theorem active_child {P r p a c : M} (h : Active E P r p a c) : ∃ q, Rel E a c q :=
  ⟨h.choose,h.choose_spec.2.1⟩

theorem member_active {P r p a b : M} :
    Member E P r p a b ↔ ∀ q, E q P → Rel E r q p → ∃ t, E t P ∧ Rel E r t q ∧
      ∃ c, Active E P r t b c ∧ Eqv E P r t a c := by
  constructor
  · intro h q hq hqp
    obtain ⟨t,ht,htq,c,s,hs,hcs,hts,hac⟩ := h q hq hqp
    exact ⟨t,ht,htq,c,⟨s,hs,hcs,hts⟩,hac⟩
  · intro h q hq hqp
    obtain ⟨t,ht,htq,c,⟨s,hs,hcs,hts⟩,hac⟩ := h q hq hqp
    exact ⟨t,ht,htq,c,s,hs,hcs,hts,hac⟩

theorem subset_active {P r p a b : M} :
    RawSubsetOf E P r (Eqv E P r) p a b ↔
      ∀ q c, E q P → Rel E r q p → Active E P r q a c → Member E P r q c b := by
  constructor
  · rintro h q c hq hqp ⟨s,hs,hcs,hqs⟩
    exact h c s hs hcs q hq hqp hqs
  · intro h c s hs hcs q hq hqp hqs
    exact h q c hq hqp ⟨s,hs,hcs,hqs⟩

variable (hz : ZFModel E) {P r C D f F : M}

theorem mapped_active (laws : OrderLaws E P r) (hC : DownClosed E P r C)
    (hD : DownClosed E P r D) (iso : IsConeIso E r C D f) (hs : Spreads E P r f F)
    {p p' a : M} (hp : Rel E f p p') (ha : IsName E P a) (d : M) :
    Active E P r p' (act hz P F a) d ↔
      ∃ c, Active E P r p a c ∧ d = act hz P F c := by
  obtain ⟨hpC,hpD⟩ := rel_typed hz iso.bijective.1.1.1.1 hp
  constructor
  · rintro ⟨q',hq',hd,hpq⟩
    obtain ⟨_,c,q,hcq,rfl,hfq⟩ := (act_rel hz F ha d q').mp hd
    obtain ⟨hq,_,s,hsq,hsf⟩ := (hs q q').mp hfq
    have hsC := (rel_typed hz iso.bijective.1.1.1.1 hsf).1
    exact ⟨c,⟨q,hq,hcq,laws.trans (hC.sub _ hpC) (hC.sub _ hsC) hq
      ((iso.order p s p' q' hp hsf).mpr hpq) hsq⟩,rfl⟩
  · rintro ⟨c,⟨q,hq,hcq,hpq⟩,rfl⟩
    have hpP := hD.sub p' hpD
    exact ⟨p',hpP,(act_rel hz F ha _ _).mpr ⟨hpP,c,q,hcq,rfl,
      (hs q p').mpr ⟨hq,hpP,p,hpq,hp⟩⟩,laws.refl hpP⟩

theorem lower_backward (hz : ZFModel E) (hD : DownClosed E P r D)
    (iso : IsConeIso E r C D f) {p p' q' : M} (hp : Rel E f p p')
    (hq : E q' P) (hle : Rel E r q' p') :
    ∃ q, E q C ∧ Rel E f q q' ∧ Rel E r q p := by
  have hpD := (rel_typed hz iso.bijective.1.1.1.1 hp).2
  obtain ⟨q,hfq⟩ := iso.bijective.2 q' (hD.close hpD hq hle)
  exact ⟨q,(rel_typed hz iso.bijective.1.1.1.1 hfq).1,hfq,(iso.order q p q' p' hfq hp).mpr hle⟩

theorem lower_forward (hz : ZFModel E) (hC : DownClosed E P r C)
    (iso : IsConeIso E r C D f) {p p' q : M} (hp : Rel E f p p')
    (hq : E q P) (hle : Rel E r q p) :
    ∃ q', E q' D ∧ Rel E f q q' ∧ Rel E r q' p' := by
  have hpC := (rel_typed hz iso.bijective.1.1.1.1 hp).1
  obtain ⟨q',hfq⟩ := iso.bijective.1.1.2 q (hC.close hpC hq hle)
  exact ⟨q',(rel_typed hz iso.bijective.1.1.1.1 hfq).2,hfq,(iso.order q p q' p' hfq hp).mp hle⟩

theorem compare_member (laws : OrderLaws E P r) (hC : DownClosed E P r C)
    (hD : DownClosed E P r D) (iso : IsConeIso E r C D f) (hs : Spreads E P r f F)
    {p p' a b : M} (hp : Rel E f p p') (hb : IsName E P b)
    (compare : ∀ t t' c, Rel E f t t' → Active E P r t b c →
      (Eqv E P r t a c ↔ Eqv E P r t' (act hz P F a) (act hz P F c))) :
    Member E P r p a b ↔ Member E P r p' (act hz P F a) (act hz P F b) := by
  rw [member_active,member_active]
  constructor
  · intro h q' hq' hqp'
    obtain ⟨q,hq,hf,hqp⟩ := lower_backward hz hD iso hp hq' hqp'
    obtain ⟨t,ht,htq,c,hc,hac⟩ := h q (hC.sub _ hq) hqp
    obtain ⟨t',ht',hft,htq'⟩ := lower_forward hz hC iso hf ht htq
    exact ⟨t',hD.sub _ ht',htq',act hz P F c,
      (mapped_active hz laws hC hD iso hs hft hb _).mpr ⟨c,hc,rfl⟩,(compare t t' c hft hc).mp hac⟩
  · intro h q hq hqp
    obtain ⟨q',hq',hf,hqp'⟩ := lower_forward hz hC iso hp hq hqp
    obtain ⟨t',ht',htq',d,hd,had⟩ := h q' (hD.sub _ hq') hqp'
    obtain ⟨t,ht,hft,htq⟩ := lower_backward hz hD iso hf ht' htq'
    obtain ⟨c,hc,rfl⟩ := (mapped_active hz laws hC hD iso hs hft hb d).mp hd
    exact ⟨t,hC.sub _ ht,htq,c,hc,(compare t t' c hft hc).mpr had⟩

theorem compare_subset (laws : OrderLaws E P r) (hC : DownClosed E P r C)
    (hD : DownClosed E P r D) (iso : IsConeIso E r C D f) (hs : Spreads E P r f F)
    {p p' a b : M} (hp : Rel E f p p') (ha : IsName E P a)
    (compare : ∀ q q' c, Rel E f q q' → Active E P r q a c →
      (Member E P r q c b ↔ Member E P r q' (act hz P F c) (act hz P F b))) :
    RawSubsetOf E P r (Eqv E P r) p a b ↔
      RawSubsetOf E P r (Eqv E P r) p' (act hz P F a) (act hz P F b) := by
  rw [subset_active,subset_active]
  constructor
  · intro h q' d hq' hqp' hd
    obtain ⟨q,hq,hf,hqp⟩ := lower_backward hz hD iso hp hq' hqp'
    obtain ⟨c,hc,rfl⟩ := (mapped_active hz laws hC hD iso hs hf ha d).mp hd
    exact (compare q q' c hf hc).mp (h q c (hC.sub _ hq) hqp hc)
  · intro h q c hq hqp hc
    obtain ⟨q',hq',hf,hqp'⟩ := lower_forward hz hC iso hp hq hqp
    exact (compare q q' c hf hc).mpr (h q' _ (hD.sub _ hq') hqp'
      ((mapped_active hz laws hC hD iso hs hf ha _).mpr ⟨c,hc,rfl⟩))

/-- Slots `[a,P,r,f,F]` before the five quantifiers. -/
def eqvTransportFormula : Formula 5 :=
  .all (.all (.all (.all (.all
    ((valueAt 5 4 6 9).implies ((valueAt 3 2 6 9).implies
      ((relAt 8 1 0).implies ((eqvAt 1 5 3 6 7).iff (eqvAt 0 4 2 6 7)))))))))

def EqvTransport (E : M → M → Prop) (P r f F a : M) : Prop :=
  ∀ x b y p q, Value E P F a x → Value E P F b y → Rel E f p q →
    (Eqv E P r p a b ↔ Eqv E P r q x y)

theorem eqvTransport_spec (a P r f F : M) :
    Realize E eqvTransportFormula (extend a (extend P (extend r (params2 f F)))) ↔
      EqvTransport E P r f F a := by
  simp only [eqvTransportFormula,EqvTransport,Realize,realize_valueAt,realize_relAt,realize_eqvAt,realize_iff]
  rfl

include hz in
theorem transport_eqv (laws : OrderLaws E P r) (hC : DownClosed E P r C)
    (hD : DownClosed E P r D) (iso : IsConeIso E r C D f) (hs : Spreads E P r f F) (a : M) :
    EqvTransport E P r f F a := by
  apply InternalNameInduction.child_induction hz eqvTransportFormula
    (extend P (extend r (params2 f F))) (EqvTransport E P r f F)
    (fun a => eqvTransport_spec a P r f F) _ a
  intro u ih x v y p q hx hy hp
  have hu := value_source hz hx
  have hv := value_source hz hy
  rw [unique hz hx (value_act hz F hu),unique hz hy (value_act hz F hv)]
  obtain ⟨hpC,hqD⟩ := rel_typed hz iso.bijective.1.1.1.1 hp
  rw [eqv_iff_rawEquality hz (hC.sub _ hpC) hu hv,
    eqv_iff_rawEquality hz (hD.sub _ hqD) (act_isName hz F hu) (act_isName hz F hv)]
  apply and_congr
  · apply compare_subset hz laws hC hD iso hs hp hu
    intro s s' c hfs hc
    obtain ⟨k,hkc⟩ := active_child hc
    have hc' := (name_child hz hu hkc).1
    apply compare_member hz laws hC hD iso hs hfs hv
    intro t t' d hft hd
    obtain ⟨l,hld⟩ := active_child hd
    exact ih c k hkc _ _ _ t t' (value_act hz F hc')
      (value_act hz F (name_child hz hv hld).1) hft
  · apply compare_subset hz laws hC hD iso hs hp hv
    intro s s' c hfs hc
    obtain ⟨k,hkc⟩ := active_child hc
    have hc' := (name_child hz hv hkc).1
    apply compare_member hz laws hC hD iso hs hfs hu
    intro t t' d hft hd
    obtain ⟨l,hld⟩ := active_child hd
    have h := ih d l hld _ _ _ t t' (value_act hz F (name_child hz hu hld).1)
      (value_act hz F hc') hft
    exact ⟨fun he => eqv_symmetry hz (h.mp (eqv_symmetry hz he)),
      fun he => eqv_symmetry hz (h.mpr (eqv_symmetry hz he))⟩

theorem transport_member (laws : OrderLaws E P r) (hC : DownClosed E P r C)
    (hD : DownClosed E P r D) (iso : IsConeIso E r C D f) (hs : Spreads E P r f F)
    {p p' a b : M} (hp : Rel E f p p') (ha : IsName E P a) (hb : IsName E P b) :
    Member E P r p a b ↔ Member E P r p' (act hz P F a) (act hz P F b) := by
  apply compare_member hz laws hC hD iso hs hp hb
  intro t t' c hft hc
  obtain ⟨q,hq⟩ := active_child hc
  exact transport_eqv hz laws hC hD iso hs a _ _ _ t t' (value_act hz F ha)
    (value_act hz F (name_child hz hb hq).1) hft

end Boffa.InternalConeNameTransport
