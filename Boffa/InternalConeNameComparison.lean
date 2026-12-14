import Boffa.InternalConeNameTransport
import Boffa.InternalCheckNames

/-! Composing the two name transports gives an equal name below the
source cone. Checked ground parameters also agree after transport. -/
namespace Boffa.InternalConeNameTransport

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalWellOrdering InternalSetNames InternalNameAssignments
  InternalSetNameForcing InternalSetNameForcingFormulas InternalCheckEmbedding
  InternalCheckNames InternalGroundCones InternalInduction InternalTransitiveClosure

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hz : ZFModel E) {P r C D f g F H : M}

theorem active_mono (laws : OrderLaws E P r) {p q a c : M}
    (hp : E p P) (hq : E q P) (hpq : Rel E r q p) (h : Active E P r p a c) :
    Active E P r q a c := by
  obtain ⟨s,hs,hcs,hps⟩ := h
  exact ⟨s,hs,hcs,laws.trans hq hp hs hpq hps⟩

include hz in
theorem eqv_of_active_comparison (laws : OrderLaws E P r) {p a b : M}
    (hp : E p P) (ha : IsName E P a) (hb : IsName E P b)
    (forth : ∀ q c, E q P → Rel E r q p → Active E P r q a c →
      ∃ d, Active E P r q b d ∧ Eqv E P r q c d)
    (back : ∀ q d, E q P → Rel E r q p → Active E P r q b d →
      ∃ c, Active E P r q a c ∧ Eqv E P r q d c) : Eqv E P r p a b := by
  apply (eqv_iff_rawEquality hz hp ha hb).mpr
  constructor
  · apply subset_active.mpr
    intro q c hq hqp hc
    apply member_active.mpr
    intro v hv hvq
    obtain ⟨d,hd,heq⟩ := forth v c hv (laws.trans hv hq hp hvq hqp)
      (active_mono laws hq hv hvq hc)
    exact ⟨v,hv,laws.refl hv,d,hd,heq⟩
  · apply subset_active.mpr
    intro q d hq hqp hd
    apply member_active.mpr
    intro v hv hvq
    obtain ⟨c,hc,heq⟩ := back v d hv (laws.trans hv hq hp hvq hqp)
      (active_mono laws hq hv hvq hd)
    exact ⟨v,hv,laws.refl hv,c,hc,heq⟩

theorem roundTrip_active (laws : OrderLaws E P r) (hC : DownClosed E P r C)
    (hD : DownClosed E P r D) (iso : IsConeIso E r C D f) (back : IsConeIso E r D C g)
    (inv : ∀ p q, Rel E g q p ↔ Rel E f p q)
    (hs : Spreads E P r f F) (hr : Spreads E P r g H)
    {p a : M} (hp : E p C) (ha : IsName E P a) (d : M) :
    Active E P r p (act hz P H (act hz P F a)) d ↔
      ∃ c, Active E P r p a c ∧ d = act hz P H (act hz P F c) := by
  obtain ⟨q,hq⟩ := iso.bijective.1.1.2 p hp
  have hg := (inv p q).mpr hq
  have memberBack := mapped_active hz laws hD hC back hr hg (act_isName hz F ha) d
  have memberForth := mapped_active hz laws hC hD iso hs hq ha
  refine memberBack.trans ⟨?_,?_⟩
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (memberForth c).mp hc
    exact ⟨x,hx,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨act hz P F c,(memberForth _).mpr ⟨c,hc,rfl⟩,rfl⟩

/-- Slots [a,P,r,C,F,H], then [p,z,y,a,P,r,C,F,H]. -/
def roundTripFormula : Formula 6 :=
  .all (.all (.all ((valueAt 3 2 4 7).implies ((valueAt 2 1 4 8).implies
    ((Formula.member 0 6).implies (eqvAt 0 3 1 4 5))))))

def RoundTrip (E : M → M → Prop) (P r C F H a : M) : Prop :=
  ∀ y z p, Value E P F a y → Value E P H y z → E p C → Eqv E P r p a z

theorem roundTrip_spec (a P r C F H : M) :
    Realize E roundTripFormula (extend a (extend P (extend r (extend C (params2 F H))))) ↔
      RoundTrip E P r C F H a := by
  simp only [roundTripFormula,RoundTrip,Realize,realize_valueAt,realize_eqvAt]
  rfl

include hz in
theorem roundTrip (laws : OrderLaws E P r) (hC : DownClosed E P r C)
    (hD : DownClosed E P r D) (iso : IsConeIso E r C D f) (back : IsConeIso E r D C g)
    (inv : ∀ p q, Rel E g q p ↔ Rel E f p q)
    (hs : Spreads E P r f F) (hr : Spreads E P r g H) (a : M) :
    RoundTrip E P r C F H a := by
  apply InternalNameInduction.child_induction hz roundTripFormula
    (extend P (extend r (extend C (params2 F H)))) (RoundTrip E P r C F H)
    (fun a => roundTrip_spec a P r C F H) _ a
  intro u ih y z p hy hzy hp
  have hu := value_source hz hy
  rw [unique hz hy (value_act hz F hu)] at hzy
  rw [unique hz hzy (value_act hz H (act_isName hz F hu))]
  have pairEq {q c : M} (hq : E q C) (hc : Active E P r q u c) :
      Eqv E P r q c (act hz P H (act hz P F c)) := by
    obtain ⟨v,hv⟩ := active_child hc
    have hn := (name_child hz hu hv).1
    exact ih c v hv _ _ q (value_act hz F hn) (value_act hz H (act_isName hz F hn)) hq
  apply eqv_of_active_comparison hz laws (hC.sub p hp) hu (act_isName hz H (act_isName hz F hu))
  · intro q c hq hqp hc
    have hq' := hC.close hp hq hqp
    exact ⟨act hz P H (act hz P F c),
      (roundTrip_active hz laws hC hD iso back inv hs hr hq' hu _).mpr ⟨c,hc,rfl⟩,pairEq hq' hc⟩
  · intro q d hq hqp hd
    have hq' := hC.close hp hq hqp
    obtain ⟨c,hc,rfl⟩ := (roundTrip_active hz laws hC hD iso back inv hs hr hq' hu d).mp hd
    exact ⟨c,hc,eqv_symmetry hz (pairEq hq' hc)⟩

theorem active_check {t p a d : M} (ht : E t P) (hp : Rel E r p t) :
    Active E P r p (check hz t a) d ↔ ∃ c, E c a ∧ d = check hz t c := by
  constructor
  · rintro ⟨q,hq,hd,hpq⟩
    obtain ⟨_,c,hc,he⟩ := (rel_check hz t a d q).mp hd
    exact ⟨c,hc,he.symm⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨t,ht,(rel_check hz t a _ _).mpr ⟨rfl,c,hc,rfl⟩,hp⟩

/-- Slots [a,P,r,t,D,F], then [p,y,x,a,P,r,t,D,F]. -/
def checkTransportFormula : Formula 6 :=
  .all (.all (.all ((checkAt 3 2 6).implies ((valueAt 2 1 4 8).implies
    ((Formula.member 0 7).implies (eqvAt 0 2 1 4 5))))))

def CheckTransport (E : M → M → Prop) (P r t D F a : M) : Prop :=
  ∀ x y p, IsCheck E t a x → Value E P F x y → E p D → Eqv E P r p x y

theorem checkTransport_spec (a P r t D F : M) :
    Realize E checkTransportFormula (extend a (extend P (extend r (extend t (params2 D F))))) ↔
      CheckTransport E P r t D F a := by
  simp only [checkTransportFormula,CheckTransport,Realize,realize_checkAt,realize_valueAt,realize_eqvAt]
  rfl

include hz in
theorem transport_check (laws : OrderLaws E P r) (hC : DownClosed E P r C)
    (hD : DownClosed E P r D) (iso : IsConeIso E r C D f) (hs : Spreads E P r f F)
    {t : M} (ht : E t P) (htop : ∀ p, E p P → Rel E r p t) (a : M) :
    CheckTransport E P r t D F a := by
  let A := transitiveClosure hz (singleton hz a)
  suffices h : ∀ u, E u A → CheckTransport E P r t D F u from
    h a (mem_transitiveClosure_singleton hz a)
  intro u hu
  apply (checkTransport_spec u P r t D F).mp
  refine transitive_bound_induction hz A (fun x y hx hy => transitiveClosure_transitive hz _ x hx y hy) checkTransportFormula
    (extend P (extend r (extend t (params2 D F)))) ?_ u hu
  intro b _ ih
  apply (checkTransport_spec b P r t D F).mpr
  intro x y p hx hy hp
  have ex := (isCheck_iff_eq hz t b x).mp hx
  subst x
  have hn := check_isName hz ht b
  rw [unique hz hy (value_act hz F hn)]
  have pairEq (q c : M) (hq : E q D) (hc : E c b) :
      Eqv E P r q (check hz t c) (act hz P F (check hz t c)) :=
    (checkTransport_spec c P r t D F).mp (ih c hc) _ _ _
      (isCheck_check hz t c) (value_act hz F (check_isName hz ht c)) hq
  have active (q : M) (hq : E q D) (d : M) :
      Active E P r q (act hz P F (check hz t b)) d ↔
        ∃ c, E c b ∧ d = act hz P F (check hz t c) := by
    obtain ⟨s,hs'⟩ := iso.bijective.2 q hq
    have hsp := (rel_typed hz iso.bijective.1.1.1.1 hs').1
    refine (mapped_active hz laws hC hD iso hs hs' hn d).trans ⟨?_,?_⟩
    · rintro ⟨c,hc,rfl⟩
      obtain ⟨c',hc',rfl⟩ := (active_check hz ht (htop s (hC.sub _ hsp))).mp hc
      exact ⟨c',hc',rfl⟩
    · rintro ⟨c,hc,rfl⟩
      exact ⟨check hz t c,(active_check hz ht (htop s (hC.sub _ hsp))).mpr ⟨c,hc,rfl⟩,rfl⟩
  apply eqv_of_active_comparison hz laws (hD.sub p hp) hn (act_isName hz F hn)
  · intro q c hq hqp hc
    have hq' := hD.close hp hq hqp
    obtain ⟨d,hd,rfl⟩ := (active_check hz ht (htop q hq)).mp hc
    exact ⟨act hz P F (check hz t d),(active q hq' _).mpr ⟨d,hd,rfl⟩,pairEq q d hq' hd⟩
  · intro q d hq hqp hd
    have hq' := hD.close hp hq hqp
    obtain ⟨c,hc,rfl⟩ := (active q hq' d).mp hd
    exact ⟨check hz t c,(active_check hz ht (htop q hq)).mpr ⟨c,hc,rfl⟩,
      eqv_symmetry hz (pairEq q c hq' hc)⟩

end Boffa.InternalConeNameTransport
