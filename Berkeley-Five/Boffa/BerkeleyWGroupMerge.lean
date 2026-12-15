import Boffa.BerkeleyWGroup
import Boffa.BerkeleyWMarginalData
import Boffa.InternalWellOrderImage

/-! Amalgamation and restriction of the ordered supports of §6.
The comparison across two supports is made at a common point. When no
point separates them, new points of the second order come first. -/

namespace Berkeley

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalOmega InternalFiniteSets InternalWellOrders InternalOrdinals

universe u
variable {M : Type u} {E : M → M → Prop}

namespace WGroup

def Cross (E : M → M → Prop) (a r b s x y : M) : Prop :=
  ∃ c, E c a ∧ E c b ∧ (x = c ∨ Rel E r x c) ∧ Rel E s c y

def crossAt {n : ℕ} (a r b s x y : Fin n) : Formula n :=
  .exists_ (.and (.member 0 a.succ) (.and (.member 0 b.succ)
    (.and (.or (.equal x.succ 0) (relAt r.succ x.succ 0)) (relAt s.succ 0 y.succ))))

theorem cross_spec {n : ℕ} (a r b s x y : Fin n) (v : Fin n → M) :
    Realize E (crossAt a r b s x y) v ↔ Cross E (v a) (v r) (v b) (v s) (v x) (v y) := by
  simp only [crossAt,realize_exists,realize_and,realize_or,realize_relAt,Realize,Cross]
  rfl

def mergeFormula : Formula 6 :=
  .or (.and (.member 0 2) (.or (.and (.member 1 2) (relAt 3 0 1))
    (.and (.neg (.member 1 2)) (crossAt 2 3 4 5 0 1))))
    (.and (.neg (.member 0 2)) (.or (.and (.member 1 2) (.neg (crossAt 2 3 4 5 1 0)))
      (.and (.neg (.member 1 2)) (relAt 5 0 1))))

theorem merge_spec (a r b s x y : M) :
    Realize E mergeFormula (extend x (extend y (extend a (extend r (params2 b s))))) ↔
      (E x a ∧ ((E y a ∧ Rel E r x y) ∨ (¬E y a ∧ Cross E a r b s x y))) ∨
       (¬E x a ∧ ((E y a ∧ ¬Cross E a r b s y x) ∨ (¬E y a ∧ Rel E s x y))) := by
  simp only [mergeFormula,realize_and,realize_or,realize_neg,realize_relAt,cross_spec,Realize]
  rfl

variable (hz : ZFModel E) {a b r s : M}

include hz in
private theorem minimumPart (X : M) (hr : IsWellOrder E r a) (hne : ∃ i, E i X ∧ E i a) :
    ∃ i, E i X ∧ E i a ∧ ∀ j, E j X → E j a → ¬Rel E r j i := by
  obtain ⟨S,hS⟩ := hz.separation 1 (.member 0 1) (fun _ => a) X
  have hs : ∀ i, E i S ↔ E i X ∧ E i a := hS
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi,hm⟩ := hr.2.2.2 S (fun i hi => ((hs i).mp hi).2) ⟨x,(hs x).mpr hx⟩
  exact ⟨i,((hs i).mp hi).1,((hs i).mp hi).2,fun j hj hja => hm j ((hs j).mpr ⟨hj,hja⟩)⟩

private theorem compare {x y : M} (hr : IsWellOrder E r a) (hx : E x a) (hy : E y a)
    (d : x ≠ y) (h : ¬Rel E r x y) : Rel E r y x :=
  ((hr.2.2.1 x y hx hy).resolve_left h).resolve_left d

theorem merge (hr : IsWellOrder E r a) (hs : IsWellOrder E s b)
    (hag : ∀ i j, E i a → E i b → E j a → E j b → (Rel E r i j ↔ Rel E s i j)) :
    ∃ t, IsRelation E t (binaryUnion hz a b) (binaryUnion hz a b) ∧
      IsWellOrder E t (binaryUnion hz a b) ∧
      (∀ i j, E i a → E j a → (Rel E t i j ↔ Rel E r i j)) ∧
      (∀ i j, E i b → E j b → (Rel E t i j ↔ Rel E s i j)) := by
  classical
  let U := binaryUnion hz a b
  let v := extend a (extend r (params2 b s))
  let t := graph hz mergeFormula v U U
  let C := Cross E a r b s
  have sp (x y) (hx : E x U) (hy : E y U) : Rel E t x y ↔
      (E x a ∧ ((E y a ∧ Rel E r x y) ∨ (¬E y a ∧ C x y))) ∨
       (¬E x a ∧ ((E y a ∧ ¬C y x) ∨ (¬E y a ∧ Rel E s x y))) := by
    rw [rel_graph,merge_spec]
    exact ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩
  have au : Subset E a U := subset_binaryUnion_left hz a b
  have bu : Subset E b U := subset_binaryUnion_right hz a b
  have db (x) (hx : E x U) (nx : ¬E x a) : E x b :=
    ((mem_binaryUnion hz _ _ _).mp hx).resolve_left nx
  have aa (x y) (hx : E x a) (hy : E y a) : Rel E t x y ↔ Rel E r x y := by
    rw [sp _ _ (au _ hx) (au _ hy)]
    simp [hx,hy]
  have ab (x y) (hx : E x a) (hy : E y U) (ny : ¬E y a) : Rel E t x y ↔ C x y := by
    rw [sp _ _ (au _ hx) hy]
    simp [hx,ny]
  have ba (x y) (hx : E x U) (nx : ¬E x a) (hy : E y a) : Rel E t x y ↔ ¬C y x := by
    rw [sp _ _ hx (au _ hy)]
    simp [nx,hy]
  have dd (x y) (hx : E x U) (nx : ¬E x a) (hy : E y U) (ny : ¬E y a) :
      Rel E t x y ↔ Rel E s x y := by
    rw [sp _ _ hx hy]
    simp [nx,ny]
  have cx (x y) (hxa : E x a) (hx : E x b) (hy : E y b) : C x y ↔ Rel E s x y := by
    refine ⟨?_,fun h => ⟨x,hxa,hx,Or.inl rfl,h⟩⟩
    rintro ⟨c,hca,hcb,hxc,hcy⟩
    rcases hxc with rfl|hxc
    · exact hcy
    exact hs.2.1 x c y hx hcb hy ((hag x c hxa hx hca hcb).mp hxc) hcy
  have bb (x y) (hx : E x b) (hy : E y b) : Rel E t x y ↔ Rel E s x y := by
    by_cases hxa : E x a
    · by_cases hya : E y a
      · exact (aa x y hxa hya).trans (hag x y hxa hx hya hy)
      · exact (ab x y hxa (bu _ hy) hya).trans (cx x y hxa hx hy)
    · by_cases hya : E y a
      · rw [ba _ _ (bu _ hx) hxa hya,cx y x hya hy hx]
        exact ⟨compare hs hy hx (fun h => hxa (h ▸ hya)),
          fun h h' => hs.1 _ hx (hs.2.1 _ _ _ hx hy hx h h')⟩
      · exact dd _ _ (bu _ hx) hxa (bu _ hy) hya
  have cl (x y z) (hx : E x a) (hy : E y a) (hxy : Rel E r x y) (hyz : C y z) :
      C x z := by
    obtain ⟨c,hca,hcb,hc,hs'⟩ := hyz
    refine ⟨c,hca,hcb,Or.inr ?_,hs'⟩
    exact hc.elim (fun e => e ▸ hxy) (hr.2.1 x y c hx hy hca hxy)
  have cr (x y z) (hy : E y b) (hz' : E z b) (hxy : C x y) (hyz : Rel E s y z) :
      C x z := by
    obtain ⟨c,hca,hcb,hc,hs'⟩ := hxy
    exact ⟨c,hca,hcb,hc,hs.2.1 c y z hcb hy hz' hs' hyz⟩
  have trans (x y z) (hx : E x U) (hy : E y U) (hz' : E z U) (hxy : Rel E t x y)
      (hyz : Rel E t y z) : Rel E t x z := by
    by_cases xa : E x a <;> by_cases ya : E y a <;> by_cases za : E z a
    · exact (aa _ _ xa za).mpr (hr.2.1 _ _ _ xa ya za ((aa _ _ xa ya).mp hxy)
        ((aa _ _ ya za).mp hyz))
    · exact (ab _ _ xa hz' za).mpr (cl _ _ _ xa ya ((aa _ _ xa ya).mp hxy)
        ((ab _ _ ya hz' za).mp hyz))
    · have c := (ab _ _ xa hy ya).mp hxy
      have n := (ba _ _ hy ya za).mp hyz
      apply (aa _ _ xa za).mpr
      rcases hr.2.2.1 _ _ xa za with h|rfl|h
      · exact h
      · exact (n c).elim
      · exact (n (cl _ _ _ za xa h c)).elim
    · exact (ab _ _ xa hz' za).mpr (cr _ _ _ (db _ hy ya) (db _ hz' za)
        ((ab _ _ xa hy ya).mp hxy) ((dd _ _ hy ya hz' za).mp hyz))
    · exact (ba _ _ hx xa za).mpr (fun h => (ba _ _ hx xa ya).mp hxy
        (cl _ _ _ ya za ((aa _ _ ya za).mp hyz) h))
    · have n := (ba _ _ hx xa ya).mp hxy
      have c := (ab _ _ ya hz' za).mp hyz
      apply (dd _ _ hx xa hz' za).mpr
      rcases hs.2.2.1 _ _ (db _ hx xa) (db _ hz' za) with h|rfl|h
      · exact h
      · exact (n c).elim
      · exact (n (cr _ _ _ (db _ hz' za) (db _ hx xa) c h)).elim
    · exact (ba _ _ hx xa za).mpr (fun h => (ba _ _ hy ya za).mp hyz
        (cr _ _ _ (db _ hx xa) (db _ hy ya) h ((dd _ _ hx xa hy ya).mp hxy)))
    · exact (dd _ _ hx xa hz' za).mpr (hs.2.1 _ _ _ (db _ hx xa) (db _ hy ya) (db _ hz' za)
        ((dd _ _ hx xa hy ya).mp hxy) ((dd _ _ hy ya hz' za).mp hyz))
  have irr (x) (hx : E x U) : ¬Rel E t x x := by
    by_cases xa : E x a
    · exact fun h => hr.1 x xa ((aa _ _ xa xa).mp h)
    · exact fun h => hs.1 x (db _ hx xa) ((dd _ _ hx xa hx xa).mp h)
  refine ⟨t,graph_relation hz _ _ _ _,⟨irr,trans,?_,?_⟩,aa,bb⟩
  · intro x y hx hy
    by_cases xa : E x a <;> by_cases ya : E y a
    · rw [aa _ _ xa ya,aa _ _ ya xa]
      exact hr.2.2.1 x y xa ya
    · rw [ab _ _ xa hy ya,ba _ _ hy ya xa]
      exact (em (C x y)).imp_right Or.inr
    · rw [ba _ _ hx xa ya,ab _ _ ya hx xa]
      exact (em (C y x)).symm.imp_right Or.inr
    · rw [dd _ _ hx xa hy ya,dd _ _ hy ya hx xa]
      exact hs.2.2.1 x y (db _ hx xa) (db _ hy ya)
  · intro X hX he
    by_cases ea : ∃ i, E i X ∧ E i a
    · obtain ⟨i,hi,ia,mi⟩ := minimumPart hz X hr ea
      by_cases eb : ∃ j, E j X ∧ E j b
      · obtain ⟨j,hj,jb,mj⟩ := minimumPart hz X hs eb
        by_cases ji : Rel E t j i
        · refine ⟨j,hj,fun k hk hkj => ?_⟩
          rcases (mem_binaryUnion hz _ _ _).mp (hX k hk) with ka|kb
          · exact mi k hk ka ((aa _ _ ka ia).mp (trans _ _ _ (hX _ hk) (hX _ hj) (hX _ hi) hkj ji))
          · exact mj k hk kb ((bb _ _ kb jb).mp hkj)
        · refine ⟨i,hi,fun k hk hki => ?_⟩
          rcases (mem_binaryUnion hz _ _ _).mp (hX k hk) with ka|kb
          · exact mi k hk ka ((aa _ _ ka ia).mp hki)
          rcases hs.2.2.1 j k jb kb with h|rfl|h
          · exact ji (trans _ _ _ (hX _ hj) (hX _ hk) (hX _ hi) ((bb _ _ jb kb).mpr h) hki)
          · exact ji hki
          · exact mj k hk kb h
      · refine ⟨i,hi,fun k hk hki => ?_⟩
        have ka := ((mem_binaryUnion hz _ _ _).mp (hX k hk)).resolve_right (fun h => eb ⟨k,hk,h⟩)
        exact mi k hk ka ((aa _ _ ka ia).mp hki)
    · have xb : Subset E X b := fun i hi => db _ (hX _ hi) (fun h => ea ⟨i,hi,h⟩)
      obtain ⟨i,hi,mi⟩ := hs.2.2.2 X xb he
      exact ⟨i,hi,fun j hj h => mi j hj ((bb _ _ (xb _ hj) (xb _ hi)).mp h)⟩

end WGroup

namespace WMarginal.Orders

variable {hz : ZFModel E} {J a b r s p q : M} {d : WForce.Diagram hz}

def Before (hz : ZFModel E) (p i j : M) : Prop :=
  ∃ a r, p = orderedPair hz a r ∧ Rel E r i j

theorem before_pair (hz : ZFModel E) (a r i j : M) :
    Before hz (orderedPair hz a r) i j ↔ Rel E r i j := by
  refine ⟨?_,fun h => ⟨a,r,rfl,h⟩⟩
  rintro ⟨b,s,he,h⟩
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp he
  exact h

variable (o : Orders hz J d)
include o

theorem exists_order (ha : Small hz J a) (hne : ∃ i, E i a) :
    ∃ p, E p d.O ∧ d.Dom p = a := by
  obtain ⟨n,f,hn,hf,hfr⟩ := ha.1
  let r := Ranks.firstOrder hz n
  let s := InternalWellOrderImage.order hz r f a
  have hv : Valid hz J a s := ⟨ha,hne,graph_relation hz _ _ _ _,
    InternalWellOrderImage.wellOrder hz (Ranks.firstOrder_well hz (natural_isOrdinal hz hn))
      hf.1 (fun x => (hfr x).mp)⟩
  exact ⟨_,(o.code _).mpr ⟨a,s,rfl,hv⟩,o.dom _ _ hv⟩

theorem restrict (hp : E p d.O) (ha : Subset E a (d.Dom p)) (hne : ∃ i, E i a) :
    ∃ q, E q d.O ∧ d.Dom q = a ∧ d.sub p q := by
  obtain ⟨b,s,rfl,hv⟩ := (o.code p).mp hp
  rw [o.dom _ _ hv] at ha
  let r := graph hz (relAt 2 0 1) (fun _ : Fin 1 => s) a a
  have sp (x y) (hx : E x a) (hy : E y a) : Rel E r x y ↔ Rel E s x y := by
    rw [rel_graph,realize_relAt]
    exact ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩
  have hs := wellOrder_subset hv.2.2.2 ha
  have hr : IsWellOrder E r a := by
    refine ⟨fun x hx h => hs.1 _ hx ((sp _ _ hx hx).mp h),?_,?_,?_⟩
    · exact fun x y z hx hy hz' hxy hyz => (sp _ _ hx hz').mpr
        (hs.2.1 _ _ _ hx hy hz' ((sp _ _ hx hy).mp hxy) ((sp _ _ hy hz').mp hyz))
    · intro x y hx hy
      rw [sp _ _ hx hy,sp _ _ hy hx]
      exact hs.2.2.1 _ _ hx hy
    · intro X hX hne
      obtain ⟨i,hi,mi⟩ := hs.2.2.2 _ hX hne
      exact ⟨i,hi,fun j hj h => mi j hj ((sp _ _ (hX _ hj) (hX _ hi)).mp h)⟩
  have hv' : Valid hz J a r := ⟨⟨enumerated_sub hz hv.1.1 ha,fun i hi => hv.1.2 _ (ha i hi)⟩,
    hne,graph_relation hz _ _ _ _,hr⟩
  exact ⟨_,(o.code _).mpr ⟨a,r,rfl,hv'⟩,o.dom _ _ hv',
    (o.sub _ _ _ _ hv hv').mpr ⟨ha,fun i j hi hj => (sp i j hi hj).symm⟩⟩

theorem dom_sub (hp : E p d.O) (hq : E q d.O) (h : d.sub p q) :
    Subset E (d.Dom q) (d.Dom p) := by
  obtain ⟨a,r,rfl,ha⟩ := (o.code p).mp hp
  obtain ⟨b,s,rfl,hb⟩ := (o.code q).mp hq
  rw [o.dom _ _ ha,o.dom _ _ hb]
  exact ((o.sub _ _ _ _ ha hb).mp h).1

theorem before_sub (hp : E p d.O) (hq : E q d.O) (h : d.sub p q) {i j : M}
    (hi : E i (d.Dom q)) (hj : E j (d.Dom q)) : Before hz p i j ↔ Before hz q i j := by
  obtain ⟨a,r,rfl,ha⟩ := (o.code p).mp hp
  obtain ⟨b,s,rfl,hb⟩ := (o.code q).mp hq
  rw [o.dom _ _ hb] at hi hj
  rw [before_pair,before_pair]
  exact ((o.sub _ _ _ _ ha hb).mp h).2 i j hi hj

theorem merge (hp : E p d.O) (hq : E q d.O)
    (agree : ∀ i j, E i (d.Dom p) → E i (d.Dom q) → E j (d.Dom p) → E j (d.Dom q) →
       (Before hz p i j ↔ Before hz q i j)) :
    ∃ z, E z d.O ∧ d.Dom z = binaryUnion hz (d.Dom p) (d.Dom q) ∧ d.sub z p ∧ d.sub z q := by
  obtain ⟨a,r,rfl,ha⟩ := (o.code p).mp hp
  obtain ⟨b,s,rfl,hb⟩ := (o.code q).mp hq
  simp only [o.dom _ _ ha,o.dom _ _ hb,before_pair] at agree ⊢
  obtain ⟨t,ht,hwo,ta,tb⟩ := WGroup.merge hz ha.2.2.2 hb.2.2.2 agree
  obtain ⟨i,hi⟩ := ha.2.1
  have hv : Valid hz J (binaryUnion hz a b) t := by
    refine ⟨⟨enumerated_union hz ha.1.1 hb.1.1,?_⟩,
      ⟨i,subset_binaryUnion_left hz _ _ _ hi⟩,ht,hwo⟩
    exact fun i h => ((mem_binaryUnion hz _ _ _).mp h).elim (ha.1.2 i) (hb.1.2 i)
  exact ⟨_,(o.code _).mpr ⟨_,_,rfl,hv⟩,o.dom _ _ hv,
    (o.sub _ _ _ _ hv ha).mpr ⟨subset_binaryUnion_left hz _ _,ta⟩,
    (o.sub _ _ _ _ hv hb).mpr ⟨subset_binaryUnion_right hz _ _,tb⟩⟩

end WMarginal.Orders
end Berkeley
