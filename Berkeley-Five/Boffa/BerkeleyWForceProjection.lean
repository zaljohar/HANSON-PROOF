import Boffa.BerkeleyWForceSupport
import Boffa.BerkeleySupport
/-! Projection in §6. The graph is an actual ground relation. Its value off
the active domain plays no role in forcing or in any coded test. -/
namespace Berkeley.WForce

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalFiniteSequences InternalUltrafilterTrees InternalFreeUltrafilter
  InternalOrdinals InternalFunctionUpdates InternalFunctionRestrictions InternalHistoryInvariant
  InternalRelationOperations GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop}

namespace Diagram
variable {hz : ZFModel E} (d : Diagram hz) {B a b c t T s S u R x y z : M}

theorem projects_exists (ha : E a d.O) (hb : E b d.O)
    (hab : d.sub a b) (hT : d.Tree a t T) :
    ∃ s S, d.Tree b s S ∧ d.Projects a t T b s S := by
  obtain ⟨s,S,hS,hs,h⟩ := map_image hz (d.proper _ ha) (d.project _ _ ha hb hab) hT
  exact ⟨s,S,hS,hab,hs,h⟩

theorem projects_self (ha : E a d.O) (hT : d.Tree a t T) : d.Projects a t T a t T := by
  have h (x : M) (hx : E x T) := SeqMap.identity hz (seq_of_mem hz hT hx) (d.id _ ha)
  exact ⟨d.subRefl _ ha,h _ hT.stem,fun x hx => ⟨x,hx,h x hx⟩,fun x hx => ⟨x,hx,h x hx⟩⟩

theorem projects_mono {v V : M} (ha : E a d.O) (hb : E b d.O) (hc : E c d.O)
    (hV : d.Tree c v V) (h : d.Ext a t T b s S)
    (hp : d.Projects a t T c u R) (hq : d.Projects b s S c v V) : d.Ext c u R c v V := by
  apply d.ext_map (d.subRefl _ hc) hV h hp.2.1 hp.2.2 hq.2.1 hq.2.2
    (d.project _ _ hb hc hq.1).fn
  intro x y z w hxy hxz hyw
  have hw := d.comp _ _ _ ha hb hc h.1 hq.1 _ _ _ hxy hyw
  have hf := (d.project _ _ ha hc hp.1).fn
  obtain rfl := hf.1.2 _ _ _ hxz hw
  exact d.id _ hc _ (rel_typed hz hf.1.1 hxz).2

/-- Lift the longer stem to a node, then cut to its cone and intersect
with the pullback of the prescribed tree. The resulting stem upstairs
maps to the exact stem downstairs. -/
theorem lift_tree (ha : E a d.O) (hb : E b d.O) (hT : d.Tree a t T)
    (hS : d.Tree b s S) (hR : d.Tree b u R)
    (hp : d.Projects a t T b s S) (hq : d.Ext b u R b s S) :
    ∃ v V, d.Tree a v V ∧ d.Ext a v V a t T ∧ SeqMap E (d.f a b) v u ∧ d.Ext a v V b u R := by
  obtain ⟨hsu,hRS⟩ := (d.ext_self hb hR hS).mp hq
  obtain ⟨v,hv,hm⟩ := hp.2.2.2 _ (hRS _ hR.stem)
  have hvk := seq_of_mem hz hT hv
  have htv := hp.2.1.reflect hz (seq_of_mem hz hT hT.stem) hvk hm hsu (hT.comparable _ hv)
  obtain ⟨A,hA,hAT⟩ := exists_cone hz hT hv htv (fun _ h => (mem_finiteSequences hz _ _).mp h)
  obtain ⟨C,hC,hCR⟩ := pull_tree hz (d.proper _ ha) (d.project _ _ ha hb hp.1) hR hvk hm
  obtain ⟨V,hV,hVA,hVC⟩ := intersect_tree hz (d.proper _ ha) hA hC
  exact ⟨v,V,hV,(d.ext_self ha hV hT).mpr ⟨htv,fun i hi => ((hAT i).mp (hVA i hi)).1⟩,
    hm,hp.1,⟨u,hR.stem,hm,fun _ h => h⟩,fun i hi => hCR i (hVC i hi)⟩

theorem dense (hB : d.Supported B) (p : Condition d.poset) :
    ∃ q : Condition d.poset, q ≤ p ∧ d.Active B q.val := by
  rcases p with ⟨p,hp⟩
  rcases (d.mem_poset p).mp hp with rfl | ⟨a,t,T,rfl,ha,hT⟩
  · obtain ⟨a,ha,he⟩ := hB.exists_order
    obtain ⟨t,T,hT⟩ := d.nonempty_tree ha
    exact ⟨⟨_,(d.mem_code _ _ _).mpr ⟨ha,hT⟩⟩,Or.inl rfl,a,t,T,rfl,he.symm ▸ (fun _ h => h)⟩
  · obtain ⟨b,hb,hba,hBb⟩ := hB.enlarge _ ha
    obtain ⟨s,S,hS,h⟩ := d.enlarge ha hb hba hT
    exact ⟨⟨_,(d.mem_code _ _ _).mpr ⟨hb,hS⟩⟩,(d.below_code _ _ _ _ _ _).mpr h,b,s,S,rfl,hBb⟩

theorem active_closed (hB : d.Supported B) {p q : Condition d.poset}
    (hp : d.Active B p.val) (h : q ≤ p) : d.Active B q.val := by
  obtain ⟨a,t,T,hp,hBa⟩ := hp
  rcases (d.mem_poset _).mp q.property with hq | ⟨b,s,S,hq,hb,_⟩
  · rw [le_iff_below,hq,hp,d.empty_below] at h
    exact (code_ne hz _ _ _ h).elim
  rw [le_iff_below,hq,hp,d.below_code] at h
  have ha := ((d.mem_code _ _ _).mp (hp ▸ p.property)).1
  exact ⟨b,s,S,hq,fun i hi => hB.dom_sub _ _ hb ha h.1 i (hBa i hi)⟩

theorem projGraph_unique (hB : d.Supported B) (hy : Rel E (d.projGraph B) x y)
    (hz' : Rel E (d.projGraph B) x z) : y = z := by
  obtain ⟨hx,hyc,a,t,T,b,s,S,rfl,rfl,hbB,hp⟩ := (d.projGraph_spec _ _ _).mp hy
  obtain ⟨_,hzc,a',t',T',c,u,R,he,rfl,hcB,hq⟩ := (d.projGraph_spec _ _ _).mp hz'
  obtain ⟨rfl,rfl,rfl⟩ := (code_eq hz _ _ _ _ _ _).mp he
  have ha := ((d.mem_code _ _ _).mp hx).1
  obtain ⟨hb,hS⟩ := (d.mem_code _ _ _).mp hyc
  obtain ⟨hc,hR⟩ := (d.mem_code _ _ _).mp hzc
  obtain rfl := hB.unique _ _ _ ha hb hc hbB hcB hp.1 hq.1
  have hf := (d.project _ _ ha hb hp.1).fn
  exact (code_eq hz _ _ _ _ _ _).mpr ⟨rfl,hp.2.1.unique hz hf hq.2.1
    (seq_of_mem hz hS hS.stem) (seq_of_mem hz hR hR.stem),
    hp.2.2.unique hz hf hS hR hq.2.2⟩

theorem projGraph_active (hB : d.Supported B) (hy : Rel E (d.projGraph B) x y) :
    d.Active B x := by
  obtain ⟨hx,hyc,a,t,T,b,s,S,rfl,rfl,hbB,hp⟩ := (d.projGraph_spec _ _ _).mp hy
  have ha := ((d.mem_code _ _ _).mp hx).1
  have hb := ((d.mem_code _ _ _).mp hyc).1
  exact ⟨a,t,T,rfl,hbB ▸ hB.dom_sub _ _ ha hb hp.1⟩

theorem projGraph_self (q : d.Local B) : Rel E (d.projGraph B) q.val.val q.val.val := by
  obtain ⟨a,t,T,he,haB⟩ := q.property
  obtain ⟨ha,hT⟩ := (d.mem_code _ _ _).mp (he ▸ q.val.property)
  exact (d.projGraph_spec _ _ _).mpr ⟨q.val.property,q.val.property,a,t,T,a,t,T,
    he,he,haB,d.projects_self ha hT⟩

theorem projGraph_mono (hB : d.Supported B) {p q r w : Condition d.poset}
    (hpr : Rel E (d.projGraph B) p.val r.val)
    (hqw : Rel E (d.projGraph B) q.val w.val) (h : p ≤ q) : r ≤ w := by
  obtain ⟨_,_,a,t,T,c,u,R,hp,hr,hcB,hpr⟩ := (d.projGraph_spec _ _ _).mp hpr
  obtain ⟨_,_,b,s,S,c',v,V,hq,hw,hc'B,hqw⟩ := (d.projGraph_spec _ _ _).mp hqw
  have ha := ((d.mem_code _ _ _).mp (hp ▸ p.property)).1
  have hb := ((d.mem_code _ _ _).mp (hq ▸ q.property)).1
  have hc := ((d.mem_code _ _ _).mp (hr ▸ r.property)).1
  obtain ⟨hc',hV⟩ := (d.mem_code _ _ _).mp (hw ▸ w.property)
  rw [le_iff_below,hp,hq,d.below_code] at h
  obtain rfl := hB.unique _ _ _ ha hc hc' hcB hc'B hpr.1
    (d.subTrans _ _ _ ha hb hc' h.1 hqw.1)
  rw [le_iff_below,hr,hw,d.below_code]
  exact d.projects_mono ha hb hc hV h hpr hqw

/-- Lift to a global condition directly extending the local one. -/
theorem projGraph_lift (hB : d.Supported B) {p : Condition d.poset} {q r : d.Local B}
    (hpr : Rel E (d.projGraph B) p.val r.val.val) (h : q ≤ r) :
    ∃ x : Condition d.poset, x ≤ p ∧ x ≤ q.val := by
  obtain ⟨_,_,a,t,T,b,s,S,hp,hr,hbB,hpr⟩ := (d.projGraph_spec _ _ _).mp hpr
  obtain ⟨c,u,R,hq,hcB⟩ := q.property
  obtain ⟨ha,hT⟩ := (d.mem_code _ _ _).mp (hp ▸ p.property)
  obtain ⟨hb,hS⟩ := (d.mem_code _ _ _).mp (hr ▸ r.val.property)
  obtain ⟨hc,hR⟩ := (d.mem_code _ _ _).mp (hq ▸ q.val.property)
  change q.val ≤ r.val at h
  rw [le_iff_below,hq,hr,d.below_code] at h
  obtain rfl := hB.unique _ _ _ hc hb hc hbB hcB h.1 (d.subRefl _ hc)
  obtain ⟨v,V,hV,hx,_,hy⟩ := d.lift_tree ha hb hT hS hR hpr h
  refine ⟨⟨_,(d.mem_code _ _ _).mpr ⟨ha,hV⟩⟩,?_,?_⟩
  · rw [le_iff_below,hp]
    exact (d.below_code _ _ _ _ _ _).mpr hx
  · rw [le_iff_below,hq]
    exact (d.below_code _ _ _ _ _ _).mpr hy

private theorem point_exists (hB : d.Supported B) (p : Condition d.poset) :
    ∃ q : d.Local B, d.Active B p.val → Rel E (d.projGraph B) p.val q.val.val := by
  by_cases h : d.Active B p.val
  · obtain ⟨a,t,T,hp,hBa⟩ := h
    obtain ⟨ha,hT⟩ := (d.mem_code _ _ _).mp (hp ▸ p.property)
    obtain ⟨b,hb,hbB,hab⟩ := hB.restrict _ ha hBa
    obtain ⟨s,S,hS,hm⟩ := d.projects_exists ha hb hab hT
    have hq := (d.mem_code _ _ _).mpr ⟨hb,hS⟩
    exact ⟨⟨⟨_,hq⟩,b,s,S,rfl,hbB⟩,fun _ =>
      (d.projGraph_spec _ _ _).mpr ⟨p.property,hq,a,t,T,b,s,S,hp,rfl,hbB,hm⟩⟩
  · obtain ⟨a,ha,haB⟩ := hB.exists_order
    obtain ⟨t,T,hT⟩ := d.nonempty_tree ha
    exact ⟨⟨⟨_,(d.mem_code _ _ _).mpr ⟨ha,hT⟩⟩,a,t,T,rfl,haB⟩,fun h' => (h h').elim⟩

noncomputable def projection (hB : d.Supported B) :
    Support.Projection (Condition d.poset) (d.Local B) where
  active p := d.Active B p.val
  project p := (d.point_exists hB p).choose
  dense := d.dense hB
  closed := d.active_closed hB
  mono := by
    intro p q hp h
    exact d.projGraph_mono hB ((d.point_exists hB q).choose_spec (d.active_closed hB hp h))
      ((d.point_exists hB p).choose_spec hp) h
  lift := by
    intro p q hp h
    obtain ⟨x,hx,hxq⟩ := d.projGraph_lift hB ((d.point_exists hB p).choose_spec hp) h
    exact ⟨x,hx,d.projGraph_mono hB ((d.point_exists hB x).choose_spec (d.active_closed hB hp hx))
      (d.projGraph_self q) hxq⟩

theorem projGraph_iff (hB : d.Supported B) (p : Condition d.poset) (q : M) :
    Rel E (d.projGraph B) p.val q ↔ (d.projection hB).active p ∧
      q = ((d.projection hB).project p).val.val := by
  constructor
  · intro h
    have ha := d.projGraph_active hB h
    exact ⟨ha,d.projGraph_unique hB h ((d.point_exists hB p).choose_spec ha)⟩
  · rintro ⟨h,rfl⟩
    exact (d.point_exists hB p).choose_spec h

end Diagram
end Berkeley.WForce
