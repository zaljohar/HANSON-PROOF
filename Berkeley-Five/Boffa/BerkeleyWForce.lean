import Boffa.BerkeleyWForceProjection
import Boffa.BerkeleyWForcePresented

/-! Lemma 7. Amalgamate internal finite ordered coordinates, their stems and
their continuation trees. In the empty intersection case no order or forcing on
the empty set is used. -/
namespace Berkeley.WForce

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalFiniteSequences InternalUltrafilterTrees InternalFreeUltrafilter
  InternalOrdinals InternalFunctionUpdates InternalFunctionRestrictions InternalHistoryInvariant
  InternalRelationOperations GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop}

open WMarginal WMarginal.Orders
namespace Diagram

private def joinAt : Formula 4 :=
  .exists_ (.exists_ (.and (relAt 4 2 1) (.and (relAt 5 2 0)
    (.all (.iff (.member 0 4) (.or (.member 0 2) (.member 0 1)))))))

private theorem join_spec (hz : ZFModel E) (t s i z : M) :
    Realize E joinAt (extend i (extend z (params2 t s))) ↔
      ∃ x y, Rel E t i x ∧ Rel E s i y ∧ z = binaryUnion hz x y := by
  simp only [joinAt,realize_exists,realize_and,realize_relAt,Realize,realize_iff,realize_or]
  change (∃ x y, Rel E t i x ∧ Rel E s i y ∧ ∀ w, E w z ↔ E w x ∨ E w y) ↔ _
  simp only [← mem_binaryUnion hz]
  exact ⟨fun ⟨x,y,hx,hy,h⟩ => ⟨x,y,hx,hy,hz.extensionality _ _ h⟩,
    fun ⟨x,y,hx,hy,h⟩ => ⟨x,y,hx,hy,fun _ => by rw [h]⟩⟩

variable {hz : ZFModel E} (d : Diagram hz)
  {J κ B a b c t T s S u R n m x y : M}

private theorem join_vectors (v : Properties hz κ d)
    (ha : E a d.O) (hb : E b d.O) (hc : E c d.O)
    (he : d.Dom c = binaryUnion hz (d.Dom a) (d.Dom b)) (hca : d.sub c a) (hcb : d.sub c b)
    (hx : E x (d.K a)) (hy : E y (d.K b))
    (h : ∀ j z w, Rel E x j z → Rel E y j w → z = w) :
    E (binaryUnion hz x y) (d.K c) ∧ Rel E (d.f c a) (binaryUnion hz x y) x ∧
      Rel E (d.f c b) (binaryUnion hz x y) y := by
  have fx := (v.vector _ ha _).mp hx
  have fy := (v.vector _ hb _).mp hy
  have f : IsFunction E (binaryUnion hz x y) (d.Dom c) κ := by
    rw [he]
    refine ⟨isPartialFunction_binaryUnion hz
      (partialFunction_mono fx.1 (subset_binaryUnion_left hz _ _) (fun _ h => h))
      (partialFunction_mono fy.1 (subset_binaryUnion_right hz _ _) (fun _ h => h)) h,?_⟩
    intro i hi
    rcases (mem_binaryUnion hz _ _ _).mp hi with hi|hi
    · obtain ⟨z,hz'⟩ := fx.2 _ hi
      exact ⟨_,rel_mono (subset_binaryUnion_left hz x y) hz'⟩
    · obtain ⟨z,hz'⟩ := fy.2 _ hi
      exact ⟨_,rel_mono (subset_binaryUnion_right hz x y) hz'⟩
  have hf := (v.vector _ hc _).mpr f
  exact ⟨hf,(v.proj _ _ hc ha hca _ _).mpr
    ⟨hf,(restrict_eq_of_extension hz fx f.1 (subset_binaryUnion_left hz x y)).symm⟩,
    (v.proj _ _ hc hb hcb _ _).mpr
    ⟨hf,(restrict_eq_of_extension hz fy f.1 (subset_binaryUnion_right hz x y)).symm⟩⟩

private theorem join_stems (v : Properties hz κ d)
    (ha : E a d.O) (hb : E b d.O) (hc : E c d.O)
    (he : d.Dom c = binaryUnion hz (d.Dom a) (d.Dom b)) (hca : d.sub c a) (hcb : d.sub c b)
    (ht : IsFunction E t n (d.K a)) (hs : IsFunction E s n (d.K b))
    (h : ∀ i x y, Rel E t i x → Rel E s i y → ∀ j z w, Rel E x j z → Rel E y j w → z = w) :
    ∃ u, IsFunction E u n (d.K c) ∧ SeqMap E (d.f c a) u t ∧ SeqMap E (d.f c b) u s := by
  let u := graph hz joinAt (params2 t s) n (d.K c)
  have join (i x y : M) (hx : Rel E t i x) (hy : Rel E s i y) :=
    d.join_vectors v ha hb hc he hca hcb (rel_typed hz ht.1.1 hx).2
      (rel_typed hz hs.1.1 hy).2 (h i x y hx hy)
  have hu : IsFunction E u n (d.K c) := by
    apply graph_function
    · intro i x y _ _ _ hx hy
      obtain ⟨r,s',hr,hs',rfl⟩ := (join_spec hz _ _ _ _).mp hx
      obtain ⟨r',s'',hr',hs'',rfl⟩ := (join_spec hz _ _ _ _).mp hy
      rw [ht.1.2 _ _ _ hr hr',hs.1.2 _ _ _ hs' hs'']
    · intro i hi
      obtain ⟨x,hx⟩ := ht.2 i hi
      obtain ⟨y,hy⟩ := hs.2 i hi
      exact ⟨_,(join _ _ _ hx hy).1,(join_spec hz _ _ _ _).mpr ⟨x,y,hx,hy,rfl⟩⟩
  refine ⟨u,hu,⟨_,function_domain hz hu,function_domain hz ht,?_⟩,
    ⟨_,function_domain hz hu,function_domain hz hs,?_⟩⟩
  · intro i z x hz' hx
    obtain ⟨x',y,hx',hy,rfl⟩ := (join_spec hz _ _ _ _).mp ((rel_graph hz _ _ _ _ _ _).mp hz').2.2
    obtain rfl := ht.1.2 _ _ _ hx hx'
    exact (join i x y hx hy).2.1
  · intro i z y hz' hy
    obtain ⟨x,y',hx,hy',rfl⟩ := (join_spec hz _ _ _ _).mp ((rel_graph hz _ _ _ _ _ _).mp hz').2.2
    obtain rfl := hs.1.2 _ _ _ hy hy'
    exact (join i x y hx hy).2.2

private theorem join_trees (o : Orders hz J d) (v : Properties hz κ d)
    (ha : E a d.O) (hb : E b d.O) (hT : d.Tree a t T) (hS : d.Tree b s S)
    (hnt : IsDomain E n t) (hns : IsDomain E n s)
    (ho : ∀ i j, E i (d.Dom a) → E i (d.Dom b) → E j (d.Dom a) → E j (d.Dom b) →
      (Before hz a i j ↔ Before hz b i j))
    (h : ∀ i x y, Rel E t i x → Rel E s i y → ∀ j z w, Rel E x j z → Rel E y j w → z = w) :
    ∃ c u R, E c d.O ∧ d.Tree c u R ∧ d.Ext c u R a t T ∧ d.Ext c u R b s S := by
  obtain ⟨c,hc,he,hca,hcb⟩ := o.merge ha hb ho
  obtain ⟨n',hn,ht⟩ := seq_of_mem hz hT hT.stem
  obtain ⟨m',_,hs⟩ := seq_of_mem hz hS hS.stem
  obtain rfl := domain_unique hz hnt (function_domain hz ht)
  obtain rfl := domain_unique hz hns (function_domain hz hs)
  obtain ⟨u,hu,hut,hus⟩ := d.join_stems v ha hb hc he hca hcb ht hs h
  have hu' : IsFiniteSequence E u (d.K c) := ⟨_,hn,hu⟩
  have hU := d.proper _ hc
  obtain ⟨A,hA,hAT⟩ := pull_tree hz hU (d.project _ _ hc ha hca) hT hu' hut
  obtain ⟨C,hC,hCS⟩ := pull_tree hz hU (d.project _ _ hc hb hcb) hS hu' hus
  obtain ⟨R,hR,hRA,hRC⟩ := intersect_tree hz hU hA hC
  exact ⟨c,u,R,hc,hR,⟨hca,⟨t,hT.stem,hut,fun _ h => h⟩,fun x hx => hAT _ (hRA x hx)⟩,
    hcb,⟨s,hS.stem,hus,fun _ h => h⟩,fun x hx => hCS _ (hRC x hx)⟩

private theorem lift_common (hB : d.Supported B) {p : Condition d.poset} {q : d.Local B}
    (hp : (d.projection hB).active p) (h : q ≤ (d.projection hB).project p)
    (he : q.val.val = code hz c u R) :
    ∃ a t T t' T', p.val = code hz a t T ∧ E a d.O ∧ d.Tree a t' T' ∧
      d.Ext a t' T' a t T ∧ d.sub a c ∧ SeqMap E (d.f a c) t' u := by
  obtain ⟨_,_,a,t,T,b,s,S,hp',hr,hbB,hpr⟩ := (d.projGraph_spec _ _ _).mp
    ((d.projGraph_iff hB p _).mpr ⟨hp,rfl⟩)
  obtain ⟨ha,hT⟩ := (d.mem_code _ _ _).mp (hp' ▸ p.property)
  obtain ⟨hb,hS⟩ := (d.mem_code _ _ _).mp (hr ▸ ((d.projection hB).project p).val.property)
  obtain ⟨hc,hR⟩ := (d.mem_code _ _ _).mp (he ▸ q.val.property)
  have hcB : d.Dom c = B := by
    obtain ⟨c',u',R',he',h'⟩ := q.property
    rw [((code_eq hz _ _ _ _ _ _).mp (he.symm.trans he')).1]
    exact h'
  change q.val ≤ ((d.projection hB).project p).val at h
  rw [le_iff_below,he,hr,d.below_code] at h
  obtain rfl := hB.unique _ _ _ hc hb hc hbB hcB h.1 (d.subRefl _ hc)
  obtain ⟨t',T',hT',hex,hm,_⟩ := d.lift_tree ha hb hT hS hR hpr h
  exact ⟨_,_,_,_,_,hp',ha,hT',hex,hpr.1,hm⟩

/-- Lemma 7 for a nonempty intersection. The hypothesis allows the two
restrictions merely to have a common extension. -/
theorem amalgamate (o : Orders hz J d) (v : Properties hz κ d) (hB : d.Supported B)
    (p q : Condition d.poset) (hp : (d.projection hB).active p) (hq : (d.projection hB).active q)
    (hover : ∀ a t T b s S, p.val = code hz a t T → q.val = code hz b s S →
      ∀ i, E i (d.Dom a) → E i (d.Dom b) → E i B)
    (hcomp : ∃ r, r ≤ (d.projection hB).project p ∧ r ≤ (d.projection hB).project q) :
    ∃ r : Condition d.poset, r ≤ p ∧ r ≤ q := by
  obtain ⟨r,hrp,hrq⟩ := hcomp
  obtain ⟨c,u,R,he,hcB⟩ := r.property
  obtain ⟨hc,hR⟩ := (d.mem_code _ _ _).mp (he ▸ r.val.property)
  obtain ⟨a,t,T,t',T',hpa,ha,hT,ht,hac,htu⟩ := d.lift_common hB hp hrp he
  obtain ⟨b,s,S,s',S',hqb,hb,hS,hs,hbc,hsu⟩ := d.lift_common hB hq hrq he
  have meet (i : M) (hi : E i (d.Dom a)) (hi' : E i (d.Dom b)) : E i (d.Dom c) :=
    hcB.symm ▸ hover _ _ _ _ _ _ hpa hqb i hi hi'
  obtain ⟨n,_,hn⟩ := seq_of_mem hz hR hR.stem
  have hnt := htu.left_dom hz (function_domain hz hn)
  have hns := hsu.left_dom hz (function_domain hz hn)
  have ho (i j : M) (hi : E i (d.Dom a)) (hi' : E i (d.Dom b))
      (hj : E j (d.Dom a)) (hj' : E j (d.Dom b)) : Before hz a i j ↔ Before hz b i j :=
    (o.before_sub ha hc hac (meet _ hi hi') (meet _ hj hj')).trans
      (o.before_sub hb hc hbc (meet _ hi hi') (meet _ hj hj')).symm
  have hag (i x y : M) (hx : Rel E t' i x) (hy : Rel E s' i y)
      (j z w : M) (hz' : Rel E x j z) (hw : Rel E y j w) : z = w := by
    obtain ⟨k,hk,hxk⟩ := htu.forward hx
    have hyk := hsu.entry hy hk
    obtain ⟨hx',he'⟩ := (v.proj _ _ ha hc hac _ _).mp hxk
    obtain ⟨hy',he''⟩ := (v.proj _ _ hb hc hbc _ _).mp hyk
    have hj := meet j (rel_typed hz ((v.vector _ ha _).mp hx').1.1 hz').1
      (rel_typed hz ((v.vector _ hb _).mp hy').1.1 hw).1
    apply ((v.vector _ hc _).mp (rel_typed hz hn.1.1 hk).2).1.2 j z w
    · rw [he',rel_restrict hz]
      exact ⟨hz',hj⟩
    · rw [he'',rel_restrict hz]
      exact ⟨hw,hj⟩
  obtain ⟨z,w,W,hz',hW,hWa,hWb⟩ := d.join_trees o v ha hb hT hS hnt hns ho hag
  have hTp := ((d.mem_code _ _ _).mp (hpa ▸ p.property)).2
  have hSq := ((d.mem_code _ _ _).mp (hqb ▸ q.property)).2
  refine ⟨⟨_,(d.mem_code _ _ _).mpr ⟨hz',hW⟩⟩,?_,?_⟩
  · rw [le_iff_below,hpa]
    exact (d.below_code _ _ _ _ _ _).mpr (d.ext_trans hz' ha ha hTp hWa ht)
  · rw [le_iff_below,hqb]
    exact (d.below_code _ _ _ _ _ _).mpr (d.ext_trans hz' hb hb hSq hWb hs)


private theorem lengthen_shorter (o : Orders hz J d) (v : Properties hz κ d)
    (ha : E a d.O) (hb : E b d.O) (hT : d.Tree a t T) (hS : d.Tree b s S)
    (hdisj : ∀ i, E i (d.Dom a) → E i (d.Dom b) → False)
    (ht : IsFunction E t n (d.K a)) (hs : IsFunction E s m (d.K b))
    (hn : E n (omega hz)) (hm : E m (omega hz)) (hle : Subset E n m) :
    ∃ z w W, E z d.O ∧ d.Tree z w W ∧ d.Ext z w W a t T ∧ d.Ext z w W b s S := by
  obtain ⟨u,hu,htu,hmu⟩ := reach_length hz (d.proper _ ha) hT (function_domain hz ht) hn hm hle
  obtain ⟨R,hR,hRT⟩ := exists_cone hz hT hu htu (fun _ h => (mem_finiteSequences hz _ _).mp h)
  have hRT' := (d.ext_self ha hR hT).mpr ⟨htu,fun i hi => ((hRT i).mp hi).1⟩
  have hag (i x y : M) (hx : Rel E u i x) (hy : Rel E s i y)
      (j z w : M) (hz' : Rel E x j z) (hw : Rel E y j w) : z = w := by
    obtain ⟨_,_,hf⟩ := seq_of_mem hz hT hu
    have hx' := (v.vector _ ha _).mp (rel_typed hz hf.1.1 hx).2
    have hy' := (v.vector _ hb _).mp (rel_typed hz hs.1.1 hy).2
    exact (hdisj j (rel_typed hz hx'.1.1 hz').1 (rel_typed hz hy'.1.1 hw).1).elim
  obtain ⟨z,w,W,hz',hW,hWR,hWS⟩ := d.join_trees o v ha hb hR hS hmu (function_domain hz hs)
    (fun i _ hi hi' _ _ => (hdisj i hi hi').elim) hag
  exact ⟨z,w,W,hz',hW,d.ext_trans hz' ha ha hT hWR hRT',hWS⟩

/-- Lemma 7 for disjoint supports, including the case where either argument
is the greatest condition. The shorter stem can have nonstandard length. -/
theorem disjoint (o : Orders hz J d) (v : Properties hz κ d) (p q : Condition d.poset)
    (hdisj : ∀ a t T b s S, p.val = code hz a t T → q.val = code hz b s S →
      ∀ i, E i (d.Dom a) → E i (d.Dom b) → False) :
    ∃ r : Condition d.poset, r ≤ p ∧ r ≤ q := by
  rcases (d.mem_poset _).mp p.property with hp | ⟨a,t,T,hp,ha,hT⟩
  · exact ⟨q,Or.inl hp,le_rfl⟩
  rcases (d.mem_poset _).mp q.property with hq | ⟨b,s,S,hq,hb,hS⟩
  · exact ⟨p,le_rfl,Or.inl hq⟩
  have hd := hdisj _ _ _ _ _ _ hp hq
  obtain ⟨n,hn,ht⟩ := (finiteSequence_iff hz _ _).mp (seq_of_mem hz hT hT.stem)
  obtain ⟨m,hm,hs⟩ := (finiteSequence_iff hz _ _).mp (seq_of_mem hz hS hS.stem)
  have h : ∃ z w W, E z d.O ∧ d.Tree z w W ∧ d.Ext z w W a t T ∧ d.Ext z w W b s S := by
    rcases ordinal_trichotomy hz (natural_isOrdinal hz hn) (natural_isOrdinal hz hm) with h|rfl|h
    · exact d.lengthen_shorter o v ha hb hT hS hd ht hs hn hm ((natural_isOrdinal hz hm).1 _ h)
    · exact d.lengthen_shorter o v ha hb hT hS hd ht hs hn hm (fun _ he => he)
    · obtain ⟨z,w,W,hz',hW,hb',ha'⟩ := d.lengthen_shorter o v hb ha hS hT
        (fun i hi hi' => hd i hi' hi) hs ht hm hn ((natural_isOrdinal hz hn).1 _ h)
      exact ⟨z,w,W,hz',hW,ha',hb'⟩
  obtain ⟨z,w,W,hz',hW,ha',hb'⟩ := h
  refine ⟨⟨_,(d.mem_code _ _ _).mpr ⟨hz',hW⟩⟩,?_,?_⟩
  · rw [le_iff_below,hp]
    exact (d.below_code _ _ _ _ _ _).mpr ha'
  · rw [le_iff_below,hq]
    exact (d.below_code _ _ _ _ _ _).mpr hb'


/-- The forcing library requires only a preorder. For these concrete order
codes the extension relation is also antisymmetric. -/
theorem antisymm (o : Orders hz J d) {p q : Condition d.poset} (h : p ≤ q) (h' : q ≤ p) :
    p = q := by
  rcases (d.mem_poset _).mp p.property with hp | ⟨a,t,T,hp,ha,hT⟩
  · rw [le_iff_below,hp,d.empty_below] at h
    exact Subtype.ext (hp.trans h.symm)
  rcases (d.mem_poset _).mp q.property with hq | ⟨b,s,S,hq,hb,hS⟩
  · rw [le_iff_below,hq,d.empty_below] at h'
    exact Subtype.ext (h'.trans hq.symm)
  rw [le_iff_below,hp,hq,d.below_code] at h h'
  have hd := hz.extensionality (d.Dom a) (d.Dom b)
    (fun i => ⟨o.dom_sub hb ha h'.1 i,o.dom_sub ha hb h.1 i⟩)
  have hs : d.Supported (d.Dom a) := by
    obtain ⟨X,r,rfl,hX⟩ := (o.code a).mp ha
    rw [o.dom _ _ hX]
    exact d.supported o hX.1 hX.2.1
  obtain rfl := hs.unique a a b ha ha hb rfl hd.symm (d.subRefl a ha) h.1
  obtain ⟨hst,hTS⟩ := (d.ext_self ha hT hS).mp h
  obtain ⟨hts,hST⟩ := (d.ext_self ha hS hT).mp h'
  apply Subtype.ext
  rw [hp,hq,code_eq hz]
  exact ⟨rfl,hz.extensionality _ _ (fun i => ⟨hts i,hst i⟩),
    hz.extensionality _ _ (fun i => ⟨hTS i,hST i⟩)⟩

/-- Composition preserves the exact image tree in both directions. -/
theorem projects_comp (ha : E a d.O) (hb : E b d.O) (hc : E c d.O)
    (h : d.Projects a t T b s S) (h' : d.Projects b s S c u R) :
    d.Projects a t T c u R := by
  have comp := d.comp a b c ha hb hc h.1 h'.1
  refine ⟨d.subTrans _ _ _ ha hb hc h.1 h'.1,h.2.1.comp hz h'.2.1 comp,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := h.2.2.1 _ hx
    obtain ⟨z,hz',hyz⟩ := h'.2.2.1 _ hy
    exact ⟨z,hz',hxy.comp hz hyz comp⟩
  · intro z hz'
    obtain ⟨y,hy,hyz⟩ := h'.2.2.2 _ hz'
    obtain ⟨x,hx,hxy⟩ := h.2.2.2 _ hy
    exact ⟨x,hx,hxy.comp hz hyz comp⟩

theorem projGraph_comp {A p q r : M}
    (h : Rel E (d.projGraph A) p q) (h' : Rel E (d.projGraph B) q r) :
    Rel E (d.projGraph B) p r := by
  obtain ⟨hp,hq,a,t,T,b,s,S,rfl,rfl,_,hab⟩ := (d.projGraph_spec _ _ _).mp h
  obtain ⟨_,hr,b',s',S',c,u,R,he,rfl,hcB,hbc⟩ := (d.projGraph_spec _ _ _).mp h'
  obtain ⟨rfl,rfl,rfl⟩ := (code_eq hz _ _ _ _ _ _).mp he
  exact (d.projGraph_spec _ _ _).mpr ⟨hp,hr,_,_,_,_,_,_,rfl,rfl,hcB,d.projects_comp
    ((d.mem_code _ _ _).mp hp).1 ((d.mem_code _ _ _).mp hq).1
    ((d.mem_code _ _ _).mp hr).1 hab hbc⟩

theorem projection_comp {A : M} (hA : d.Supported A) (hB : d.Supported B)
    (hBA : Subset E B A) (p : Condition d.poset) (hp : (d.projection hA).active p) :
    (d.projection hB).project ((d.projection hA).project p).val =
      (d.projection hB).project p := by
  let q := (d.projection hA).project p
  have hq : (d.projection hB).active q.val := by
    obtain ⟨a,t,T,h,he⟩ := q.property
    exact ⟨a,t,T,h,he.symm ▸ hBA⟩
  have h := d.projGraph_comp ((d.projGraph_iff hA p _).mpr ⟨hp,rfl⟩)
    ((d.projGraph_iff hB q.val _).mpr ⟨hq,rfl⟩)
  exact Subtype.ext (Subtype.ext (((d.projGraph_iff hB p _).mp h).2))

end Diagram
end Berkeley.WForce
