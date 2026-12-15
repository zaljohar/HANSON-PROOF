import Boffa.BerkeleyWGraphBase

/-! First unused range stage and the simultaneous placement of Lemma 4. -/
namespace Berkeley.WGraph
open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOmega InternalOrdinals InternalCardinals InternalWellOrdering
  InternalCumulativeHierarchy InternalSequenceOrder SequenceCompactness
  InternalStageMatching InternalVertexStage InternalFiniteSets InternalGraphNeighborhoods


  InternalInfiniteCardinals InternalOrderTypes InternalWellOrders InternalFormulaCodes
  InternalCardinalProducts Ranks

variable {M : Type} {E : M → M → Prop} {hz : ZFModel E}
variable {I C H f A B p m n r : M}

/-- Enumerated internal sets are finite in ZF. Order their least preimages
inside the given finite ordinal and use finite pigeonhole. -/
theorem finite_enumerated (hz : ZFModel E) (h : Enumerated E (omega hz) A) :
    IsInternallyFinite E A (omega hz) := by
  obtain ⟨n,f,hn,hf,hA⟩ := h
  have hn' := natural_isOrdinal hz hn
  obtain ⟨e,he⟩ := enumerated_injects hz hn' hf hA
  obtain ⟨J,hJ,g,hg⟩ := exists_orderType hz
    (wellOrder_subset (firstOrder_well hz hn') (range_subset hz e n))
  have hi := injection_compose hz (injection_to_range hz he) hg.1
  have hb : IsBijection E (compose hz e g A J) A J := by
    refine ⟨hi,?_⟩
    intro j hj
    obtain ⟨k,hk⟩ := hg.2.1 j hj
    obtain ⟨x,_,hx⟩ := (mem_range_typed hz he.1.1.1 k).mp
      (rel_typed hz hg.1.1.1.1 hk).1
    exact ⟨x,(rel_compose hz (injection_to_range hz he).1.1.1 hg.1.1.1.1 _ _).mpr ⟨k,hx,hk⟩⟩
  have hb' := inverse_bijection hz hb
  refine ⟨J,?_,_,hb'⟩
  rcases ordinal_trichotomy hz hJ hn' with hlt | rfl | hgt
  · exact omega_transitive hz _ hn _ hlt
  · exact hn
  · have hs : Subset E (succ hz n) J := by
      intro x hx
      rcases (mem_succ hz _ _).mp hx with h|rfl
      · exact hJ.1 _ hgt _ h
      · exact hgt
    exact (natural_no_successor_injection hz hn
      (injects_mono_domain hz hs ⟨_,injection_compose hz hb'.1 he⟩)).elim

def TargetBelow (E : M → M → Prop) (p r : M) : Prop :=
  ∀ x y, Rel E p x y → Below E y r

def Fresh (E : M → M → Prop) (w p r : M) : Prop :=
  E r w ∧ TargetBelow E p r ∧ ∀ i, E i r → ¬ TargetBelow E p i

def targetBelowAt {k} (p r : Fin k) : Formula k :=
  .all (.all (.implies (relAt p.succ.succ 1 0) (belowAt 0 r.succ.succ)))

theorem targetBelow_spec {k} (p r : Fin k) (e : Fin k → M) :
    Realize E (targetBelowAt p r) e ↔ TargetBelow E (e p) (e r) := by
  simp only [targetBelowAt,Realize,realize_relAt,realize_belowAt,TargetBelow]
  rfl

def freshAt {k} (w p r : Fin k) : Formula k :=
  .and (.member r w) (.and (targetBelowAt p r)
    (.all (.implies (.member 0 r.succ) (targetBelowAt p.succ 0).neg)))

theorem fresh_spec {k} (w p r : Fin k) (e : Fin k → M) :
    Realize E (freshAt w p r) e ↔ Fresh E (e w) (e p) (e r) := by
  simp only [freshAt,realize_and,Realize,realize_neg,targetBelow_spec,Fresh]
  rfl

theorem fresh_exists (hp : BoundedMatch E I A B p m) (hm : E m (omega hz)) :
    ∃ r, Fresh E (omega hz) p r := by
  obtain ⟨T,hT⟩ := hz.separation 1 (targetBelowAt 1 0) (fun _ => p) (omega hz)
  have ht (r : M) : E r T ↔ E r (omega hz) ∧ TargetBelow E p r := by
    rw [hT,targetBelow_spec]
    rfl
  obtain ⟨r,⟨hr,hmin⟩,_⟩ := least_in_subset hz (omega_isOrdinal hz)
    (show Subset E T (omega hz) from fun x hx => ((ht x).mp hx).1)
    ⟨m,(ht _).mpr ⟨hm,fun x y h => (hp.bounds _ _ h).2⟩⟩
  obtain ⟨hr,hr'⟩ := (ht _).mp hr
  exact ⟨r,hr,hr',fun i hi ht' => hmin _ ((ht _).mpr
    ⟨omega_transitive hz _ hr _ hi,ht'⟩) hi⟩

theorem fresh_unique {s : M} (h : Fresh E (omega hz) p r) (h' : Fresh E (omega hz) p s) : r = s := by
  rcases (omega_isOrdinal hz).2.2 _ h.1 _ h'.1 with he|he|he
  · exact (h'.2.2 _ he h.2.1).elim
  · exact he
  · exact (h.2.2 _ he h'.2.1).elim

def Expanded (E : M → M → Prop) (I w p n q : M) : Prop :=
  ∃ r, Fresh E w p r ∧ IsRelation E q I I ∧
    ∀ x y, Rel E q x y ↔ E x I ∧ E y I ∧ (Rel E p x y ∨ Placement E p n r x y)

theorem expanded_unique {q t : M} (hq : Expanded E I (omega hz) p n q)
    (ht : Expanded E I (omega hz) p n t) : q = t := by
  obtain ⟨r,hr,hq,hq'⟩ := hq
  obtain ⟨s,hs,ht,ht'⟩ := ht
  have h := fresh_unique hr hs
  subst s
  exact graph_ext hz hq ht (fun x y => (hq' x y).trans (ht' x y).symm)

theorem neighbors_finiteZF (K : GraphContext hz I C H f)
    (hp : BoundedMatch E I A B p m) (hA : Enumerated E (omega hz) A)
    {x : M} (hx : E x I) (hnew : ¬ Dom E p x) :
    ∃ S, IsInternallyFinite E S (omega hz) ∧ ImageNeighbors E p x S := by
  obtain ⟨i,V,P,b,F,k,_,_,_,hv,_,_,hF,_⟩ := vertex_readout hz K.readout K.vertices hx
  let U := binaryUnion hz F A
  let φ : Formula 3 := (adjAt 1 0).and (domAt 2 0)
  obtain ⟨Y,hY⟩ := hz.separation 2 φ (extend x (extend p Fin.elim0)) U
  have hYspec y : E y Y ↔ Adj E x y ∧ Dom E p y := by
    rw [hY,realize_and,realize_adjAt,realize_domAt]
    change (E y U ∧ Adj E x y ∧ Dom E p y) ↔ _
    refine ⟨And.right,fun ⟨ha,hd⟩ => ⟨?_,ha,hd⟩⟩
    rcases ha with h|h
    · apply (mem_binaryUnion hz _ _ _).mpr
      refine Or.inr ?_
      by_contra hn
      obtain ⟨z,hz'⟩ := hd
      exact hnew (hp.source_closed y z hz' hn x h)
    · exact (mem_binaryUnion hz _ _ _).mpr (Or.inl ((parent_record hz hv).mp h))
  have hyU : Subset E Y U := fun y hy => ((hY y).mp hy).1
  have hyfin := enumerated_sub hz (enumerated_union hz (of_finite hz hF) hA) hyU
  obtain ⟨S,hS,hSspec⟩ := enumerated_image hz hyfin ⟨hp.typed,hp.functional⟩
    (fun y hy => ((hYspec y).mp hy).2)
  refine ⟨S,finite_enumerated hz hS,fun z => (hSspec z).trans ?_⟩
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨y,h,((hYspec y).mp hy).1⟩
  · rintro ⟨y,h,ha⟩
    exact ⟨y,(hYspec y).mpr ⟨ha,z,h⟩,h⟩

theorem placement_existsZF (K : GraphContext hz I C H f)
    (hp : BoundedMatch E I A B p m) (hA : Enumerated E (omega hz) A)
    (hr : E r (omega hz)) (hbelow : TargetBelow E p r) {x : M}
    (hx : E x I) (hs : StageOf E x n) (hnew : ¬ Dom E p x) :
    ∃ y, E y I ∧ Placement E p n r x y := by
  obtain ⟨i,V,P,b,F,k,_,_,_,hv,hb,hk,_,_⟩ := vertex_readout hz K.readout K.vertices hx
  have ein := stage_unique hz ⟨b,F,k,hv⟩ hs
  subst i
  obtain ⟨S,hSf,hS⟩ := neighbors_finiteZF K hp hA hx hnew
  let y := vertex hz r b S k
  refine ⟨y,?_,hnew,b,F,k,S,hv,(vertex_eq hz _ _ _ _ _).mpr rfl,hS⟩
  apply vertex_pattern hz K.readout K.vertices K.stages hr hb hk hSf
  intro z hz'
  obtain ⟨u,huz,hxu⟩ := (hS z).mp hz'
  obtain ⟨hu,hzI⟩ := rel_typed hz hp.typed huz
  obtain ⟨j,W,Q,c,T,l,hjW,_,hzW,hzv,_,_,_,_⟩ := vertex_readout hz K.readout K.vertices hzI
  have hjr := (below_iff hz ⟨c,T,l,hzv⟩).mp
    (hbelow _ _ huz)
  have huc := (hp.colors u z c huz).mpr ⟨j,T,l,hzv⟩
  exact ⟨j,W,c,T,l,hjr,hjW,hzW,hzv,compatible_of_adj K hx hu ⟨n,F,k,hv⟩ huc hxu⟩

theorem placement_adj_oldZF (K : GraphContext hz I C H f)
    (hp : BoundedMatch E I A B p m) (hbelow : TargetBelow E p r)
    {x y u v : M} (hxy : Placement E p n r x y) (huv : Rel E p u v) :
    Adj E y v ↔ Adj E x u := by
  obtain ⟨_,b,F,k,S,_,hy,hS⟩ := hxy
  obtain ⟨_,hv⟩ := rel_typed hz hp.typed huv
  obtain ⟨i,_,_,c,T,l,_,_,_,hvv,_,_,_,_⟩ := vertex_readout hz K.readout K.vertices hv
  have hs : StageOf E v i := ⟨c,T,l,hvv⟩
  have hir := (below_iff hz hs).mp
    (hbelow _ _ huv)
  have hi := stage_in_omega K hv hs
  rw [adj_symm,adj_earlier K hv hs ⟨b,S,k,hy⟩ (natural_isOrdinal hz hi) hir,parent_record hz hy,hS]
  constructor
  · rintro ⟨z,hz',ha⟩
    have e := hp.injective z u v hz' huv
    exact e ▸ ha
  · exact fun ha => ⟨u,huv,ha⟩

theorem expand_source (K : GraphContext hz I C H f)
    (hp : BoundedMatch E I A B p m) (hA : Enumerated E (omega hz) A)
    (hm : E m (omega hz)) (hn : E n (omega hz))
    (hcover : SourceCover E I p n) :
    ∃ q b, E b (omega hz) ∧ Expanded E I (omega hz) p n q ∧
      BoundedMatch E I A B q b ∧ Subset E p q ∧
      SourceCover E I q (succ hz n) := by
  obtain ⟨r,hfresh⟩ := fresh_exists hp hm
  have hr := hfresh.1
  have hbelow := hfresh.2.1
  obtain ⟨a,ha,hna,hma⟩ := fresh_stage hz hn hm
  obtain ⟨b,hb,hab,hrb⟩ := fresh_stage hz ha hr
  have hbo := natural_isOrdinal hz hb
  have hnb := hbo.1 _ hab _ hna
  have hmb := hbo.1 _ hab _ hma
  let q := graph hz extensionFormula (extend p (extend n (extend r Fin.elim0))) I I
  have hq x y : Rel E q x y ↔ E x I ∧ E y I ∧ (Rel E p x y ∨ Placement E p n r x y) := by
    rw [show q = graph hz extensionFormula (extend p (extend n (extend r Fin.elim0))) I I from rfl,rel_graph hz,realize_extension]
    rfl
  have incl x y (h : Rel E p x y) : Rel E q x y := by
    obtain ⟨hx,hy⟩ := rel_typed hz hp.typed h
    exact (hq x y).mpr ⟨hx,hy,Or.inl h⟩
  have hnewBounds {x y} (h : Placement E p n r x y) : StageOf E x n ∧ StageOf E y r := by
    obtain ⟨_,b,F,k,S,hx,hy,_⟩ := h
    exact ⟨⟨b,F,k,hx⟩,b,S,k,hy⟩
  have hnotOld {x y z} (h₁ : Rel E p x z) (h₂ : Placement E p n r y z) : False := by
    exact not_mem_self hz r ((below_iff hz (hnewBounds h₂).2).mp (hbelow _ _ h₁))
  refine ⟨q,b,hb,⟨r,hfresh,graph_relation hz _ _ _ _,hq⟩,⟨⟨graph_relation hz _ _ _ _,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,
    subset_of_rel hz hp.typed incl,?_⟩
  · intro x y z hxy hxz
    rcases (hq x y).mp hxy with ⟨_,_,hxy|hxy⟩ <;>
      rcases (hq x z).mp hxz with ⟨_,_,hxz|hxz⟩
    · exact hp.functional x y z hxy hxz
    · exact (hxz.1 ⟨y,hxy⟩).elim
    · exact (hxy.1 ⟨z,hxz⟩).elim
    · exact placement_functional hz hxy hxz
  · intro x y z hxz hyz
    rcases (hq x z).mp hxz with ⟨hx,_,hxz|hxz⟩ <;>
      rcases (hq y z).mp hyz with ⟨hy,_,hyz|hyz⟩
    · exact hp.injective x y z hxz hyz
    · exact (hnotOld hxz hyz).elim
    · exact (hnotOld hyz hxz).elim
    · exact placement_left_unique K hp hcover hx hy hxz hyz
  · intro x y c h
    rcases (hq x y).mp h with ⟨_,_,h|h⟩
    · exact hp.colors _ _ _ h
    · obtain ⟨_,b,F,k,S,hx,hy,_⟩ := h
      exact ⟨fun c' => (color_unique hz ⟨n,F,k,hx⟩ c') ▸ ⟨r,S,k,hy⟩,
        fun c' => (color_unique hz ⟨r,S,k,hy⟩ c') ▸ ⟨n,F,k,hx⟩⟩
  · intro x y u v hxy huv
    rcases (hq x y).mp hxy with ⟨hx,hy,hxy|hxy⟩ <;>
      rcases (hq u v).mp huv with ⟨hu,hv,huv|huv⟩
    · exact hp.edges _ _ _ _ hxy huv
    · exact adj_symm.trans ((placement_adj_oldZF K hp hbelow huv hxy).symm.trans adj_symm)
    · exact (placement_adj_oldZF K hp hbelow hxy huv).symm
    · exact iff_of_false (not_adj_same K hx hu (hnewBounds hxy).1 (hnewBounds huv).1)
        (not_adj_same K hy hv (hnewBounds hxy).2 (hnewBounds huv).2)
  · intro x y h
    rcases (hq x y).mp h with ⟨_,_,h|h⟩
    · exact ⟨below_mono hbo hmb (hp.bounds _ _ h).1,
        below_mono hbo hmb (hp.bounds _ _ h).2⟩
    · exact ⟨(below_iff hz (hnewBounds h).1).mpr hnb,(below_iff hz (hnewBounds h).2).mpr hrb⟩
  · intro x hx
    obtain ⟨y,h⟩ := hp.source_initial x hx
    exact ⟨y,incl _ _ h⟩
  · intro y hy
    obtain ⟨x,h⟩ := hp.target_initial y hy
    exact ⟨x,incl _ _ h⟩
  · intro x y h hx z hz'
    rcases (hq x y).mp h with ⟨hxI,_,h|h⟩
    · obtain ⟨u,hu⟩ := hp.source_closed x y h hx z hz'
      exact ⟨u,incl _ _ hu⟩
    · obtain ⟨u,hu⟩ := hcover z (parent_in_vertices K hxI hz') (below_parent K hxI (hnewBounds h).1 hz')
      exact ⟨u,incl _ _ hu⟩
  · intro x y h hy z hz'
    rcases (hq x y).mp h with ⟨_,_,h|h⟩
    · obtain ⟨u,hu⟩ := hp.target_closed x y h hy z hz'
      exact ⟨u,incl _ _ hu⟩
    · obtain ⟨_,b,F,k,S,_,hy',hS⟩ := h
      obtain ⟨u,hu,_⟩ := (hS z).mp ((parent_record hz hy').mp hz')
      exact ⟨u,incl _ _ hu⟩
  · intro x hx hl
    obtain ⟨i,hi,hs⟩ := hl
    rcases (mem_succ hz _ _).mp hi with hin|ein
    · obtain ⟨y,hy⟩ := hcover x hx ⟨i,hin,hs⟩
      exact ⟨y,incl _ _ hy⟩
    · subst i
      by_cases h : Dom E p x
      · obtain ⟨y,hy⟩ := h
        exact ⟨y,incl _ _ hy⟩
      · obtain ⟨y,hy,hy'⟩ := placement_existsZF K hp hA hr hbelow hx hs h
        exact ⟨y,(hq x y).mpr ⟨hx,hy,Or.inr hy'⟩⟩

end Berkeley.WGraph
