import Boffa.InternalStageMatching

/-! A whole construction stage can be placed at one fresh target stage.
The matched-neighbor sets and their images are actual internally finite sets. -/
namespace Boffa.InternalStageMatching

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalOmega InternalOrdinals InternalVertexStage
  InternalChoice InternalFiniteSets InternalFormulaCodes

universe u
variable {M : Type u} {E : M → M → Prop}
variable {hz : ZFModel E} {I C H f A B p m n r : M}

def SourceCover (E : M → M → Prop) (I p n : M) : Prop :=
  ∀ x, E x I → Below E x n → Dom E p x

def TargetCover (E : M → M → Prop) (I p n : M) : Prop :=
  ∀ x, E x I → Below E x n → Ran E p x

def ImageNeighbors (E : M → M → Prop) (p x S : M) : Prop :=
  ∀ z, E z S ↔ ∃ y, Rel E p y z ∧ Adj E x y

def Placement (E : M → M → Prop) (p n m x y : M) : Prop :=
  ¬ Dom E p x ∧ ∃ b F k S, Vertex E x n b F k ∧ Vertex E y m b S k ∧ ImageNeighbors E p x S

def neighborsAt {l} (p x S : Fin l) : Formula l :=
  .all (.iff (.member 0 S.succ)
    (((relAt p.succ.succ 0 1).and (adjAt x.succ.succ 0)).exists_))

theorem realize_neighborsAt {l} (p x S : Fin l) (v : Fin l → M) :
    Realize E (neighborsAt p x S) v ↔ ImageNeighbors E (v p) (v x) (v S) := by
  simp only [neighborsAt,Realize,realize_iff,realize_exists,realize_and,realize_relAt,realize_adjAt,
    ImageNeighbors]
  rfl

def placementFormula : Formula 5 :=
  (domAt 2 0).neg.and
    (((vertexAt 4 7 3 2 1).and ((vertexAt 5 8 3 0 1).and (neighborsAt 6 4 0)))).exists_.exists_.exists_.exists_

theorem realize_placement (v : Fin 5 → M) :
    Realize E placementFormula v ↔ Placement E (v 2) (v 3) (v 4) (v 0) (v 1) := by
  simp only [placementFormula,realize_and,realize_neg,realize_domAt,realize_exists,
    realize_vertexAt,realize_neighborsAt,Placement]
  rfl

theorem parent_record (hz : ZFModel E) {x y n b F k : M} (h : Vertex E x n b F k) :
    ParentOf E y x ↔ E y F := by
  constructor
  · rintro ⟨i,c,G,l,h',hy⟩
    exact (vertex_injective hz h' h).2.2.1 ▸ hy
  · exact fun hy => ⟨n,b,F,k,h,hy⟩

theorem parent_in_vertices (K : GraphContext hz I C H f) {x y : M}
    (hx : E x I) (h : ParentOf E y x) : E y I := by
  obtain ⟨i,V,P,b,F,k,_,hP,_,hv,_,_,_,hpar⟩ := vertex_readout hz K.readout K.vertices hx
  obtain ⟨j,_,W,hjW,hyW⟩ := (hP y).mp (hpar y ((parent_record hz hv).mp h)).1
  exact (K.vertices y).mpr ⟨j,W,hjW,hyW⟩

theorem below_parent (K : GraphContext hz I C H f) {x y n : M}
    (hx : E x I) (hs : StageOf E x n) (h : ParentOf E y x) : Below E y n := by
  have hy := parent_in_vertices K hx h
  obtain ⟨i,_,_,b,F,k,_,_,_,hv,_,_,_,_⟩ := vertex_readout hz K.readout K.vertices hy
  exact ⟨i,parent_lt K hx ⟨b,F,k,hv⟩ hs h,b,F,k,hv⟩

theorem fresh_stage (hz : ZFModel E) {n m : M} (hn : E n (omega hz)) (hm : E m (omega hz)) :
    ∃ r, E r (omega hz) ∧ E n r ∧ E m r := by
  rcases ordinal_trichotomy hz (natural_isOrdinal hz hn) (natural_isOrdinal hz hm) with h|h|h
  · exact ⟨succ hz m,succ_mem_omega hz hm,(mem_succ hz _ _).mpr (Or.inl h),
      (mem_succ hz _ _).mpr (Or.inr rfl)⟩
  · subst m
    exact ⟨succ hz n,succ_mem_omega hz hn,(mem_succ hz _ _).mpr (Or.inr rfl),
      (mem_succ hz _ _).mpr (Or.inr rfl)⟩
  · exact ⟨succ hz n,succ_mem_omega hz hn,(mem_succ hz _ _).mpr (Or.inr rfl),
      (mem_succ hz _ _).mpr (Or.inl h)⟩

theorem below_mono {x m r : M} (hr : IsOrdinal E r) (hm : E m r) (h : Below E x m) :
    Below E x r := by
  obtain ⟨i,hi,hx⟩ := h
  exact ⟨i,hr.1 m hm i hi,hx⟩

theorem neighbors_finite (K : GraphContext hz I C H f) (hc : Choice E)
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
  refine ⟨S,finite_of_enumerated hz hc hS,fun z => (hSspec z).trans ?_⟩
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨y,h,((hYspec y).mp hy).1⟩
  · rintro ⟨y,h,ha⟩
    exact ⟨y,(hYspec y).mpr ⟨ha,z,h⟩,h⟩

theorem placement_exists (K : GraphContext hz I C H f) (hc : Choice E)
    (hp : BoundedMatch E I A B p m) (hA : Enumerated E (omega hz) A)
    (hr : E r (omega hz)) (hmr : E m r) {x : M}
    (hx : E x I) (hs : StageOf E x n) (hnew : ¬ Dom E p x) :
    ∃ y, E y I ∧ Placement E p n r x y := by
  obtain ⟨i,V,P,b,F,k,_,_,_,hv,hb,hk,_,_⟩ := vertex_readout hz K.readout K.vertices hx
  have ein := stage_unique hz ⟨b,F,k,hv⟩ hs
  subst i
  obtain ⟨S,hSf,hS⟩ := neighbors_finite K hc hp hA hx hnew
  let y := vertex hz r b S k
  refine ⟨y,?_,hnew,b,F,k,S,hv,(vertex_eq hz _ _ _ _ _).mpr rfl,hS⟩
  apply vertex_pattern hz K.readout K.vertices K.stages hr hb hk hSf
  intro z hz'
  obtain ⟨u,huz,hxu⟩ := (hS z).mp hz'
  obtain ⟨hu,hzI⟩ := rel_typed hz hp.typed huz
  obtain ⟨j,W,Q,c,T,l,hjW,_,hzW,hzv,_,_,_,_⟩ := vertex_readout hz K.readout K.vertices hzI
  have hjr := (below_iff hz ⟨c,T,l,hzv⟩).mp
    (below_mono (natural_isOrdinal hz hr) hmr (hp.bounds _ _ huz).2)
  have huc := (hp.colors u z c huz).mpr ⟨j,T,l,hzv⟩
  exact ⟨j,W,c,T,l,hjr,hjW,hzW,hzv,compatible_of_adj K hx hu ⟨n,F,k,hv⟩ huc hxu⟩

theorem placement_functional (hz : ZFModel E) {x y z : M}
    (hy : Placement E p n r x y) (hz' : Placement E p n r x z) : y = z := by
  obtain ⟨_,b,F,k,S,hx,hy,hS⟩ := hy
  obtain ⟨_,c,G,l,T,hx',hz',hT⟩ := hz'
  obtain ⟨_,rfl,rfl,rfl⟩ := vertex_injective hz hx hx'
  have e : S = T := hz.extensionality _ _ (fun a => (hS a).trans (hT a).symm)
  subst T
  exact ((vertex_eq hz _ _ _ _ _).mp hy).trans ((vertex_eq hz _ _ _ _ _).mp hz').symm

theorem placement_left_unique (K : GraphContext hz I C H f)
    (hp : BoundedMatch E I A B p m) (hcover : SourceCover E I p n)
    {x y z : M} (hx : E x I) (hy : E y I)
    (hxz : Placement E p n r x z) (hyz : Placement E p n r y z) : x = y := by
  obtain ⟨_,b,F,k,S,hxv,hzv,hS⟩ := hxz
  obtain ⟨_,c,G,l,T,hyv,hzw,hT⟩ := hyz
  obtain ⟨_,rfl,rfl,rfl⟩ := vertex_injective hz hzv hzw
  have sameParents (a d L D : M) (ha : E a I) (hd : E d I)
      (hav : Vertex E a n b L k) (hdv : Vertex E d n b D k)
      (hL : ImageNeighbors E p a S) (hD : ImageNeighbors E p d S) : Subset E L D := by
    intro u hu
    have hpua : ParentOf E u a := (parent_record hz hav).mpr hu
    have huI := parent_in_vertices K ha hpua
    obtain ⟨v,hpv⟩ := hcover u huI (below_parent K ha ⟨b,L,k,hav⟩ hpua)
    obtain ⟨w,hw,hwa⟩ := (hD v).mp ((hL v).mpr ⟨u,hpv,Or.inr hpua⟩)
    have e := hp.injective w u v hw hpv
    subst w
    rcases hwa with h|h
    · obtain ⟨i,_,_,c,T,l,_,_,_,huv,_,_,_,_⟩ := vertex_readout hz K.readout K.vertices huI
      have hin := parent_lt K ha ⟨c,T,l,huv⟩ ⟨b,L,k,hav⟩ hpua
      have hni := parent_lt K huI ⟨b,D,k,hdv⟩ ⟨c,T,l,huv⟩ h
      exact (not_mem_self hz _ ((natural_isOrdinal hz (stage_in_omega K ha ⟨b,L,k,hav⟩)).1
        _ hin _ hni)).elim
    · exact (parent_record hz hdv).mp h
  have e : F = G := hz.extensionality _ _ (fun u =>
    ⟨sameParents x y F G hx hy hxv hyv hS hT u,sameParents y x G F hy hx hyv hxv hT hS u⟩)
  subst G
  exact ((vertex_eq hz _ _ _ _ _).mp hxv).trans ((vertex_eq hz _ _ _ _ _).mp hyv).symm


theorem placement_adj_old (K : GraphContext hz I C H f)
    (hp : BoundedMatch E I A B p m) (hr : E r (omega hz)) (hmr : E m r)
    {x y u v : M} (hxy : Placement E p n r x y) (huv : Rel E p u v) :
    Adj E y v ↔ Adj E x u := by
  obtain ⟨_,b,F,k,S,_,hy,hS⟩ := hxy
  obtain ⟨_,hv⟩ := rel_typed hz hp.typed huv
  obtain ⟨i,_,_,c,T,l,_,_,_,hvv,_,_,_,_⟩ := vertex_readout hz K.readout K.vertices hv
  have hs : StageOf E v i := ⟨c,T,l,hvv⟩
  have hir := (below_iff hz hs).mp
    (below_mono (natural_isOrdinal hz hr) hmr (hp.bounds _ _ huv).2)
  have hi := stage_in_omega K hv hs
  rw [adj_symm,adj_earlier K hv hs ⟨b,S,k,hy⟩ (natural_isOrdinal hz hi) hir,parent_record hz hy,hS]
  constructor
  · rintro ⟨z,hz',ha⟩
    have e := hp.injective z u v hz' huv
    exact e ▸ ha
  · exact fun ha => ⟨u,huv,ha⟩

def extensionFormula : Formula 5 :=
  (relAt 2 0 1).or placementFormula

theorem realize_extension (v : Fin 5 → M) :
    Realize E extensionFormula v ↔ Rel E (v 2) (v 0) (v 1) ∨
      Placement E (v 2) (v 3) (v 4) (v 0) (v 1) := by
  simp only [extensionFormula,realize_or,realize_relAt,realize_placement]

theorem subset_of_rel (hz : ZFModel E) {p q I : M} (hp : IsRelation E p I I)
    (h : ∀ x y, Rel E p x y → Rel E q x y) : Subset E p q := by
  intro a ha
  obtain ⟨x,_,y,_,hp'⟩ := hp a ha
  obtain ⟨b,hb,hbq⟩ := h x y ⟨a,hp',ha⟩
  exact (((isOrderedPair_iff hz _ _ _).mp hb).trans
    ((isOrderedPair_iff hz _ _ _).mp hp').symm) ▸ hbq

theorem rel_of_subset {p q : M} (h : Subset E p q) (x y : M) (hp : Rel E p x y) :
    Rel E q x y := by
  obtain ⟨a,ha,hp⟩ := hp
  exact ⟨a,ha,h a hp⟩

theorem extend_source_at (K : GraphContext hz I C H f) (hc : Choice E)
    (hp : BoundedMatch E I A B p m) (hA : Enumerated E (omega hz) A)
    (hm : E m (omega hz)) (hr : E r (omega hz)) (hnr : E n r) (hmr : E m r)
    (hcover : SourceCover E I p n) :
    ∃ q, BoundedMatch E I A B q (succ hz r) ∧ Subset E p q ∧
      SourceCover E I q (succ hz n) := by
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
    have hrm := (below_iff hz (hnewBounds h₂).2).mp (hp.bounds x z h₁).2
    exact not_mem_self hz m ((natural_isOrdinal hz hm).1 _ hrm _ hmr)
  refine ⟨q,⟨⟨graph_relation hz _ _ _ _,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,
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
    · exact adj_symm.trans ((placement_adj_old K hp hr hmr huv hxy).symm.trans adj_symm)
    · exact (placement_adj_old K hp hr hmr hxy huv).symm
    · exact iff_of_false (not_adj_same K hx hu (hnewBounds hxy).1 (hnewBounds huv).1)
        (not_adj_same K hy hv (hnewBounds hxy).2 (hnewBounds huv).2)
  · intro x y h
    rcases (hq x y).mp h with ⟨_,_,h|h⟩
    · have hm' : E m (succ hz r) := (mem_succ hz _ _).mpr (Or.inl hmr)
      exact ⟨below_mono (isOrdinal_succ hz (natural_isOrdinal hz hr)) hm' (hp.bounds _ _ h).1,
        below_mono (isOrdinal_succ hz (natural_isOrdinal hz hr)) hm' (hp.bounds _ _ h).2⟩
    · exact ⟨(below_iff hz (hnewBounds h).1).mpr ((mem_succ hz _ _).mpr (Or.inl hnr)),
        (below_iff hz (hnewBounds h).2).mpr ((mem_succ hz _ _).mpr (Or.inr rfl))⟩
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
      · obtain ⟨y,hy,hy'⟩ := placement_exists K hc hp hA hr hmr hx hs h
        exact ⟨y,(hq x y).mpr ⟨hx,hy,Or.inr hy'⟩⟩

theorem extend_source (K : GraphContext hz I C H f) (hc : Choice E)
    (hp : BoundedMatch E I A B p m) (hA : Enumerated E (omega hz) A)
    (hm : E m (omega hz)) (hn : E n (omega hz)) (hcover : SourceCover E I p n) :
    ∃ q b, E b (omega hz) ∧ BoundedMatch E I A B q b ∧ Subset E p q ∧
      SourceCover E I q (succ hz n) := by
  obtain ⟨r,hr,hnr,hmr⟩ := fresh_stage hz hn hm
  obtain ⟨q,hq,hsub,hcov⟩ := extend_source_at K hc hp hA hm hr hnr hmr hcover
  exact ⟨q,succ hz r,succ_mem_omega hz hr,hq,hsub,hcov⟩

end Boffa.InternalStageMatching
