import Boffa.InternalGraphAutomorphisms

/-! The ground vertex domains and distinguishing neighbors used by the
manuscript's tuple-to-subset injection. The domain formula also applies to
the copied vertex set, since it uses only the color graph. -/
namespace Boffa.InternalGraphNeighborhoods

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalVertexStage
  InternalStageMatching InternalFiniteSets InternalColors InternalColorBounds
  InternalOmegaSquared InternalUnboundedFunctions InternalSetRanks InternalCumulativeHierarchy InternalOrderTypes
  InternalSequenceOrder SequenceCompactness

universe u
variable {M : Type u} {E : M → M → Prop}
variable {hz : ZFModel E} {I C H f u t x y z T : M}

def Indexed (E : M → M → Prop) (T x s : M) : Prop :=
  ∃ c d, Rel E T x c ∧ IsOrderedPair E c s d

def InDomain (E : M → M → Prop) (T x u : M) : Prop :=
  ∃ s, Indexed E T x s ∧ PointwiseLE E s u

def indexedAt {n} (T x s : Fin n) : Formula n :=
  ((relAt T.succ.succ x.succ.succ 1).and (orderedPairAt 1 s.succ.succ 0)).exists_.exists_

theorem realize_indexedAt {n} (T x s : Fin n) (e : Fin n → M) :
    Realize E (indexedAt T x s) e ↔ Indexed E (e T) (e x) (e s) := by
  simp only [indexedAt,realize_exists,realize_and,realize_relAt,realize_orderedPairAt,Indexed]
  rfl

def inDomainAt {n} (T x u : Fin n) : Formula n :=
  ((indexedAt T.succ x.succ 0).and (pointwiseFormula.rename (binaryVars 0 u.succ))).exists_

theorem realize_inDomainAt {n} (T x u : Fin n) (e : Fin n → M) :
    Realize E (inDomainAt T x u) e ↔ InDomain E (e T) (e x) (e u) := by
  simp only [inDomainAt,realize_exists,realize_and,realize_indexedAt,realize_rename,realize_pointwise,
    InDomain]
  rfl

noncomputable def vertexDomain (hz : ZFModel E) (I T u : M) : M :=
  Classical.choose (hz.separation 2 (inDomainAt 1 0 2) (extend T (extend u Fin.elim0)) I)

theorem mem_vertexDomain (hz : ZFModel E) (I T u x : M) :
    E x (vertexDomain hz I T u) ↔ E x I ∧ InDomain E T x u := by
  have h := Classical.choose_spec
    (hz.separation 2 (inDomainAt 1 0 2) (extend T (extend u Fin.elim0)) I) x
  exact h.trans (and_congr_right (fun _ => realize_inDomainAt 1 0 2 _))

theorem domain_subset_tail (hz : ZFModel E) (hu : IsFunction E u (omega hz) (omega hz))
    (htu : IsFunction E t (omega hz) (omega hz)) (hi : Increasing E u) (ht : Tail E hz u t)
    (hT : ∀ x s, Indexed E T x s → IsFunction E s (omega hz) (omega hz)) :
    Subset E (vertexDomain hz I T u) (vertexDomain hz I T t) := by
  intro z hz'
  obtain ⟨hzI,s,hs,hsu⟩ := (mem_vertexDomain hz I T u z).mp hz'
  exact (mem_vertexDomain hz I T t z).mpr
    ⟨hzI,s,hs,pointwise_trans hz (hT z s hs) hu htu hsu (below_tail hz hu ht hi)⟩

theorem finite_singleton (hz : ZFModel E) (x : M) :
    IsInternallyFinite E (singleton hz x) (omega hz) := by
  let a := empty hz
  let n := succ hz a
  let F := singleton hz x
  let phi : Formula 3 := Formula.equal 1 2
  let env : Fin 1 → M := fun _ => x
  let p := graph hz phi env n F
  have hr (i y : M) : Rel E p i y ↔ i = a ∧ y = x := by
    rw [rel_graph hz]
    change (E i n ∧ E y F ∧ y = x) ↔ _
    rw [mem_succ hz,mem_singleton hz]
    simp only [a,mem_empty, false_or, and_self]
  have hrel : IsRelation E p n F := graph_relation hz _ _ _ _
  refine ⟨n,succ_mem_omega hz (empty_mem_omega hz),p,⟨⟨⟨hrel,?_⟩,?_⟩,?_⟩,?_⟩
  · exact fun i y z hy hz' => ((hr i y).mp hy).2.trans ((hr i z).mp hz').2.symm
  · intro i hi
    have hi' : i = a := ((mem_succ hz i a).mp hi).resolve_left (mem_empty hz i)
    exact ⟨x,(hr i x).mpr ⟨hi',rfl⟩⟩
  · exact fun i j y hi hj => ((hr i y).mp hi).1.trans ((hr j y).mp hj).1.symm
  · exact fun y hy => ⟨a,(hr a y).mpr ⟨rfl,(mem_singleton hz y x).mp hy⟩⟩

theorem singleton_pattern (K : GraphContext hz I C H f) (hy : E y I) (hz' : E z I)
    {c d : M} (hc : E c C) (hd : ColorOf E y d) (hcd : Rel E H c d) :
    ∃ x, E x I ∧ ColorOf E x c ∧ Adj E x y ∧ (z ≠ y → ¬ Adj E x z) := by
  obtain ⟨i,V,_,d',F,k,hiV,_,hyV,hy',_,_,_,_⟩ := vertex_readout hz K.readout K.vertices hy
  obtain ⟨j,_,_,b,G,l,hjV,_,_,hzv,_,_,_,_⟩ := vertex_readout hz K.readout K.vertices hz'
  obtain ⟨r,hr,hir,hjr⟩ := fresh_stage hz (functionOn_typed hz K.stages hiV)
    (functionOn_typed hz K.stages hjV)
  have e := color_unique hz ⟨i,F,k,hy'⟩ hd
  subst d'
  let v := vertex hz r c (singleton hz y) (empty hz)
  have hv : Vertex E v r c (singleton hz y) (empty hz) := (vertex_eq hz _ _ _ _ _).mpr rfl
  have hvI : E v I := vertex_pattern hz K.readout K.vertices K.stages hr hc (empty_mem_omega hz)
    (finite_singleton hz y) (by
      intro a ha
      have ea := (mem_singleton hz a y).mp ha
      subst a
      exact ⟨i,V,d,F,k,hir,hiV,hyV,hy',hcd⟩)
  refine ⟨v,hvI,⟨r,singleton hz y,empty hz,hv⟩,Or.inr ((parent_record hz hv).mpr
    ((mem_singleton hz y y).mpr rfl)),?_⟩
  intro hne hed
  have hpar := (adj_earlier K hz' ⟨b,G,l,hzv⟩ ⟨c,singleton hz y,empty hz,hv⟩
    (natural_isOrdinal hz (functionOn_typed hz K.stages hjV)) hjr).mp
    (adj_symm.mp hed)
  exact hne ((mem_singleton hz z y).mp ((parent_record hz hv).mp hpar))

theorem empty_payload (hz : ZFModel E) {g s : M}
    (hg : IsOrderIso E g (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz)) (omegaSquared hz))
    (hs : IsFunction E s (omega hz) (omega hz)) (hi : Increasing E s) :
    E (orderedPair hz s (empty hz)) (colors hz g) := by
  obtain ⟨n,hn⟩ := hs.2 (empty hz) (empty_mem_omega hz)
  have hn' := (rel_typed hz hs.1.1 hn).2
  obtain ⟨α,hα,_⟩ := exists_unique_cut hz hg hn'
  have hl := cut_limit hz hg hn' hα
  obtain ⟨V,hV,_⟩ := exists_unique_level hz hl.1
  have he : E (empty hz) α := by
    rcases ordinal_subset_initial hz (isOrdinal_empty hz) hl.1
      (fun x hx => False.elim (mem_empty hz x hx)) with h | h
    · exact False.elim (hl.2.1 (fun x hx => mem_empty hz x (h.symm ▸ hx)))
    · exact h
  exact (mem_colors hz hg _).mpr ⟨s,empty hz,n,α,V,(isOrderedPair_iff hz _ _ _).mpr rfl,
    hs,hi,hn,hα,hV,isLevel_contains_index hz hV _ he⟩

theorem index_readout (hz : ZFModel E) {g : M}
    (hg : IsOrderIso E g (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz)) (omegaSquared hz))
    {v s : M} (hv : Indexed E (colorGraph hz I (colors hz g)) v s) :
    IsFunction E s (omega hz) (omega hz) ∧ Increasing E s := by
  obtain ⟨c,d,hc,hcd⟩ := hv
  have hc' := ((rel_colorGraph hz I (colors hz g) v c).mp hc).2.1
  obtain ⟨s',d',_,_,_,hp,hs,hi,_,_,_,_⟩ := (mem_colors hz hg c).mp hc'
  have eq := ((isOrderedPair_iff hz _ _ _).mp hcd).symm.trans
    ((isOrderedPair_iff hz _ _ _).mp hp)
  have e := ((orderedPair_eq_iff hz s d s' d').mp eq).1
  exact ⟨e.symm ▸ hs,e.symm ▸ hi⟩

theorem index_exists (K : GraphContext hz I C H f) {g : M}
    (hg : IsOrderIso E g (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz)) (omegaSquared hz))
    (hC : C = colors hz g) (hx : E x I) : ∃ s, Indexed E (colorGraph hz I C) x s := by
  obtain ⟨i,_,_,c,F,k,_,_,_,hv,hc,_,_,_⟩ := vertex_readout hz K.readout K.vertices hx
  rw [hC] at hc
  obtain ⟨s,d,_,_,_,hp,_,_,_,_,_,_⟩ := (mem_colors hz hg c).mp hc
  exact ⟨s,c,d,(rel_colorGraph hz I C x c).mpr ⟨hx,hC.symm ▸ hc,i,F,k,hv⟩,hp⟩

/-- The neighbors used to recover a tuple entry can be chosen to omit
any specified different vertex. All witnesses are internal vertices. -/
theorem distinguishes_in_domain {g : M}
    (hg : IsOrderIso E g (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz)) (omegaSquared hz))
    (K : GraphContext hz I (colors hz g) (compatibility hz (colors hz g)) f)
    (hu : IsFunction E u (omega hz) (omega hz)) (hui : Increasing E u)
    (ht : IsFunction E t (omega hz) (omega hz)) (hut : Tail E hz u t)
    (hy : E y (vertexDomain hz I (colorGraph hz I (colors hz g)) t)) (hz' : E z I) :
    ∃ x, E x (vertexDomain hz I (colorGraph hz I (colors hz g)) u) ∧
      Rel E (edgeGraph hz I) x y ∧ (z ≠ y → ¬ Rel E (edgeGraph hz I) x z) := by
  obtain ⟨hyI,v,hv,hvt⟩ := (mem_vertexDomain hz _ _ _ _).mp hy
  obtain ⟨hv',hvi⟩ := index_readout hz hg hv
  obtain ⟨tv,htv,hvtail⟩ := exists_tail hz hv'
  obtain ⟨s,ts,hs,hts,hsi,hstail,hsu,hstv,hvts⟩ :=
    (neighbor_index_iff hz hu hv' hui hvi ht hut hvtail).mp hvt
  obtain ⟨d,b,hd,hpair⟩ := hv
  obtain ⟨_,hdC,hdy⟩ := (rel_colorGraph hz _ _ _ _).mp hd
  let c := orderedPair hz s (empty hz)
  have hc := empty_payload hz hg hs hsi
  have hpair' : IsOrderedPair E c s (empty hz) := (isOrderedPair_iff hz _ _ _).mpr rfl
  have hcd := (rel_compatibility hz _ _ _).mpr
    ⟨hc,hdC,s,empty hz,v,b,hpair',hpair,ts,tv,hs,hv',hts,htv,hsi,hvi,hstail,hvtail,hstv,hvts⟩
  obtain ⟨x,hxI,hxc,hxy,hxz⟩ := singleton_pattern K hyI hz' hc hdy hcd
  have hxc' := (rel_colorGraph hz _ _ _ _).mpr ⟨hxI,hc,hxc⟩
  exact ⟨x,(mem_vertexDomain hz _ _ _ _).mpr ⟨hxI,s,⟨c,empty hz,hxc',hpair'⟩,hsu⟩,
    (rel_edgeGraph hz _ _ _).mpr ⟨hxI,hyI,hxy⟩,
    fun hne he => hxz hne ((rel_edgeGraph hz _ _ _).mp he).2.2⟩

/-- A vertex with a neighbor in the source domain belongs to the tail domain. -/
theorem in_tail_of_neighbor {g : M}
    (hg : IsOrderIso E g (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz)) (omegaSquared hz))
    (K : GraphContext hz I (colors hz g) (compatibility hz (colors hz g)) f)
    (hu : IsFunction E u (omega hz) (omega hz)) (hui : Increasing E u)
    (ht : IsFunction E t (omega hz) (omega hz)) (hut : Tail E hz u t)
    (hx : E x (vertexDomain hz I (colorGraph hz I (colors hz g)) u))
    (hxy : Rel E (edgeGraph hz I) x y) :
    E y (vertexDomain hz I (colorGraph hz I (colors hz g)) t) := by
  obtain ⟨hxI,hyI,hedge⟩ := (rel_edgeGraph hz _ _ _).mp hxy
  obtain ⟨_,s,hs,hsu⟩ := (mem_vertexDomain hz _ _ _ _).mp hx
  obtain ⟨v,hv⟩ := index_exists K hg rfl hyI
  obtain ⟨hv',hvi⟩ := index_readout hz hg hv
  obtain ⟨c,a,hc,hpair⟩ := hs
  obtain ⟨d,b,hd,hpair'⟩ := hv
  have hcc := ((rel_colorGraph hz _ _ _ _).mp hc).2.2
  have hdd := ((rel_colorGraph hz _ _ _ _).mp hd).2.2
  have hcomp := ((rel_compatibility hz _ _ _).mp (compatible_of_adj K hxI hyI hcc hdd hedge)).2.2
  obtain ⟨s',a',v',b',hp,hp',ts,tv,hs',_,hts,_,hsi,_,hst,hvt,hstv,hvts⟩ := hcomp
  have es := ((orderedPair_eq_iff hz s a s' a').mp
    (((isOrderedPair_iff hz _ _ _).mp hpair).symm.trans ((isOrderedPair_iff hz _ _ _).mp hp))).1
  have ev := ((orderedPair_eq_iff hz v b v' b').mp
    (((isOrderedPair_iff hz _ _ _).mp hpair').symm.trans ((isOrderedPair_iff hz _ _ _).mp hp'))).1
  subst s' v'
  have hle := (neighbor_index_iff hz hu hv' hui hvi ht hut hvt).mpr
    ⟨s,ts,hs',hts,hsi,hst,hsu,hstv,hvts⟩
  exact (mem_vertexDomain hz _ _ _ _).mpr ⟨hyI,v,⟨d,b,hd,hpair'⟩,hle⟩

theorem every_color_occurs (K : GraphContext hz I C H f) {c : M} (hc : E c C) :
    ∃ x, Rel E (colorGraph hz I C) x c := by
  let a := empty hz
  have ha : E a (omega hz) := empty_mem_omega hz
  have hempty : IsInternallyFinite E a (omega hz) := by
    refine ⟨a,ha,a,⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩⟩
    · exact fun z hz' => False.elim (mem_empty hz z hz')
    · rintro _ _ _ ⟨z,_,hz'⟩
      exact False.elim (mem_empty hz z hz')
    · exact fun x hx => False.elim (mem_empty hz x hx)
    · rintro _ _ _ ⟨z,_,hz'⟩
      exact False.elim (mem_empty hz z hz')
    · exact fun x hx => False.elim (mem_empty hz x hx)
  let x := vertex hz a c a a
  have hx := vertex_pattern hz K.readout K.vertices K.stages ha hc ha hempty
    (fun x hx => False.elim (mem_empty hz x hx))
  exact ⟨x,(rel_colorGraph hz _ _ _ _).mpr
    ⟨hx,hc,a,a,a,(vertex_eq hz _ _ _ _ _).mpr rfl⟩⟩

theorem canonical_graph (hz : ZFModel E) {I R T C : M} (data : GraphData E I R T C) :
    ∃ g f, IsOrderIso E g (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz))
        (omegaSquared hz) ∧ C = colors hz g ∧ R = edgeGraph hz I ∧ T = colorGraph hz I C ∧
      GraphContext hz I C (compatibility hz C) f := by
  obtain ⟨w,H,f,hw,hC,hH,hrec,hI,hR,hT⟩ := data
  obtain ⟨_,g,hg⟩ := isOmegaSquared_omegaSquared hz
  have hw' := (omegaSet_iff_eq hz w).mp hw
  have hH' : H = compatibility hz C := (graphOf_eq hz _ _ _ _).mp hH
  subst w H
  exact ⟨g,f,hg,(colorSet_spec hz hg C).mp hC,(graphOf_eq hz _ _ _ _).mp hR,
    (graphOf_eq hz _ _ _ _).mp hT,⟨hrec.1,stages_witness hz hrec,hI,compatibility_symmetric hz C⟩⟩

end Boffa.InternalGraphNeighborhoods
