import Boffa.BerkeleyWGraphBase

/-! Coordinate order and the distinguishing neighbors in §4. -/
namespace Berkeley.WGraph
open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOmega InternalOrdinals InternalCardinals InternalWellOrdering
  InternalCumulativeHierarchy InternalSequenceOrder SequenceCompactness
  InternalStageMatching InternalVertexStage InternalFiniteSets InternalGraphNeighborhoods

variable {M : Type} {E : M → M → Prop} (hz : ZFModel E)


variable {δ : M}
local notation "w" => omega hz

theorem exists_tail {u : M} (hu : IsFunction E u w δ) :
    ∃ t, IsFunction E t w δ ∧ Tail E hz u t := by
  let p : Formula 3 := tailValue
  let a : Fin 1 → M := fun _ => u
  refine ⟨graph hz p a w δ,?_ ,?_⟩
  · apply graph_function hz
    · intro i x y _ _ _ hx hy
      exact hu.1.2 _ _ _ ((tailValue_spec hz u i x).mp hx) ((tailValue_spec hz u i y).mp hy)
    · intro i hi
      obtain ⟨y,hy⟩ := hu.2 _ (succ_mem_omega hz hi)
      exact ⟨y,(rel_typed hz hu.1.1 hy).2,(tailValue_spec hz u i y).mpr hy⟩
  · intro i y hi
    rw [rel_graph hz,tailValue_spec hz]
    exact ⟨fun h => h.2.2,fun h => ⟨hi,(rel_typed hz hu.1.1 h).2,h⟩⟩

theorem tail_increasing {u t : M} (ht : IsFunction E t w δ)
    (h : Tail E hz u t) (hu : Increasing E u) : Increasing E t := by
  intro i j x y hx hy hij
  have hi := (rel_typed hz ht.1.1 hx).1
  have hj := (rel_typed hz ht.1.1 hy).1
  exact hu _ _ _ _ ((h i x hi).mp hx) ((h j y hj).mp hy) (succ_lt_succ hz hj hij)

theorem below_tail {u t : M} (hu : IsFunction E u w δ)
    (h : Tail E hz u t) (hi : Increasing E u) : PointwiseLE E u t := by
  intro i x y hx hy
  exact Or.inr (hi _ _ _ _ hx ((h i y (rel_typed hz hu.1.1 hx).1).mp hy)
    ((mem_succ hz _ _).mpr (Or.inr rfl)))

variable (ho : IsOrdinal E δ)
include ho in
theorem exists_min {u v : M} (hu : IsFunction E u w δ) (hv : IsFunction E v w δ) :
    ∃ m, IsFunction E m w δ ∧ ∀ i z, Rel E m i z ↔ E i w ∧ E z δ ∧ MinAt E u v i z := by
  let a := extend u (extend v Fin.elim0)
  have spec i z : Realize E minFormula (extend i (extend z a)) ↔ MinAt E u v i z := min_spec _
  refine ⟨graph hz minFormula a w δ,?_ ,?_⟩
  · apply graph_function hz
    · intro i x y _ _ _ hx hy
      obtain ⟨u₁,v₁,hu₁,hv₁,hm₁⟩ := (spec i x).mp hx
      obtain ⟨u₂,v₂,hu₂,hv₂,hm₂⟩ := (spec i y).mp hy
      have e₁ := hu.1.2 _ _ _ hu₁ hu₂
      have e₂ := hv.1.2 _ _ _ hv₁ hv₂
      subst u₂ v₂
      rcases hm₁ with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases hm₂ with ⟨rfl,h'⟩|⟨rfl,h'⟩
      · rfl
      · exact le_antisymm hz h h' (isOrdinal_of_mem ho (rel_typed hz hv.1.1 hv₁).2)
      · exact le_antisymm hz h h' (isOrdinal_of_mem ho (rel_typed hz hu.1.1 hu₁).2)
      · rfl
    · intro i hi
      obtain ⟨x,hx⟩ := hu.2 i hi
      obtain ⟨y,hy⟩ := hv.2 i hi
      have hxw := (rel_typed hz hu.1.1 hx).2
      have hyw := (rel_typed hz hv.1.1 hy).2
      rcases ordinal_trichotomy hz (isOrdinal_of_mem ho hxw) (isOrdinal_of_mem ho hyw) with h|h|h
      · exact ⟨x,hxw,(spec _ _).mpr ⟨x,y,hx,hy,Or.inl ⟨rfl,Or.inr h⟩⟩⟩
      · exact ⟨x,hxw,(spec _ _).mpr ⟨x,y,hx,hy,Or.inl ⟨rfl,Or.inl h⟩⟩⟩
      · exact ⟨y,hyw,(spec _ _).mpr ⟨x,y,hx,hy,Or.inr ⟨rfl,Or.inr h⟩⟩⟩
  · intro i z
    rw [rel_graph hz,spec]

include ho in
theorem min_increasing {u v m : M} (hu : IsFunction E u w δ) (hv : IsFunction E v w δ)
    (hui : Increasing E u) (hvi : Increasing E v)
    (hm : ∀ i z, Rel E m i z → MinAt E u v i z) : Increasing E m := by
  intro i j x y hx hy hij
  obtain ⟨x₁,x₂,hx₁,hx₂,hx'⟩ := hm i x hx
  obtain ⟨y₁,y₂,hy₁,hy₂,hy'⟩ := hm j y hy
  have h₁ := hui _ _ _ _ hx₁ hy₁ hij
  have h₂ := hvi _ _ _ _ hx₂ hy₂ hij
  have ho₁ := isOrdinal_of_mem ho (rel_typed hz hu.1.1 hy₁).2
  have ho₂ := isOrdinal_of_mem ho (rel_typed hz hv.1.1 hy₂).2
  rcases hx' with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases hy' with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact h₁
  · exact le_lt ho₂ h h₂
  · exact le_lt ho₁ h h₁
  · exact h₂

theorem min_below {u v m : M} (hu : IsFunction E u w δ) (hv : IsFunction E v w δ)
    (hm : ∀ i z, Rel E m i z → MinAt E u v i z) :
    PointwiseLE E m u ∧ PointwiseLE E m v := by
  constructor
  · intro i x y hx hy
    obtain ⟨a,b,ha,_,h⟩ := hm i x hx
    have e : a = y := hu.1.2 _ _ _ ha hy
    subst a
    rcases h with ⟨rfl,_⟩|⟨rfl,h⟩
    · exact Or.inl rfl
    · exact h
  · intro i x y hx hy
    obtain ⟨a,b,_,hb,h⟩ := hm i x hx
    have e : b = y := hv.1.2 _ _ _ hb hy
    subst b
    rcases h with ⟨rfl,h⟩|⟨rfl,_⟩
    · exact h
    · exact Or.inl rfl

include ho in
theorem pointwise_trans {u v t : M}
    (hu : IsFunction E u w δ) (hv : IsFunction E v w δ) (ht : IsFunction E t w δ)
    (h₁ : PointwiseLE E u v) (h₂ : PointwiseLE E v t) : PointwiseLE E u t := by
  intro i x y hx hy
  obtain ⟨z,hz'⟩ := hv.2 _ (rel_typed hz hu.1.1 hx).1
  exact le_trans (h₁ i x z hx hz') (h₂ i z y hz' hy)
    (isOrdinal_of_mem ho (rel_typed hz ht.1.1 hy).2)

theorem tail_mono {u v tu tv : M} (htu : IsFunction E tu w δ)
    (hu : Tail E hz u tu) (hv : Tail E hz v tv) (hle : PointwiseLE E u v) :
    PointwiseLE E tu tv := by
  intro i x y hx hy
  have hi := (rel_typed hz htu.1.1 hx).1
  exact hle _ _ _ ((hu i x hi).mp hx) ((hv i y hi).mp hy)


/- If v ≤ tail u then min(u, tail v) witnesses compatibility below u. -/
include ho in
theorem minimum_compatible {u v t tv : M} (hu : IsFunction E u w δ) (hv : IsFunction E v w δ)
    (hui : Increasing E u) (hvi : Increasing E v)
    (ht : Tail E hz u t) (htv : Tail E hz v tv) (htvf : IsFunction E tv w δ)
    (hvt : PointwiseLE E v t) :
    ∃ m tm, IsFunction E m w δ ∧ IsFunction E tm w δ ∧ Increasing E m ∧
      Tail E hz m tm ∧ PointwiseLE E m u ∧ PointwiseLE E m tv ∧ PointwiseLE E v tm := by
  obtain ⟨m,hm,hm'⟩ := exists_min hz ho hu htvf
  obtain ⟨tm,htm,htm'⟩ := exists_tail hz hm
  have hmin i x hx := ((hm' i x).mp hx).2.2
  obtain ⟨hmu,hmv⟩ := min_below hz hu htvf hmin
  have hti := tail_increasing hz htvf htv hvi
  refine ⟨m,tm,hm,htm,min_increasing hz ho hu htvf hui hti hmin,htm',hmu,hmv,?_⟩
  intro i x y hx hy
  have hi := (rel_typed hz hv.1.1 hx).1
  obtain ⟨a,b,ha,hb,h⟩ := hmin _ _ ((htm' i y hi).mp hy)
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact hvt _ _ _ hx ((ht _ _ hi).mpr ha)
  · obtain ⟨z,hz'⟩ := htvf.2 _ hi
    exact le_trans (below_tail hz hv htv hvi _ _ _ hx hz')
      (Or.inr (hti _ _ _ _ hz' hb ((mem_succ hz _ _).mpr (Or.inr rfl))))
      (isOrdinal_of_mem ho (rel_typed hz htvf.1.1 hb).2)

theorem cut_exists (hδ : IsOrdinal E δ) (ξ : M) : ∃ V, CutLevel hz δ ξ V := by
  obtain ⟨γ,hγ,_⟩ := Ranks.rankCut_exists hz δ ξ (empty hz) hδ
  have hγ' : IsOrdinal E γ := by
    obtain ⟨_,_,ho,_⟩ := hγ
    exact ho
  exact ⟨_,γ,hγ,isLevel_level hz γ hγ'⟩

namespace Data
variable {hz : ZFModel E} {S θ D I C f u t x y z : M} (G : Data hz δ S θ D I C f)
include G

theorem at_exists (hu : E u S) {i : M} (hi : E i (omega hz)) :
    ∃ V, AtLevel hz δ u i V := by
  obtain ⟨ξ,hξ⟩ := ((G.sequences u).mp hu).1.2 _ hi
  obtain ⟨V,hV⟩ := cut_exists hz G.cardinal.1 ξ
  exact ⟨V,ξ,hξ,hV⟩

theorem empty_payload (hu : E u S) : E (orderedPair hz u (empty hz)) C := by
  obtain ⟨V,ξ,hξ,γ,hγ,hV⟩ := G.at_exists hu (succ_mem_omega hz (empty_mem_omega hz))
  have hω := Ranks.omega_mem_rankCut hz G.cardinal G.above hγ
  exact (G.colors _).mpr ⟨u,empty hz,V,(isOrderedPair_iff hz _ _ _).mpr rfl,
    hu,⟨ξ,hξ,γ,hγ,hV⟩,isLevel_contains_index hz hV _
    (hV.1.1 _ hω _ (empty_mem_omega hz))⟩

theorem index_readout {v s : M} (hv : Indexed E (colorGraph hz I C) v s) :
    IsFunction E s (omega hz) δ ∧ Increasing E s := by
  obtain ⟨c,d,hc,hcd⟩ := hv
  have hc' := ((rel_colorGraph hz _ _ _ _).mp hc).2.1
  obtain ⟨s',d',_,hp,hs,_,_⟩ := (G.colors c).mp hc'
  have eq := ((isOrderedPair_iff hz _ _ _).mp hcd).symm.trans
    ((isOrderedPair_iff hz _ _ _).mp hp)
  have e := ((orderedPair_eq_iff hz s d s' d').mp eq).1
  exact (G.sequences s).mp (e.symm ▸ hs)

theorem index_exists (hx : E x I) : ∃ s, Indexed E (colorGraph hz I C) x s := by
  obtain ⟨i,_,_,c,F,k,_,_,_,hv,hc,_,_,_⟩ := vertex_readout hz G.K.readout G.K.vertices hx
  obtain ⟨s,d,_,hp,_,_,_⟩ := (G.colors c).mp hc
  exact ⟨s,c,d,(rel_colorGraph hz I C x c).mpr ⟨hx,hc,i,F,k,hv⟩,hp⟩

theorem domain_subset_tail (hu : E u S) (ht : E t S) (hut : Tail E hz u t) :
    Subset E (vertexDomain hz I (colorGraph hz I C) u) (vertexDomain hz I (colorGraph hz I C) t) := by
  intro z hz'
  obtain ⟨hzI,s,hs,hsu⟩ := (mem_vertexDomain hz _ _ _ z).mp hz'
  obtain ⟨hu',hui⟩ := (G.sequences u).mp hu
  exact (mem_vertexDomain hz _ _ _ z).mpr
    ⟨hzI,s,hs,pointwise_trans hz G.cardinal.1 (G.index_readout hs).1 hu'
      ((G.sequences _).mp ht).1 hsu (below_tail hz hu' hut hui)⟩

theorem distinguishes_in_domain (hu : E u S) (_ht : E t S) (hut : Tail E hz u t)
    (hy : E y (vertexDomain hz I (colorGraph hz I C) t)) (hz' : E z I) :
    ∃ x, E x (vertexDomain hz I (colorGraph hz I C) u) ∧
      Rel E (edgeGraph hz I) x y ∧ (z ≠ y → ¬ Rel E (edgeGraph hz I) x z) := by
  obtain ⟨hyI,v,hv,hvt⟩ := (mem_vertexDomain hz _ _ _ _).mp hy
  obtain ⟨hv',hvi⟩ := G.index_readout hv
  obtain ⟨tv,htv,hvtail⟩ := exists_tail hz hv'
  obtain ⟨s,ts,hs,hts,hsi,hstail,hsu,hstv,hvts⟩ :=
    minimum_compatible hz G.cardinal.1 ((G.sequences _).mp hu).1 hv' ((G.sequences _).mp hu).2 hvi hut hvtail htv hvt
  obtain ⟨d,b,hd,hpair⟩ := hv
  obtain ⟨_,hdC,hdy⟩ := (rel_colorGraph hz _ _ _ _).mp hd
  let c := orderedPair hz s (empty hz)
  have hc := G.empty_payload ((G.sequences s).mpr ⟨hs,hsi⟩)
  have hpair' : IsOrderedPair E c s (empty hz) := (isOrderedPair_iff hz _ _ _).mpr rfl
  have hcd := (rel_compatibilityδ hz _ _ _ _).mpr
    ⟨hc,hdC,s,empty hz,v,b,ts,tv,hpair',hpair,hts,htv,hstail,hvtail,hstv,hvts⟩
  obtain ⟨x,hxI,hxc,hxy,hxz⟩ := singleton_pattern G.K hyI hz' hc hdy hcd
  have hxc' := (rel_colorGraph hz _ _ _ _).mpr ⟨hxI,hc,hxc⟩
  exact ⟨x,(mem_vertexDomain hz _ _ _ _).mpr ⟨hxI,s,⟨c,empty hz,hxc',hpair'⟩,hsu⟩,
    (rel_edgeGraph hz _ _ _).mpr ⟨hxI,hyI,hxy⟩,
    fun hne he => hxz hne ((rel_edgeGraph hz _ _ _).mp he).2.2⟩

/-- A vertex with a neighbor in the source domain belongs to the tail domain. -/
theorem in_tail_of_neighbor (_hu : E u S) (ht : E t S) (hut : Tail E hz u t)
    (hx : E x (vertexDomain hz I (colorGraph hz I C) u))
    (hxy : Rel E (edgeGraph hz I) x y) :
    E y (vertexDomain hz I (colorGraph hz I C) t) := by
  obtain ⟨hxI,hyI,hedge⟩ := (rel_edgeGraph hz _ _ _).mp hxy
  obtain ⟨_,s,hs,hsu⟩ := (mem_vertexDomain hz _ _ _ _).mp hx
  obtain ⟨v,hv⟩ := G.index_exists hyI
  obtain ⟨hv',hvi⟩ := G.index_readout hv
  obtain ⟨c,a,hc,hpair⟩ := hs
  obtain ⟨d,b,hd,hpair'⟩ := hv
  have hcc := ((rel_colorGraph hz _ _ _ _).mp hc).2.2
  have hdd := ((rel_colorGraph hz _ _ _ _).mp hd).2.2
  have hcomp := ((rel_compatibilityδ hz _ _ _ _).mp (compatible_of_adj G.K hxI hyI hcc hdd hedge)).2.2
  obtain ⟨s',a',v',b',ts,tv,hp,hp',hts,_,hst,hvt,hstv,hvts⟩ := hcomp
  have es := ((orderedPair_eq_iff hz s a s' a').mp
    (((isOrderedPair_iff hz _ _ _).mp hpair).symm.trans ((isOrderedPair_iff hz _ _ _).mp hp))).1
  have ev := ((orderedPair_eq_iff hz v b v' b').mp
    (((isOrderedPair_iff hz _ _ _).mp hpair').symm.trans ((isOrderedPair_iff hz _ _ _).mp hp'))).1
  subst s' v'
  have hle := pointwise_trans hz G.cardinal.1 hv' hts ((G.sequences _).mp ht).1 hvts
    (tail_mono hz hts hst hut hsu)
  exact (mem_vertexDomain hz _ _ _ _).mpr ⟨hyI,v,⟨d,b,hd,hpair'⟩,hle⟩

end Data
end Berkeley.WGraph
