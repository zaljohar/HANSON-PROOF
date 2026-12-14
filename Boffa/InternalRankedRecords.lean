import Boffa.InternalGraphRecords

namespace Boffa.InternalRankedRecords

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalVertexStage InternalStageMatching InternalGraphNeighborhoods InternalGraphRecords
  InternalSequenceOrder InternalColors InternalColorBounds InternalCumulativeHierarchy
  InternalFiniteSequences InternalPairClosedHull InternalOmegaSquared InternalOrderTypes

universe u
variable {M : Type u} {E : M → M → Prop}

theorem limit_successor (hz : ZFModel E) {α : M}
    (hα : InternalDefinabilityHierarchy.IsLimit E α) {x : M} (hx : E x α) :
    E (succ hz x) α := by
  have hsub : Subset E (succ hz x) α := by
    intro y hy
    rcases (mem_succ hz y x).mp hy with hy|rfl
    · exact hα.1.1 x hx y hy
    · exact hx
  rcases ordinal_subset_initial hz (isOrdinal_succ hz (isOrdinal_of_mem hα.1 hx)) hα.1 hsub
    with h | h
  · exact False.elim (hα.2.2 ⟨x, (isSuccessor_iff hz _ _).mpr h.symm⟩)
  · exact h

theorem omega_below_cut (hz : ZFModel E) {g n α : M}
    (hg : IsOrderIso E g (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz)) (omegaSquared hz))
    (hn : E n (omega hz)) (hα : BlockCut E hz g n α) : E (omega hz) α := by
  let z := empty hz
  let one := succ hz z
  have hzω : E z (omega hz) := empty_mem_omega hz
  have h₁ω : E one (omega hz) := succ_mem_omega hz hzω
  have hz₁ : E z one := (mem_succ hz z z).mpr (Or.inr rfl)
  have hsn := succ_mem_omega hz hn
  have hssn := succ_mem_omega hz hsn
  obtain ⟨β,hβ⟩ := hg.1.1.2 _ (pair_mem_product hz h₁ω hzω)
  have hβδ := (rel_typed hz hg.1.1.1.1 hβ).2
  have hβo := isOrdinal_of_mem (omegaSquared_isOrdinal hz) hβδ
  have hαo := isOrdinal_of_mem (omegaSquared_isOrdinal hz) (block_mem hz hg hα)
  have h₁lt : E one (succ hz (succ hz n)) := by
    rcases ordinal_trichotomy hz (isOrdinal_empty hz) (natural_isOrdinal hz hn) with h|h|h
    · exact succ_lt_succ hz hsn ((mem_succ hz z n).mpr (Or.inl h))
    · exact (mem_succ hz _ _).mpr (Or.inr (congrArg (succ hz) h))
    · exact False.elim (mem_empty hz n h)
  have hβα := (hg.2.2 _ _ _ _ hβ hα).mp
    ((rel_lexOrder_pair hz h₁ω hzω hssn hzω).mpr (Or.inl h₁lt))
  obtain ⟨a,ha⟩ := hg.1.1.2 _ (pair_mem_product hz hzω hzω)
  have haβ := (hg.2.2 _ _ _ _ ha hβ).mp ((rel_lexOrder_pair hz hzω hzω h₁ω hzω).mpr (Or.inl hz₁))
  have hβstep : ∀ x, E x β → E (succ hz x) β := by
    intro x hx
    obtain ⟨p,hp⟩ := hg.2.1 x ((omegaSquared_isOrdinal hz).1 β hβδ x hx)
    obtain ⟨i,hi,k,hk,rfl⟩ := (mem_product hz p _ _).mp (rel_typed hz hg.1.1.1.1 hp).1
    have hit : E i one := by
      rcases (rel_lexOrder_pair hz hi hk h₁ω hzω).mp ((hg.2.2 _ _ _ _ hp hβ).mpr hx)
        with hit | ⟨_,hkz⟩
      · exact hit
      · exact False.elim (mem_empty hz k hkz)
    have hsk := succ_mem_omega hz hk
    obtain ⟨y,hy⟩ := hg.1.1.2 _ (pair_mem_product hz hi hsk)
    have hxy := (hg.2.2 _ _ _ _ hp hy).mp
      ((rel_lexOrder_pair hz hi hk hi hsk).mpr (Or.inr ⟨rfl,(mem_succ hz k k).mpr (Or.inr rfl)⟩))
    have hyβ := (hg.2.2 _ _ _ _ hy hβ).mp ((rel_lexOrder_pair hz hi hsk h₁ω hzω).mpr (Or.inl hit))
    exact successor_mem_of_two_steps hz hβo hxy hyβ
  have sub := omega_subset_inductive hz ((isInductive_iff hz β).mpr
    ⟨empty_mem_of_nonempty_ordinal hz hβo ⟨a,haβ⟩,hβstep⟩)
  rcases ordinal_subset_initial hz (omega_isOrdinal hz) hβo sub with h|h
  · exact h.symm ▸ hβα
  · exact hαo.1 β hβα (omega hz) h

theorem orderedPair_mem (hz : ZFModel E) {α D x y : M}
    (hD : IsLevel E α D) (hα : InternalDefinabilityHierarchy.IsLimit E α)
    (hx : E x D) (hy : E y D) : E (orderedPair hz x y) D := by
  obtain ⟨p,hp,h⟩ := isLevel_pairClosed hz hD (fun _ => limit_successor hz hα) x y hx hy
  exact ((isOrderedPair_iff hz p x y).mp hp) ▸ h

theorem relation_mem (hz : ZFModel E) {α D p A B : M}
    (hD : IsLevel E α D) (hα : InternalDefinabilityHierarchy.IsLimit E α)
    (hA : E A D) (hB : E B D) (hp : IsRelation E p A B) : E p D := by
  have hs : E (binaryUnion hz A B) D :=
    isLevel_binaryUnion_mem hz hD (fun _ => limit_successor hz hα) hA hB
  have power_mem {s : M} (h : E s D) : E (power hz s) D :=
    isLevel_power_mem hz hD (fun _ => limit_successor hz hα) h
  apply isLevel_downward hz hD (power_mem (power_mem hs))
  intro z hz'
  exact product_subset_power hz A B z ((relation_iff_subset_product hz p A B).mp hp z hz')

theorem domain_color_mem (hz : ZFModel E) {I g T u n α D x c : M}
    (hg : IsOrderIso E g (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz)) (omegaSquared hz))
    (hu : Rel E u (empty hz) n) (hn : E n (omega hz)) (hα : BlockCut E hz g n α)
    (hD : IsLevel E α D) (hT : IsFunction E T I (colors hz g))
    (hx : E x (vertexDomain hz I T u)) (hc : Rel E T x c) : E c D := by
  obtain ⟨_,s,⟨c',p,hc',hpair⟩,hsu⟩ := (mem_vertexDomain hz I T u x).mp hx
  have ec := hT.1.2 x c' c hc' hc
  subst c'
  obtain ⟨s',p',a,β,V,hp,hs,_,ha,hβ,hV,hpayload⟩ :=
    (mem_colors hz hg c).mp (rel_typed hz hT.1.1 hc).2
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz s p s' p').mp
    (((isOrderedPair_iff hz _ _ _).mp hpair).symm.trans ((isOrderedPair_iff hz _ _ _).mp hp))
  have hsω := isLevel_contains_index hz hD _ (omega_below_cut hz hg hn hα)
  have hl := cut_limit hz hg hn hα
  have hSD := relation_mem hz hD hl hsω hsω hs.1.1
  have hPD : E p D := by
    rcases hsu (empty hz) a n ha hu with h|h
    · subst a
      have eq := hg.1.1.1.2 _ _ _ hβ hα
      exact (level_unique hz hV (eq.symm ▸ hD)) ▸ hpayload
    · have hβα := cut_mono hz hg (rel_typed hz hs.1.1 ha).2 hn h hβ hα
      exact isLevel_mono hz hV hD (hl.1.1 β hβα) _ hpayload
  exact ((isOrderedPair_iff hz _ _ _).mp hpair).symm ▸ orderedPair_mem hz hD hl hSD hPD

theorem exists_exactMask (hz : ZFModel E) {k : ℕ} (φ : Formula (k + 2)) (env : Fin k → M)
    (n m : M) (bounds : ∀ i j, Realize E φ (extend i (extend j env)) → E i n ∧ E j m) :
    ∃ P, IsRelation E P n m ∧
      ExactMask E P n (fun i j => Realize E φ (extend i (extend j env))) := by
  let P := graph hz φ env n m
  have hP : IsRelation E P n m := graph_relation hz _ _ _ _
  exact ⟨P,hP,fun z hz' => by
    obtain ⟨i,hi,j,_,hp⟩ := hP z hz'
    exact ⟨i,hi,j,hp⟩,fun i j =>
    ⟨fun h => ((rel_graph hz φ env n m i j).mp h).2.2,
      fun h => (rel_graph hz φ env n m i j).mpr ⟨(bounds i j h).1,(bounds i j h).2,h⟩⟩⟩

theorem exists_ranked_record (hz : ZFModel E) {R T U V a b n m α D : M}
    (hD : IsLevel E α D) (hα : InternalDefinabilityHierarchy.IsLimit E α)
    (hωα : E (omega hz) α)
    (ha : IsFunction E a n U) (hb : IsFunction E b m V)
    (hn : E n (omega hz)) (hm : E m (omega hz))
    (hcolor : ∀ x, E x U → ∃ d, Rel E T x d)
    (hbound : ∀ x d, E x U → Rel E T x d → E d D) (hfunc : IsFunctional E T) :
    ∃ p, E p D ∧ Record hz R T a b p := by
  let params : Fin 2 → M := extend T (extend a Fin.elim0)
  let color : Formula 4 := colorSampleAt 2 3 0 1
  let P := graph hz color params n D
  have hP (i d : M) : Rel E P i d ↔ ColorSample E T a i d := by
    rw [rel_graph hz,realize_colorSampleAt]
    exact ⟨fun h => h.2.2,fun ⟨x,hx,hd⟩ =>
      ⟨(rel_typed hz ha.1.1 hx).1,hbound x d (rel_typed hz ha.1.1 hx).2 hd,x,hx,hd⟩⟩
  have hPf : IsFunction E P n D := by
    refine ⟨⟨graph_relation hz _ _ _ _,?_⟩,?_⟩
    · intro i d d' hd hd'
      obtain ⟨x,hx,hc⟩ := (hP i d).mp hd
      obtain ⟨y,hy,hc'⟩ := (hP i d').mp hd'
      exact hfunc x d d' hc ((ha.1.2 i y x hy hx) ▸ hc')
    · intro i hi
      obtain ⟨x,hx⟩ := ha.2 i hi
      obtain ⟨d,hd⟩ := hcolor x (rel_typed hz ha.1.1 hx).2
      exact ⟨d,(hP i d).mpr ⟨x,hx,hd⟩⟩
  have lemEq (b' m' W : M) (hb' : IsFunction E b' m' W) :
      ∃ p, IsRelation E p n m' ∧ ExactMask E p n (EqualitySample E a b') := by
    obtain ⟨p,hp,h⟩ := exists_exactMask hz (equalitySampleAt 2 3 0 1)
      (extend a (extend b' Fin.elim0)) n m' (by
        intro i j h
        obtain ⟨x,hx,hy⟩ := (realize_equalitySampleAt _ _ _ _ _).mp h
        exact ⟨(rel_typed hz ha.1.1 hx).1,(rel_typed hz hb'.1.1 hy).1⟩)
    exact ⟨p,hp,h.1,fun i j => (h.2 i j).trans (realize_equalitySampleAt _ _ _ _ _)⟩
  have lemEdge (b' m' W : M) (hb' : IsFunction E b' m' W) :
      ∃ p, IsRelation E p n m' ∧ ExactMask E p n (EdgeSample E R a b') := by
    obtain ⟨p,hp,h⟩ := exists_exactMask hz (edgeSampleAt 2 3 4 0 1)
      (extend R (extend a (extend b' Fin.elim0))) n m' (by
        intro i j h
        obtain ⟨x,y,hx,hy,_⟩ := (realize_edgeSampleAt _ _ _ _ _ _).mp h
        exact ⟨(rel_typed hz ha.1.1 hx).1,(rel_typed hz hb'.1.1 hy).1⟩)
    exact ⟨p,hp,h.1,fun i j => (h.2 i j).trans (realize_edgeSampleAt _ _ _ _ _ _)⟩
  obtain ⟨J,hJ,hJ'⟩ := lemEq a n U ha
  obtain ⟨K,hK,hK'⟩ := lemEdge a n U ha
  obtain ⟨L,hL,hL'⟩ := lemEq b m V hb
  obtain ⟨W,hW,hW'⟩ := lemEdge b m V hb
  have hωD : Subset E (omega hz) D := fun x hx => isLevel_contains_index hz hD x (hα.1.1 _ hωα x hx)
  have hl := fun x => @limit_successor M E hz α hα x
  have hPD : E P D := finiteFunction_mem_of_closed hz hωD
    (hωD _ (empty_mem_omega hz)) (fun _ => isLevel_singleton_mem hz hD hl)
    (isLevel_pairClosed hz hD hl) (fun _ _ => isLevel_binaryUnion_mem hz hD hl) hn hPf
  have hnD := hωD _ hn
  have hmD := hωD _ hm
  have hpair {x y : M} := @orderedPair_mem M E hz α D x y hD hα
  have hrel {p A B : M} := @relation_mem M E hz α D p A B hD hα
  have pD : E (pack hz n m P J K L W) D := hpair (hpair hnD hmD)
    (hpair hPD (hpair (hpair (hrel hnD hnD hJ) (hrel hnD hnD hK))
      (hpair (hrel hnD hmD hL) (hrel hnD hmD hW))))
  have dom {a n A : M} (h : IsFunction E a n A) : IsDomain E n a :=
    fun i => ⟨h.2 i,fun ⟨x,hx⟩ => (rel_typed hz h.1.1 hx).1⟩
  refine ⟨_,pD,n,m,P,J,K,L,W,rfl,dom ha,dom hb,⟨?_,hP⟩,hJ',hK',hL',hW'⟩
  intro z hz'
  obtain ⟨i,hi,j,_,hp⟩ := hPf.1.1 z hz'
  exact ⟨i,hi,j,hp⟩

end Boffa.InternalRankedRecords
