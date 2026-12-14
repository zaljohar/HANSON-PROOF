import Boffa.InternalRankedRecords

/-! The ground subset accepted by a supported record label. The records
form a subset of one cumulative stage below the tail's color cut. -/
namespace Boffa.InternalSupportedRecords

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalVertexStage InternalStageMatching InternalGraphNeighborhoods InternalFiniteOrbits
  InternalGraphRecords InternalRankedRecords InternalSequenceOrder InternalColors
  InternalColorBounds InternalCumulativeHierarchy InternalOmegaSquared InternalOrderTypes
  InternalDisplacement InternalFiniteRangeFilter InternalChoice LemmaTwo SequenceCompactness

universe u
variable {M : Type u} {E : M → M → Prop}

theorem supported_codes (hz : ZFModel E) (hc : Choice E)
    {I R T C u t Y c : M} (data : GraphData E I R T C)
    (hu : IsFunction E u (omega hz) (omega hz)) (hui : Increasing E u)
    (ht : IsFunction E t (omega hz) (omega hz)) (hut : Tail E hz u t)
    (hY : Subset E Y (finiteSequences hz (vertexDomain hz I T u)))
    (hseq : IsFiniteSequence E c I)
    (fixes : ∀ g, Automorphism E I R T g → (∀ i x, Rel E c i x → Rel E g x x) →
      tupleImage hz (vertexDomain hz I T u) g Y = Y) :
    ∃ d H z, IsFiniteSequence E d (vertexDomain hz I T t) ∧
      E z (vertexDomain hz I T t) ∧ Rel E T z (orderedPair hz t H) ∧
      ∀ a, IsFiniteSequence E a (vertexDomain hz I T u) →
        (∃ r, Record hz R T a d r) ∧ (E a Y ↔ ∃ r, E r H ∧ Record hz R T a d r) := by
  obtain ⟨g,f,hg,hC,hR,hT,K⟩ := canonical_graph hz data
  have hti := tail_increasing hz ht hut hui
  let U := vertexDomain hz I T u
  let V := vertexDomain hz I T t
  have hUI : Subset E U I := fun x hx => ((mem_vertexDomain hz _ _ _ _).mp hx).1
  have hT' : T = colorGraph hz I (colors hz g) := hC ▸ hT
  have hUV : Subset E U V :=
    domain_subset_tail hz hu ht hui hut (fun x s h => (index_readout hz hg (hT' ▸ h)).1)
  have K' : GraphContext hz I (colors hz g) (compatibility hz (colors hz g)) f := hC ▸ K
  have hnear : ∀ x z, E x U → Rel E R x z → E z V := by
    intro x z hx hxz
    change E z (vertexDomain hz I T t)
    exact hT'.symm ▸ in_tail_of_neighbor hg K' hu hui ht hut (hT' ▸ hx) (hR ▸ hxz)
  obtain ⟨d,hd,hfilter⟩ := exists_range_filter hz V hseq
  obtain ⟨n,hn⟩ := hu.2 (empty hz) (empty_mem_omega hz)
  obtain ⟨m,hm⟩ := ht.2 (empty hz) (empty_mem_omega hz)
  have hnω := (rel_typed hz hu.1.1 hn).2
  have hmω := (rel_typed hz ht.1.1 hm).2
  have hnlt : E n m := hui _ _ _ _ hn ((hut (empty hz) m (empty_mem_omega hz)).mp hm)
    ((mem_succ hz _ _).mpr (Or.inr rfl))
  obtain ⟨α,hα,_⟩ := exists_unique_cut hz hg hnω
  obtain ⟨β,hβ,_⟩ := exists_unique_cut hz hg hmω
  have hαo := cut_limit hz hg hnω hα
  have hβo := cut_limit hz hg hmω hβ
  obtain ⟨D,hD,_⟩ := exists_unique_level hz hαo.1
  obtain ⟨D',hD',_⟩ := exists_unique_level hz hβo.1
  let accepted : Formula 5 :=
    ((Formula.member 0 3).and (recordFormula.rename (extend 1 (extend 0 (extend 2 (binaryVars 4 5)))))).exists_
  let params : Fin 4 → M := extend d (extend Y (extend R (extend T Fin.elim0)))
  obtain ⟨H,hH⟩ := hz.separation 4 accepted params D
  have hH' (p : M) : E p H ↔ E p D ∧ ∃ a, E a Y ∧ Record hz R T a d p := by
    rw [hH p]
    simp only [accepted,realize_exists,realize_and,Realize,realize_rename]
    have ev (a : M) :
        (fun i => extend a (extend p params) (extend 1 (extend 0 (extend 2 (binaryVars 4 5))) i)) =
          extend p (extend a (extend d (extend R (extend T Fin.elim0)))) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      refine Fin.cases rfl (fun k => ?_) j
      refine Fin.cases rfl (fun l => ?_) k
      refine Fin.cases rfl (fun q => ?_) l
      exact Fin.cases rfl (fun w => Fin.elim0 w) q
    simp only [ev,realize_recordFormula hz]
    rfl
  have hHD' : E H D' := (isLevel_mem_iff hz hD' H).mpr
    ⟨α,cut_mono hz hg hnω hmω hnlt hα hβ,D,hD,fun p hp => ((hH' p).mp hp).1⟩
  have hcT : E (orderedPair hz t H) C := hC.symm ▸ (mem_colors hz hg _).mpr
    ⟨t,H,m,β,D',(isOrderedPair_iff hz _ _ _).mpr rfl,ht,hti,hm,hβ,hD',hHD'⟩
  obtain ⟨z,hzT⟩ := every_color_occurs K hcT
  have hzI := ((rel_colorGraph hz I C z _).mp hzT).1
  have hzt : E z V := (mem_vertexDomain hz _ _ _ _).mpr
    ⟨hzI,t,⟨orderedPair hz t H,H,hT.symm ▸ hzT,(isOrderedPair_iff hz _ _ _).mpr rfl⟩,
      fun i x y hx hy => Or.inl (ht.1.2 i x y hx hy)⟩
  have typed : IsFunction E T I (colors hz g) := hT'.symm ▸ colorGraph_function hz K'.readout K'.vertices
  refine ⟨d,H,z,hd,hzt,hT.symm ▸ hzT,?_⟩
  intro a ha
  obtain ⟨k,hk,ha'⟩ := (finiteSequence_iff hz a U).mp ha
  obtain ⟨l,hl,hd'⟩ := (finiteSequence_iff hz d V).mp hd
  obtain ⟨p,hp,hp'⟩ := exists_ranked_record hz hD hαo (omega_below_cut hz hg hnω hα) ha' hd' hk hl
    (fun x hx => typed.2 x (hUI x hx))
    (fun x e hx he => domain_color_mem hz hg hn hnω hα hD typed hx he) typed.1.2
  refine ⟨⟨p,hp'⟩,?_⟩
  constructor
  · intro haY
    exact ⟨p,(hH' p).mpr ⟨hp,a,haY,hp'⟩,hp'⟩
  · rintro ⟨r,hr,hr'⟩
    obtain ⟨_,a',ha'Y,ha'r⟩ := (hH' r).mp hr
    obtain ⟨k',hk',ha''⟩ := (finiteSequence_iff hz a' U).mp ((mem_finiteSequences hz U a').mp (hY a' ha'Y))
    obtain ⟨e,hmatches⟩ := agreement_of_record hz ha' ha'' hd'.1.2 hr' ha'r
    subst k'
    have hfull := agrees_with_full_support hz hUV hnear ha' ha'' hfilter hmatches
    exact (supported_membership_agrees hz hc data hUI (vertexDomain_colorDomain hz I T u)
      ha' ha'' hk hseq fixes hfull).mpr ha'Y

end Boffa.InternalSupportedRecords
