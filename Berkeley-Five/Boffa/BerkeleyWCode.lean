import Boffa.BerkeleyWGraphRank
import Boffa.BerkeleyWCodeSupported
import Boffa.BerkeleyWCodeInjective

/-! Lemma 5. The indexed family is a ground graph and every member
of every fiber belongs to the stage of height θ. -/
namespace Berkeley.WCode

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalVertexStage InternalStageMatching InternalGraphNeighborhoods InternalGraphRecords
  InternalFiniteOrbits InternalRankedRecords InternalCumulativeHierarchy
  InternalFiniteSequences InternalTupleTransport InternalFunctionUpdates
  InternalDisplacement InternalSequenceOrder SequenceCompactness

variable {W : Type} {E : W → W → Prop} (hz : ZFModel E)

open WGraph Ranks

def spaceAt {n} (A V U : Fin n) : Formula n :=
  .all ((Formula.member 0 A.succ).iff
    (((orderedPairAt 2 1 0).and ((subsetFormula.rename (binaryVars 1 V.succ.succ.succ)).and
      (finiteSequenceFormula.rename (binaryVars 0 U.succ.succ.succ)))).exists_.exists_))

theorem space_spec {n} (A V U : Fin n) (e : Fin n → W) :
    Realize E (spaceAt A V U) e ↔ e A = space hz (e V) (e U) := by
  simp only [spaceAt,Realize,realize_iff,realize_exists,realize_and,realize_orderedPairAt,
    isOrderedPair_iff hz,realize_rename,realize_subsetFormula,realize_finiteSequenceFormula]
  constructor
  · exact fun h => hz.extensionality _ _ (fun x => (h x).trans (mem_space hz _ _ x).symm)
  · intro h
    change ∀ x, E x (e A) ↔ ∃ B a, x = orderedPair hz B a ∧
      Subset E B (e V) ∧ IsFiniteSequence E a (e U)
    rw [h]
    exact mem_space hz _ _

/-- Parameters I,T and the eight cut parameters. -/
def familyFormula : Formula 12 :=
  ((relAt 4 11 3).and
    ((rankCutAt (fun i => i.succ.succ.succ.succ.succ.succ.succ.succ) 3 2).and
      ((levelAt 2 1).and ((InternalTupleDomains.domainAt 0 6 7 4).and
        (spaceAt 5 1 0))))).exists_.exists_.exists_.exists_

theorem family_spec (δ I T s A : W) :
    Realize E familyFormula (extend s (extend A (extend I (extend T (cutParams hz δ))))) ↔
      ∃ V, AtLevel hz δ s (empty hz) V ∧ A = space hz V (vertexDomain hz I T s) := by
  simp only [familyFormula,realize_exists,realize_and,realize_relAt,realize_levelAt,
    InternalTupleDomains.realize_domainAt,space_spec hz]
  have spec (ξ γ V U : W) : Realize E
      (rankCutAt (fun i => i.succ.succ.succ.succ.succ.succ.succ.succ) 3 2)
      (extend U (extend V (extend γ (extend ξ (extend s (extend A
        (extend I (extend T (cutParams hz δ))))))))) ↔ RankCut hz δ ξ (empty hz) γ :=
    realize_rankCutAt hz _ _ _ _ (by funext i; fin_cases i <;> rfl)
  simp only [spec]
  change (∃ ξ γ V U, Rel E s (empty hz) ξ ∧ RankCut hz δ ξ (empty hz) γ ∧
    IsLevel E γ V ∧ (∀ x, E x U ↔ E x I ∧ InDomain E T x s) ∧ A = space hz V U) ↔ _
  constructor
  · rintro ⟨ξ,γ,V,U,hξ,hγ,hV,hU,rfl⟩
    have he : U = vertexDomain hz I T s :=
      hz.extensionality _ _ (fun x => (hU x).trans (mem_vertexDomain hz I T s x).symm)
    exact ⟨V,⟨ξ,hξ,γ,hγ,hV⟩,congrArg (space hz V) he⟩
  · rintro ⟨V,⟨ξ,hξ,γ,hγ,hV⟩,rfl⟩
    exact ⟨ξ,γ,V,_,hξ,hγ,hV,mem_vertexDomain hz I T s,rfl⟩

end Berkeley.WCode

namespace Berkeley.WGraph.Data

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalUnboundedFunctions
  InternalVertexStage InternalStageMatching InternalGraphNeighborhoods InternalGraphRecords
  InternalFiniteOrbits InternalRankedRecords InternalCumulativeHierarchy
  InternalFiniteSequences InternalTupleTransport InternalFunctionUpdates
  InternalDisplacement InternalSequenceOrder SequenceCompactness

variable {W : Type} {E : W → W → Prop} {hz : ZFModel E}

open WCode Ranks InternalFiniteSets

variable {δ S θ D I C f : W} (G : Data hz δ S θ D I C f)
local notation "R" => edgeGraph hz I
local notation "T" => colorGraph hz I C
local notation "U" s => vertexDomain hz I (colorGraph hz I C) s
include G

theorem coord_level {s : W} (hs : E s S) : ∃! V, AtLevel hz δ s (empty hz) V := by
  have h := ((G.sequences s).mp hs).1
  obtain ⟨ξ,hξ⟩ := h.2 _ (empty_mem_omega hz)
  obtain ⟨γ,hγ,uniq⟩ := rankCut_exists hz δ ξ (empty hz) G.cardinal.1
  have hord : IsOrdinal E γ := by obtain ⟨_,_,ho,_⟩ := hγ; exact ho
  obtain ⟨V,hV,hv⟩ := exists_unique_level hz hord
  refine ⟨V,⟨ξ,hξ,γ,hγ,hV⟩,?_⟩
  rintro W' ⟨η,hη,β,hβ,hw⟩
  obtain rfl := h.1.2 _ _ _ hξ hη
  obtain rfl := uniq β hβ
  exact hv W' hw

theorem space_bounded {s V : W} (hs : E s S) (hV : AtLevel hz δ s (empty hz) V) :
    Subset E (space hz V (U s)) D := by
  obtain ⟨ξ,hξ,γ,hγ,hV⟩ := hV
  have hξδ := (rel_typed hz ((G.sequences _).mp hs).1.1.1 hξ).2
  have hγθ := rankCut_strict hz G.cardinal G.above (Or.inr rfl) hξδ hγ G.theta
  have lim := rankCut_limit hz G.cardinal G.above G.theta
  have hω : Subset E (omega hz) D := fun i hi =>
    isLevel_contains_index hz G.level i (G.level.1.1 _
      (omega_mem_rankCut hz G.cardinal G.above G.theta) i hi)
  have hU : Subset E (U s) D :=
    fun x hx => G.vertices _ ((mem_vertexDomain hz _ _ _ _).mp hx).1
  have hseq := finiteSequences_subset_of_closed hz hU hω (hω _ (empty_mem_omega hz))
    (fun _ => isLevel_singleton_mem hz G.level lim) (isLevel_pairClosed hz G.level lim)
    (fun _ _ => isLevel_binaryUnion_mem hz G.level lim)
  intro x hx
  obtain ⟨B,a,rfl,hB,ha⟩ := (mem_space hz _ _ _).mp hx
  exact (InternalPairClosedHull.pairClosed_iff hz D).mp (isLevel_pairClosed hz G.level lim) _ _
    ((isLevel_mem_iff hz G.level B).mpr ⟨γ,hγθ,V,hV,hB⟩)
    (hseq _ ((mem_finiteSequences hz _ _).mpr ha))

theorem space_rules {s t V V' : W} (hs : E s S) (ht : E t S) (hst : Tail E hz s t)
    (hV : AtLevel hz δ s (empty hz) V) (hV' : AtLevel hz δ t (empty hz) V') :
    ∃ u q, Rules hz I R T (space hz V (U s)) (space hz V' (U t)) u q := by
  obtain ⟨ξ,hξ,α,hα,hV⟩ := hV
  obtain ⟨η,hη,β,hβ,hV'⟩ := hV'
  have hsη := (hst _ η (empty_mem_omega hz)).mp hη
  have hξη := ((G.sequences s).mp hs).2 _ _ _ _ hξ hsη ((mem_succ hz _ _).mpr (Or.inr rfl))
  have hηδ := (rel_typed hz ((G.sequences t).mp ht).1.1.1 hη).2
  have hαβ := rankCut_strict hz G.cardinal G.above (Or.inl hηδ) hξη hα hβ
  have h1 : AtLevel hz δ s (succ hz (empty hz)) V' := ⟨η,hsη,β,hβ,hV'⟩
  have hω := omega_mem_rankCut hz G.cardinal G.above hβ
  have hlim : InternalDefinabilityHierarchy.IsLimit E β := by
    refine ⟨hV'.1,fun h => h _ hω,?_⟩
    rintro ⟨j,hj⟩
    have hjβ := (hj j).mpr (Or.inr rfl)
    have he := (isSuccessor_iff hz _ _).mp hj
    exact not_mem_self hz β (he.symm ▸ rankCut_limit hz G.cardinal G.above hβ _ hjβ)
  have hU (u : W) : Subset E (U u) I := fun _ h => ((mem_vertexDomain hz _ _ _ _).mp h).1
  have hωV : Subset E (omega hz) V := fun i hi =>
    isLevel_contains_index hz hV i (hV.1.1 _ (omega_mem_rankCut hz G.cardinal G.above hα) i hi)
  have hcols (d : W) (hd : E d V') : ∃ x, E x (U s) ∧ Rel E T x (orderedPair hz s d) := by
    have hc := (G.colors (orderedPair hz s d)).mpr
      ⟨s,d,V',(isOrderedPair_iff hz _ _ _).mpr rfl,hs,h1,hd⟩
    obtain ⟨x,hx⟩ := every_color_occurs G.K hc
    have hxI := ((rel_colorGraph hz _ _ _ _).mp hx).1
    exact ⟨x,(mem_vertexDomain hz _ _ _ _).mpr
      ⟨hxI,s,⟨_,d,hx,(isOrderedPair_iff hz _ _ _).mpr rfl⟩,
        fun i a b ha hb => Or.inl (((G.sequences s).mp hs).1.1.2 i a b ha hb)⟩,hx⟩
  have hinv := @invariant _ E hz I R T (U s) V (U t) V' s (hU s) (hU t)
  exact ⟨_,_,hinv.1,hinv.2,
    separates hz hωV (colorGraph_function hz G.K.readout G.K.vertices).1.2 hcols
      (fun _ _ hy hz' => G.distinguishes_in_domain hs ht hst hy (hU t _ hz')),
    G.covers hs ht hst hV' hlim hω
      (fun B hB => (isLevel_mem_iff hz hV' B).mpr ⟨α,hαβ,V,hV,hB⟩)
      (fun _ _ hx hc => G.color_rank hs h1 hx hc)⟩

theorem family : ∃ X, Family hz S D I R T X := by
  let e := extend I (extend T (cutParams hz δ))
  let X := graph hz familyFormula e S (power hz D)
  have hX : IsFunction E X S (power hz D) := by
    apply graph_function_of_unique hz
    intro s hs
    obtain ⟨V,hV,uniq⟩ := G.coord_level hs
    refine ⟨space hz V (U s),⟨(mem_power hz _ _).mpr (G.space_bounded hs hV),
      (family_spec hz δ I T _ _).mpr ⟨V,hV,rfl⟩⟩,?_⟩
    intro A hA
    obtain ⟨V',hV',rfl⟩ := (family_spec hz δ I T _ _).mp hA.2
    rw [uniq V' hV']
  have read {s A : W} (h : Rel E X s A) :
      E s S ∧ ∃ V, AtLevel hz δ s (empty hz) V ∧ A = space hz V (U s) := by
    obtain ⟨hs,_,he⟩ := (rel_graph hz _ _ _ _ _ _).mp h
    exact ⟨hs,(family_spec hz δ I T s A).mp he⟩
  have hU (s : W) : Subset E (U s) I :=
    fun _ h => ((mem_vertexDomain hz _ _ _ _).mp h).1
  refine ⟨X,functionOn_of_function hX,fun _ _ h => (mem_power hz _ _).mp
    (rel_typed hz hX.1.1 h).2,?_,?_,?_⟩
  · intro s A x h hx
    obtain ⟨_,V,_,rfl⟩ := read h
    obtain ⟨B,a,rfl,_,n,hn,ha⟩ := (mem_space hz _ _ _).mp hx
    exact ⟨B,a,rfl,n,hn,enumerated_mono_codomain ha (hU s)⟩
  · intro s A x g h hx hg
    obtain ⟨_,V,_,rfl⟩ := read h
    exact act_space hz (hU s) (vertexDomain_colorDomain hz _ _ _) hg hx
  · intro s t A B h h' hst
    obtain ⟨hs,V,hV,rfl⟩ := read h
    obtain ⟨ht,V',hV',rfl⟩ := read h'
    exact G.space_rules hs ht hst hV hV'

end Berkeley.WGraph.Data
