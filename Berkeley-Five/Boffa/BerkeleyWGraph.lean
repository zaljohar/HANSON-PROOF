import Boffa.BerkeleyWGraphAuto
import Boffa.BerkeleyWGraphRank

/-! §3. Internal construction and both clauses of Lemma 4.
All bounds and recursions are proved over the given model of ZF. -/
namespace Berkeley.WGraph
open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOmega InternalOrdinals InternalCardinals InternalWellOrdering
  InternalCumulativeHierarchy InternalSequenceOrder SequenceCompactness InternalOrderTypes
  InternalStageMatching InternalVertexStage InternalFiniteSets InternalGraphNeighborhoods
  InternalPairClosedHull InternalFiniteSequences InternalUnboundedFunctions Ranks

variable {M : Type} {E : M → M → Prop} {hz : ZFModel E}
variable {δ S θ D I C f H : M}

theorem finite_subset_mem (hD : IsLevel E θ D) (hω : E (omega hz) θ)
    (hl : ∀ α, E α θ → E (succ hz α) θ) {F : M}
    (hf : IsInternallyFinite E F (omega hz)) (hF : Subset E F D) : E F D := by
  obtain ⟨n,hn,g,hg⟩ := hf
  have hseq : IsFiniteSequence E g F := (finiteSequence_iff hz _ _).mpr ⟨n,hn,hg.1.1⟩
  have hw : Subset E (omega hz) D :=
    fun i hi => isLevel_contains_index hz hD _ (hD.1.1 _ hω _ hi)
  have hg' := finiteSequences_subset_of_closed hz hF hw (hw _ (empty_mem_omega hz))
    (fun _ hx => isLevel_singleton_mem hz hD hl hx) (isLevel_pairClosed hz hD hl)
    (fun _ _ hx hy => isLevel_binaryUnion_mem hz hD hl hx hy) _
    ((mem_finiteSequences hz _ _).mpr hseq)
  apply isLevel_downward hz hD (isLevel_union_mem hz hD (isLevel_union_mem hz hD hg'))
  intro y hy
  obtain ⟨x,z,hz',hzg⟩ := hg.2 y hy
  have hpair : E (pair hz x y) z := by
    rw [(isOrderedPair_iff hz z x y).mp hz']
    exact (mem_pair hz _ _ _).mpr (Or.inr rfl)
  exact (mem_union hz _ _).mpr ⟨pair hz x y,(mem_union hz _ _).mpr ⟨z,hzg,hpair⟩,
    (mem_pair hz _ _ _).mpr (Or.inr rfl)⟩

theorem vertices_mem (hD : IsLevel E θ D) (hω : E (omega hz) θ)
    (hl : ∀ α, E α θ → E (succ hz α) θ)
    (hC : Subset E C D) (K : GraphContext hz I C H f) : Subset E I D := by
  have hw : Subset E (omega hz) D :=
    fun i hi => isLevel_contains_index hz hD _ (hD.1.1 _ hω _ hi)
  have pair := (pairClosed_iff hz D).mp (isLevel_pairClosed hz hD hl)
  let v := extend f (extend D Fin.elim0)
  have step := InternalInduction.transitive_bound_induction hz (omega hz)
    (fun x y hx hy => omega_transitive hz x hx y hy) InternalVertexStage.stageBoundFormula v
  have hstep : ∀ i, E i (omega hz) →
      (∀ j, E j i → Realize E InternalVertexStage.stageBoundFormula (extend j v)) →
      Realize E InternalVertexStage.stageBoundFormula (extend i v) := by
    intro i hi ih
    apply (stageBound_spec _).mpr
    intro V hV z hz'
    obtain ⟨P,hP,hV'⟩ := K.readout i V hV
    obtain ⟨b,F,k,hz'',hb,hk,hF,hparents⟩ := (hV' z).mp hz'
    have hFsub : Subset E F D := by
      intro x hx
      obtain ⟨j,hji,W,hjW,hxW⟩ := (hP x).mp (hparents x hx).1
      exact (stageBound_spec _).mp (ih j hji) W hjW x hxW
    rw [(vertex_eq hz _ _ _ _ _).mp hz'']
    exact pair _ _ (hw _ hi) (pair _ _ (hC b hb)
      (pair _ _ (finite_subset_mem hD hω hl hF hFsub) (hw _ hk)))
  intro z hz'
  obtain ⟨i,V,hi,hV⟩ := (K.vertices _).mp hz'
  exact (stageBound_spec _).mp (step hstep i (functionOn_typed hz K.stages hi)) V hi z hV

theorem construct (hz : ZFModel E) (hδ : IsCardinal E δ) (hω : E (omega hz) δ)
    (hs : Sequences E hz δ S) (ht : RankCut hz δ δ (empty hz) θ)
    (hd : IsLevel E θ D) : ∃ I C f, Data hz δ S θ D I C f := by
  obtain ⟨C,hC,hCD⟩ := colors_exist hz hδ hω hs ht hd
  obtain ⟨f,I,hf,hrec,hI⟩ := exists_staged_vertices hz C (compatibilityδ hz δ C)
  have K : GraphContext hz I C (compatibilityδ hz δ C) f :=
    ⟨hf,hrec,hI,symmetricδ hz δ C⟩
  have hv := vertices_mem hd (omega_mem_rankCut hz hδ hω ht)
    (rankCut_limit hz hδ hω ht) hCD K
  exact ⟨I,C,f,hδ,hω,hs,ht,hd,hC,K,hv,fun {_ _ _} => finite_auto K⟩

namespace Data
variable (G : Data hz δ S θ D I C f)
include G

theorem nonempty : ∃ i, E i I := by
  let s := graph hz (.equal 0 1) Fin.elim0 (omega hz) δ
  have hs : IsFunction E s (omega hz) δ := by
    apply graph_function hz
    · intro i x y _ _ _ hx hy
      exact (show i = x from hx).symm.trans (show i = y from hy)
    · intro i hi
      exact ⟨i,G.cardinal.1.1 _ G.above _ hi,rfl⟩
  have hi : Increasing E s := by
    intro i j x y hx hy hij
    have he : i = x := ((rel_graph hz _ _ _ _ _ _).mp hx).2.2
    have he' : j = y := ((rel_graph hz _ _ _ _ _ _).mp hy).2.2
    exact he ▸ he' ▸ hij
  obtain ⟨i,hr⟩ := every_color_occurs G.K (G.empty_payload ((G.sequences s).mpr ⟨hs,hi⟩))
  exact ⟨i,((rel_colorGraph hz _ _ _ _).mp hr).1⟩

theorem simple : IsFunction E (colorGraph hz I C) I C ∧
    Symmetric (Rel E (edgeGraph hz I)) ∧ (∀ x, ¬ Rel E (edgeGraph hz I) x x) ∧
    ∀ x y b c, Rel E (edgeGraph hz I) x y → Rel E (colorGraph hz I C) x b →
      Rel E (colorGraph hz I C) y c → Compatible hz δ b c := by
  refine ⟨colorGraph_function hz G.K.readout G.K.vertices,edge_symmetric hz I,
    edge_irrefl hz G.K.readout G.K.vertices,?_⟩
  intro x y b c hxy hb hc
  obtain ⟨hx,hy,h⟩ := (rel_edgeGraph hz _ _ _).mp hxy
  exact ((rel_compatibilityδ hz _ _ _ _).mp
    (compatible_of_adj G.K hx hy ((rel_colorGraph hz _ _ _ _).mp hb).2.2
      ((rel_colorGraph hz _ _ _ _).mp hc).2.2 h)).2.2

/-- Lemma 4(i) with arbitrary internally finite P and Q. -/
theorem pattern {P Q b : M} (hb : E b C) (hp : Subset E P I) (hq : Subset E Q I)
    (hP : IsInternallyFinite E P (omega hz)) (hQ : IsInternallyFinite E Q (omega hz))
    (hdis : ∀ x, E x P → ¬ E x Q)
    (hcomp : ∀ x c, E x P → Rel E (colorGraph hz I C) x c → Compatible hz δ b c) :
    ∃ a, E a I ∧ ¬ E a P ∧ ¬ E a Q ∧ Rel E (colorGraph hz I C) a b ∧
      (∀ x, E x P → Rel E (edgeGraph hz I) a x) ∧
      (∀ x, E x Q → ¬ Rel E (edgeGraph hz I) a x) := by
  obtain ⟨p,hp',hpb⟩ := enumerated_bounded G.K (of_finite hz hP) hp
  obtain ⟨q,hq',hqb⟩ := enumerated_bounded G.K (of_finite hz hQ) hq
  obtain ⟨n,hn,hpn,hqn⟩ := fresh_stage hz hp' hq'
  have hno := natural_isOrdinal hz hn
  let a := vertex hz n b P (empty hz)
  have ha : Vertex E a n b P (empty hz) := (vertex_eq hz _ _ _ _ _).mpr rfl
  have hs : StageOf E a n := ⟨b,P,empty hz,ha⟩
  have hI : E a I := by
    apply vertex_pattern hz G.K.readout G.K.vertices G.K.stages hn hb (empty_mem_omega hz) hP
    intro x hx
    obtain ⟨j,V,_,c,F,k,hj,_,hxV,hv,hc,_,_,_⟩ := vertex_readout hz G.K.readout G.K.vertices (hp x hx)
    have hlt := (below_iff hz ⟨c,F,k,hv⟩).mp (below_mono hno hpn (hpb x hx))
    exact ⟨j,V,c,F,k,hlt,hj,hxV,hv,(rel_compatibilityδ hz _ _ _ _).mpr ⟨hb,hc,
      hcomp x c hx ((rel_colorGraph hz _ _ _ _).mpr ⟨hp x hx,hc,j,F,k,hv⟩)⟩⟩
  have notBelow (h : Below E a n) := not_mem_self hz n ((below_iff hz hs).mp h)
  refine ⟨a,hI,fun h => notBelow (below_mono hno hpn (hpb a h)),
    fun h => notBelow (below_mono hno hqn (hqb a h)),
    (rel_colorGraph hz _ _ _ _).mpr ⟨hI,hb,n,P,empty hz,ha⟩,?_,?_⟩
  · intro x hx
    exact (rel_edgeGraph hz _ _ _).mpr ⟨hI,hp x hx,Or.inr ((parent_record hz ha).mpr hx)⟩
  · intro x hx he
    obtain ⟨i,hi,hx'⟩ := below_mono hno hqn (hqb x hx)
    have hpar := (adj_earlier G.K (hq x hx) hx' hs (isOrdinal_of_mem hno hi) hi).mp
      (adj_symm.mp ((rel_edgeGraph hz _ _ _).mp he).2.2)
    exact hdis x ((parent_record hz ha).mp hpar) hx

end Data
end Berkeley.WGraph
