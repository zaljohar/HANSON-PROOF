import Boffa.InternalColors
import Boffa.InternalReflection

namespace Boffa.InternalVertexStage
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOmega InternalWellOrdering InternalFormulaCodes InternalCardinalProducts

universe u
variable {M : Type u} {E : M → M → Prop}

def Vertex (E : M → M → Prop) (z n b F k : M) : Prop :=
  ∃ q r, IsOrderedPair E q F k ∧ IsOrderedPair E r b q ∧ IsOrderedPair E z n r

def vertexAt {l} (z n b F k : Fin l) : Formula l :=
  ((orderedPairAt 1 F.succ.succ k.succ.succ).and
    ((orderedPairAt 0 b.succ.succ 1).and (orderedPairAt z.succ.succ n.succ.succ 0))).exists_.exists_

theorem realize_vertexAt {l} (z n b F k : Fin l) (v : Fin l → M) :
    Realize E (vertexAt z n b F k) v ↔ Vertex E (v z) (v n) (v b) (v F) (v k) := by
  simp only [vertexAt,realize_exists,realize_and,realize_orderedPairAt,Vertex]
  rfl

noncomputable def vertex (hz : ZFModel E) (n b F k : M) :=
  orderedPair hz n (orderedPair hz b (orderedPair hz F k))

theorem vertex_eq (hz : ZFModel E) (z n b F k : M) : Vertex E z n b F k ↔ z = vertex hz n b F k := by
  simp only [Vertex,isOrderedPair_iff hz,vertex]
  exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

def IsInternallyFinite (E : M → M → Prop) (F w : M) : Prop :=
  ∃ n, E n w ∧ ∃ f, IsBijection E f n F

def finiteAt {l} (F w : Fin l) : Formula l :=
  ((Formula.member 0 w.succ).and ((bijectionAt 0 1 F.succ.succ).exists_)).exists_

theorem realize_finiteAt {l} (F w : Fin l) (v : Fin l → M) :
    Realize E (finiteAt F w) v ↔ IsInternallyFinite E (v F) (v w) := by
  simp only [finiteAt,realize_exists,realize_and,Realize,realize_bijectionAt,IsInternallyFinite]
  rfl

def Parents (E : M → M → Prop) (F n b P H : M) : Prop :=
  ∀ x, E x F → E x P ∧ ∃ j c G k, E j n ∧ Vertex E x j c G k ∧ Rel E H b c

def parentsAt {l} (F n b P H : Fin l) : Formula l :=
  let raised := fun i : Fin l => i.succ.succ.succ.succ.succ
  let readout := ((Formula.member 3 (raised n)).and ((vertexAt 4 3 2 1 0).and (relAt (raised H) (raised b) 2)))
  .all (.implies (.member 0 F.succ) ((Formula.member 0 P.succ).and
    readout.exists_.exists_.exists_.exists_))

theorem realize_parentsAt {l} (F n b P H : Fin l) (v : Fin l → M) :
    Realize E (parentsAt F n b P H) v ↔ Parents E (v F) (v n) (v b) (v P) (v H) := by
  simp only [parentsAt,Realize,realize_and,realize_exists,realize_vertexAt,realize_relAt,Parents]
  rfl

def StageVertex (E : M → M → Prop) (z n C P H w : M) : Prop :=
  ∃ b F k, Vertex E z n b F k ∧ E b C ∧ E k w ∧ IsInternallyFinite E F w ∧ Parents E F n b P H

def stageVertexFormula : Formula 6 :=
  let parentInfo := (finiteAt 1 8).and (parentsAt 1 4 2 6 7)
  let tagInfo := (Formula.member 0 8).and parentInfo
  let colorInfo := (Formula.member 2 5).and tagInfo
  ((vertexAt 3 4 2 1 0).and colorInfo).exists_.exists_.exists_

theorem stage_vertex_spec (a : Fin 6 → M) :
    Realize E stageVertexFormula a ↔ StageVertex E (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) := by
  simp only [stageVertexFormula,realize_exists,realize_and,realize_vertexAt,Realize,
    realize_finiteAt,realize_parentsAt,StageVertex]
  rfl

theorem stage_vertex_bound (hz : ZFModel E) {z n C P H w : M}
    (h : StageVertex E z n C P H w) :
    E z (product hz (singleton hz n) (product hz C (product hz (power hz P) w))) := by
  obtain ⟨b,F,k,hz',hb,hk,_,hP⟩ := h
  rw [(vertex_eq hz _ _ _ _ _).mp hz']
  exact (mem_product hz _ _ _).mpr ⟨n,(mem_singleton hz _ _).mpr rfl,_,
    (mem_product hz _ _ _).mpr ⟨b,hb,_,(mem_product hz _ _ _).mpr
      ⟨F,(mem_power hz _ _).mpr (fun x hx => (hP x hx).1),k,hk,rfl⟩,rfl⟩,rfl⟩

/-- The next full vertex stage, with every finite allowed parent set present. -/
theorem exists_unique_stage (hz : ZFModel E) (n C P H w : M) :
    ∃! V, ∀ z, E z V ↔ StageVertex E z n C P H w := by
  let params := extend n (extend C (extend P (extend H (extend w Fin.elim0))))
  obtain ⟨V,hV⟩ := hz.separation 5 stageVertexFormula params
    (product hz (singleton hz n) (product hz C (product hz (power hz P) w)))
  have spec (z : M) : E z V ↔ StageVertex E z n C P H w := by
    rw [hV,stage_vertex_spec]
    exact ⟨And.right,fun h => ⟨stage_vertex_bound hz h,h⟩⟩
  exact ⟨V,spec,fun W hW => hz.extensionality _ _ (fun z => (hW z).trans (spec z).symm)⟩


open InternalDefinabilityHierarchy InternalUnboundedFunctions InternalFunctionRestrictions
  InternalTransfiniteRecursion InternalBoundedRecursion InternalRelationOperations

def IsStage (E : M → M → Prop) (V n C P H w : M) : Prop :=
  ∀ z, E z V ↔ StageVertex E z n C P H w

def stageAt {l} (V n C P H w : Fin l) : Formula l :=
  .all (.iff (.member 0 V.succ)
    (stageVertexFormula.rename (extend 0 (extend n.succ (fourVars C.succ P.succ H.succ w.succ)))))

theorem stage_spec {l} (V n C P H w : Fin l) (a : Fin l → M) :
    Realize E (stageAt V n C P H w) a ↔ IsStage E (a V) (a n) (a C) (a P) (a H) (a w) := by
  simp only [stageAt,Realize,realize_iff,realize_rename,stage_vertex_spec,IsStage]
  rfl

def stageStep : Formula 6 :=
  ((historyUnionAt 1 2 0).and (stageAt 3 1 4 0 5 6)).exists_

theorem stage_step_spec (C H w i g V : M) :
    Step E stageStep (extend C (extend H (extend w Fin.elim0))) i g V ↔
      ∃ P, IsHistoryUnion E i g P ∧ IsStage E V i C P H w := by
  simp only [Step,stageStep,realize_exists,realize_and,realize_historyUnionAt,stage_spec]
  rfl

theorem step_total (hz : ZFModel E) (C H w i g : M) (hg : IsFunctionOn E g i) :
    ∃! V, Step E stageStep (extend C (extend H (extend w Fin.elim0))) i g V := by
  obtain ⟨P,hP,hP'⟩ := exists_unique_historyUnion hz hg
  obtain ⟨V,hV,hV'⟩ := exists_unique_stage hz i C P H w
  refine ⟨V,(stage_step_spec C H w i g V).mpr ⟨P,hP,hV⟩,?_⟩
  intro W hW
  obtain ⟨Q,hQ,hW'⟩ := (stage_step_spec C H w i g W).mp hW
  have eq := hP' Q hQ
  exact hV' W (eq ▸ hW')

theorem exists_staged_vertices (hz : ZFModel E) (C H : M) :
    ∃ f I, IsFunctionOn E f (omega hz) ∧
      (∀ i V, Rel E f i V → ∃ P, IsHistoryUnion E i f P ∧ IsStage E V i C P H (omega hz)) ∧
      ∀ x, E x I ↔ ∃ i V, Rel E f i V ∧ E x V := by
  obtain ⟨f,hf⟩ := exists_recursion hz (omega_isOrdinal hz) stageStep
    (extend C (extend H (extend (omega hz) Fin.elim0))) (fun i _ g hg => step_total hz C H _ i g hg)
  let S := fullRange hz hf.1
  refine ⟨f,union hz S,hf.1,?_,?_⟩
  · intro i V hiV
    obtain ⟨g,hg,hstep⟩ := hf.2 i (functionOn_typed hz hf.1 hiV) V hiV
    obtain ⟨P,hP,hV⟩ := (stage_step_spec C H _ i g V).mp hstep
    have eq := restriction_unique hz hg (isRestriction_restrict hz f i)
    exact ⟨P,(historyUnion_restrict_iff hz i f P).mp (eq ▸ hP),hV⟩
  · intro x
    rw [mem_union hz]
    exact ⟨fun ⟨V,hV,hx⟩ => by
      obtain ⟨i,hi⟩ := (isRange_fullRange hz hf.1 V).mp hV
      exact ⟨i,V,hi,hx⟩,
      fun ⟨i,V,hV,hx⟩ => ⟨V,(isRange_fullRange hz hf.1 V).mpr ⟨i,hV⟩,hx⟩⟩


open InternalRankReservoir InternalFiniteSequences

theorem finite_subset_mem_reservoir (hz : ZFModel E) {F : M}
    (hf : IsInternallyFinite E F (omega hz)) (hF : Subset E F (reservoir hz)) :
    E F (reservoir hz) := by
  obtain ⟨n,hn,f,hf⟩ := hf
  have hseq : IsFiniteSequence E f F := (finiteSequence_iff hz _ _).mpr ⟨n,hn,hf.1.1⟩
  have hf' : E f (reservoir hz) := finiteSequences_subset_reservoir hz hF _
    ((mem_finiteSequences hz _ _).mpr hseq)
  apply reservoir_downward hz (reservoir_union_mem hz (reservoir_union_mem hz hf'))
  intro y hy
  obtain ⟨x,z,hz',hzf⟩ := hf.2 y hy
  have hpair : E (pair hz x y) z := by
    rw [(isOrderedPair_iff hz z x y).mp hz']
    exact (mem_pair hz _ _ _).mpr (Or.inr rfl)
  exact (mem_union hz _ _).mpr ⟨pair hz x y,(mem_union hz _ _).mpr ⟨z,hzf,hpair⟩,
    (mem_pair hz _ _ _).mpr (Or.inr rfl)⟩

theorem pair_mem_reservoir (hz : ZFModel E) {x y : M}
    (hx : E x (reservoir hz)) (hy : E y (reservoir hz)) :
    E (orderedPair hz x y) (reservoir hz) := by
  obtain ⟨z,hz',hm⟩ := reservoir_pairClosed hz x y hx hy
  exact (isOrderedPair_iff hz z x y).mp hz' ▸ hm

def stageBoundFormula : Formula 3 :=
  .all (.implies (relAt 2 1 0) (subsetFormula.rename (binaryVars 0 3)))

theorem stageBound_spec (a : Fin 3 → M) :
    Realize E stageBoundFormula a ↔ ∀ V, Rel E (a 1) (a 0) V → Subset E V (a 2) := by
  simp only [stageBoundFormula,Realize,realize_relAt,realize_rename,realize_subsetFormula]
  rfl

theorem all_stages_in_reservoir (hz : ZFModel E) {C H f : M}
    (hC : Subset E C (reservoir hz)) (hf : IsFunctionOn E f (omega hz))
    (hstage : ∀ i V, Rel E f i V → ∃ P, IsHistoryUnion E i f P ∧ IsStage E V i C P H (omega hz)) :
    ∀ i V, Rel E f i V → Subset E V (reservoir hz) := by
  let v := extend f (extend (reservoir hz) Fin.elim0)
  have step := InternalInduction.transitive_bound_induction hz (omega hz) 
    (fun x y hx hy => omega_transitive hz x hx y hy)
    stageBoundFormula v
  have hstep : ∀ i, E i (omega hz) →
      (∀ j, E j i → Realize E stageBoundFormula (extend j v)) →
      Realize E stageBoundFormula (extend i v) := by
    intro i hi ih
    apply (stageBound_spec _).mpr
    intro V hV z hz'
    obtain ⟨P,hP,hV'⟩ := hstage i V hV
    obtain ⟨b,F,k,hz'',hb,hk,hF,hparents⟩ := (hV' z).mp hz'
    have hFsub : Subset E F (reservoir hz) := by
      intro x hx
      obtain ⟨j,hji,W,hjW,hxW⟩ := (hP x).mp (hparents x hx).1
      exact (stageBound_spec _).mp (ih j hji) W hjW x hxW
    rw [(vertex_eq hz _ _ _ _ _).mp hz'']
    exact pair_mem_reservoir hz (omega_subset_reservoir hz i hi)
      (pair_mem_reservoir hz (hC b hb)
        (pair_mem_reservoir hz (finite_subset_mem_reservoir hz hF hFsub)
          (omega_subset_reservoir hz k hk)))
  exact fun i V hi => (stageBound_spec _).mp (step hstep i (functionOn_typed hz hf hi)) V hi

end Boffa.InternalVertexStage
