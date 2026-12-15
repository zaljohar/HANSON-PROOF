import Boffa.InternalColorCompatibility
import Boffa.InternalStagedGraph
import Boffa.InternalForcingRecipe

namespace Boffa.InternalVertexStage

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOmegaSquared InternalOrdinals InternalFormulaCodes
  InternalUnboundedFunctions InternalRelationOperations InternalTransfiniteRecursion
  InternalRankReservoir InternalColors InternalDefinabilityHierarchy InternalSetNames InternalFunctionRestrictions

universe u
variable {M : Type u} {E : M → M → Prop}

def IsGraphOf (E : M → M → Prop) (φ : Formula 2) (g A B : M) : Prop :=
  IsRelation E g A B ∧ ∀ x y, Rel E g x y ↔
    E x A ∧ E y B ∧ Realize E φ (extend x (extend y Fin.elim0))

def graphOfAt {n} (φ : Formula 2) (g A B : Fin n) : Formula n :=
  (relationAt g A B).and (.all (.all ((relAt g.succ.succ 1 0).iff
    ((Formula.member 1 A.succ.succ).and ((Formula.member 0 B.succ.succ).and
      (φ.rename (binaryVars 1 0)))))))

theorem realize_graphOfAt {n} (φ : Formula 2) (g A B : Fin n) (v : Fin n → M) :
    Realize E (graphOfAt φ g A B) v ↔ IsGraphOf E φ (v g) (v A) (v B) := by
  simp only [graphOfAt,Realize,realize_and,realize_relationAt,realize_relAt,realize_iff,realize_rename]
  refine and_congr_right (fun _ => forall_congr' (fun x => forall_congr' (fun y => ?_)))
  have eq : (fun i => extend y (extend x v) (binaryVars 1 0 i)) = extend x (extend y Fin.elim0) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun k => Fin.elim0 k) j
  rw [eq]
  rfl

theorem graphOf_eq (hz : ZFModel E) (φ : Formula 2) (g A B : M) :
    IsGraphOf E φ g A B ↔ g = graph hz φ Fin.elim0 A B := by
  constructor
  · rintro ⟨hg,h⟩
    exact graph_ext hz hg (graph_relation hz _ _ _ _) (fun x y =>
      (h x y).trans (rel_graph hz _ _ _ _ _ _).symm)
  · rintro rfl
    exact ⟨graph_relation hz _ _ _ _,rel_graph hz _ _ _ _⟩

def StagesUnion (E : M → M → Prop) (f I : M) : Prop :=
  ∀ x, E x I ↔ ∃ j V, Rel E f j V ∧ E x V

def stagesUnionAt {n} (f I : Fin n) : Formula n :=
  .all (.iff (.member 0 I.succ) (((relAt f.succ.succ.succ 1 0).and
    (.member 2 0)).exists_.exists_))

theorem realize_stagesUnionAt {n} (f I : Fin n) (v : Fin n → M) :
    Realize E (stagesUnionAt f I) v ↔ StagesUnion E (v f) (v I) := by
  simp only [stagesUnionAt,Realize,realize_iff,realize_exists,realize_and,realize_relAt,StagesUnion]
  rfl

theorem union_of_stages (hz : ZFModel E) {f w : M} (hf : IsFunctionOn E f w) :
    StagesUnion E f (union hz (fullRange hz hf)) := by
  intro x
  rw [mem_union hz]
  constructor
  · rintro ⟨V,hV,hx⟩
    obtain ⟨j,hj⟩ := (isRange_fullRange hz hf V).mp hV
    exact ⟨j,V,hj,hx⟩
  · rintro ⟨j,V,hj,hx⟩
    exact ⟨V,(isRange_fullRange hz hf V).mpr ⟨j,hj⟩,hx⟩

theorem stagesUnion_eq (hz : ZFModel E) {f w I : M} (hf : IsFunctionOn E f w) :
    StagesUnion E f I ↔ I = union hz (fullRange hz hf) :=
  ⟨fun h => hz.extensionality I _ (fun x => (h x).trans ((union_of_stages hz hf) x).symm),
    fun e => e.symm ▸ union_of_stages hz hf⟩

def GraphData (E : M → M → Prop) (I R B C : M) : Prop :=
  ∃ w H f, IsOmegaSet E w ∧ Realize E colorSetFormula (extend C Fin.elim0) ∧
    IsGraphOf E compatibleColorsFormula H C C ∧
    IsRecursion E stageStep (extend C (extend H (extend w Fin.elim0))) w f ∧
    StagesUnion E f I ∧ IsGraphOf E adjacencyFormula R I I ∧ IsGraphOf E colorReadFormula B I C

/-- Free slots are `[vertices,edges,colors,color set]`. -/
def graphDefinition : Formula 4 :=
  let codes : Formula 7 := (graphOfAt adjacencyFormula 4 3 3).and (graphOfAt colorReadFormula 5 3 6)
  let stages := ((recursionFormula stageStep).rename (extend 0 (extend 2 (extend 6 (binaryVars 1 2))))).and
    ((stagesUnionAt 0 3).and codes)
  let colorData := (colorSetFormula.rename (unaryVars 6)).and ((graphOfAt compatibleColorsFormula 1 6 6).and stages)
  ((omegaSetFormula.rename (unaryVars 2)).and colorData).exists_.exists_.exists_

set_option maxHeartbeats 900000 in
theorem graphDefinition_spec (v : Fin 4 → M) :
    Realize E graphDefinition v ↔ GraphData E (v 0) (v 1) (v 2) (v 3) := by
  simp only [graphDefinition,realize_exists,realize_and,realize_rename,
    realize_omegaSetFormula,realize_graphOfAt,realize_stagesUnionAt,GraphData]
  have h (w H f : M) :
      (fun i => extend f (extend H (extend w v)) (extend 0 (extend 2 (extend 6 (binaryVars 1 2))) i)) =
        extend f (extend w (extend (v 3) (extend H (extend w Fin.elim0)))) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    refine Fin.cases rfl (fun m => ?_) l
    exact Fin.cases rfl (fun i => Fin.elim0 i) m
  have hs (w H f : M) :
      (fun i : Fin 1 => extend f (extend H (extend w v)) (unaryVars 6 i)) =
        extend (v 3) Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  simp only [h,hs,realize_recursionFormula]
  rfl

theorem stages_witness (hz : ZFModel E) {C H f : M}
    (hf : IsRecursion E stageStep (extend C (extend H (extend (omega hz) Fin.elim0))) (omega hz) f) :
    ∀ i V, Rel E f i V → ∃ P, IsHistoryUnion E i f P ∧ IsStage E V i C P H (omega hz) := by
  intro i V hV
  obtain ⟨g,hg,hstep⟩ := hf.2 _ (functionOn_typed hz hf.1 hV) _ hV
  obtain ⟨P,hP,hV'⟩ := (stage_step_spec C H _ i g V).mp hstep
  have eq := restriction_unique hz hg (isRestriction_restrict hz f i)
  exact ⟨P,(historyUnion_restrict_iff hz i f P).mp (eq ▸ hP),hV'⟩

theorem has_graph_data (hz : ZFModel E) :
    ∃ I R B C, GraphData E I R B C ∧ (∀ I' R' B' C', GraphData E I' R' B' C' →
      I' = I ∧ R' = R ∧ B' = B ∧ C' = C) ∧ Subset E I (reservoir hz) ∧ IsFunction E B I C := by
  obtain ⟨_,g,hg⟩ := isOmegaSquared_omegaSquared hz
  let C := colors hz g
  let H := compatibility hz C
  let w := omega hz
  let a := extend C (extend H (extend w Fin.elim0))
  obtain ⟨f,hf,huniq⟩ := exists_unique_recursion hz (omega_isOrdinal hz) stageStep a
    (fun i _ h hh => step_total hz C H w i h hh)
  let I := union hz (fullRange hz hf.1)
  let R := edgeGraph hz I
  let B := colorGraph hz I C
  have hI : StagesUnion E f I := union_of_stages hz hf.1
  have hst := stages_witness hz hf
  refine ⟨I,R,B,C,⟨w,H,f,(omegaSet_iff_eq hz _).mpr rfl,(colorSet_spec hz hg _).mpr rfl,
    (graphOf_eq hz _ _ _ _).mpr rfl,hf,hI,(graphOf_eq hz _ _ _ _).mpr rfl,
    (graphOf_eq hz _ _ _ _).mpr rfl⟩,?_,?_,colorGraph_function hz hst hI⟩
  · rintro I' R' B' C' ⟨w',H',f',hw,hC,hH,hf',hI',hR,hB⟩
    have ew : w' = w := (omegaSet_iff_eq hz _).mp hw
    have eC : C' = C := (colorSet_spec hz hg _).mp hC
    subst w' C'
    have eH : H' = H := (graphOf_eq hz _ _ _ _).mp hH
    subst H'
    have ef := huniq f' hf'
    subst f'
    have eI : I' = I := (stagesUnion_eq hz hf.1).mp hI'
    subst I'
    exact ⟨rfl,(graphOf_eq hz _ _ _ _).mp hR,(graphOf_eq hz _ _ _ _).mp hB,rfl⟩
  · intro x hx
    obtain ⟨i,V,hiV,hxV⟩ := (hI x).mp hx
    have hCsub : Subset E C (reservoir hz) := fun y hy =>
      ((Classical.choose_spec (hz.separation 3 colorFormula
        (extend g (extend w (extend (empty hz) Fin.elim0))) (reservoir hz)) y).mp hy).1
    exact all_stages_in_reservoir hz hCsub hf.1 hst i V hiV x hxV


open InternalGenericInvariance (canonicalGraphEnv)

/-- A uniform choice of the actual ground graph with the bounds needed for
finite support. The defining formula contains no parameters. -/
theorem uniform_ground_graph (hz : ZFModel E) :
    ∃ I R B C, (∀ v, Realize E graphDefinition v ↔ v = canonicalGraphEnv I R B C) ∧
      Subset E I (reservoir hz) ∧ IsFunction E B I C := by
  obtain ⟨I,R,B,C,h,hu,hI,hB⟩ := has_graph_data hz
  refine ⟨I,R,B,C,?_,hI,hB⟩
  intro v
  rw [graphDefinition_spec]
  constructor
  · intro hv
    obtain ⟨eI,eR,eB,eC⟩ := hu _ _ _ _ hv
    funext i
    refine Fin.cases eI (fun j => ?_) i
    refine Fin.cases eR (fun k => ?_) j
    refine Fin.cases eB (fun l => ?_) k
    exact Fin.cases eC (fun i => Fin.elim0 i) l
  · intro he
    rw [he]
    exact h

end Boffa.InternalVertexStage
