import Boffa.InternalTransfiniteRecursion
import Boffa.InternalInfiniteCardinals

/-!
# Actual evaluation graphs for internally finite programs

An actual program graph assigns an instruction to each internal index. A
fixed standard operation formula reads that instruction and the actual
prefix history and defines its unique next result. Internal transfinite
recursion constructs the whole evaluation graph; internal natural domains
are a special case and may be externally nonstandard.

The operation's totality and uniqueness remain explicit hypotheses of this
general infrastructure. Concrete evaluators must prove them for their own
fixed operation formula. This module does not assume or establish internal
satisfaction for arbitrary formulas, nor any manuscript evaluation claim.
-/

namespace Boffa.InternalProgramEvaluation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionRestrictions InternalFunctionUpdates InternalUnboundedFunctions InternalOrdinals
  InternalOmega InternalBoundedRecursion InternalTransfiniteRecursion

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Operation slots are `[instruction,history,result,parameters]`. -/
def Operation {k : ℕ} (E : M → M → Prop) (op : Formula (k + 3))
    (params : Fin k → M) (inst history result : M) : Prop :=
  Realize E op (extend inst (extend history (extend result params)))

/-- Read `[instruction,history,result,parameters]` in the step body's
`[instruction,index,history,result,program,parameters]` scope. -/
def operationVars {k : ℕ} : Fin (k + 3) → Fin (k + 5) :=
  Fin.cases 0 (Fin.cases 2 (Fin.cases 3
    (fun i => i.succ.succ.succ.succ.succ)))

theorem operation_valuation {k : ℕ} (inst i h y p : M) (params : Fin k → M) :
    (fun j => extend inst (extend i (extend h (extend y (extend p params))))
      (operationVars j)) = extend inst (extend h (extend y params)) := by
  funext j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  exact Fin.cases rfl (fun _ => rfl) j

/-- Slots `[index,history,result,program,parameters]`. -/
def stepFormula {k : ℕ} (op : Formula (k + 3)) : Formula (k + 4) :=
  ((relAt 4 1 0).and (op.rename operationVars)).exists_

theorem realize_stepFormula {k : ℕ} (op : Formula (k + 3))
    (params : Fin k → M) (p i h y : M) :
    Realize E (stepFormula op) (extend i (extend h (extend y (extend p params)))) ↔
      ∃ inst : M, Rel E p i inst ∧ Operation E op params inst h y := by
  simp only [stepFormula, realize_exists, realize_and, realize_relAt,
    realize_rename, operation_valuation, Operation]
  rfl

/-- The program is an actual total functional graph and its evaluation is
an actual recursion graph. No output bound is assumed. -/
def IsEvaluation {k : ℕ} (E : M → M → Prop) (op : Formula (k + 3))
    (params : Fin k → M) (p n f : M) : Prop :=
  IsFunctionOn E p n ∧ IsRecursion E (stepFormula op) (extend p params) n f

/-- Fixed slots `[evaluation,length,program,parameters]`. -/
def evaluationFormula {k : ℕ} (op : Formula (k + 3)) : Formula (k + 3) :=
  (functionOnAt 2 1).and (recursionFormula (stepFormula op))

theorem realize_evaluationFormula {k : ℕ} (op : Formula (k + 3))
    (params : Fin k → M) (p n f : M) :
    Realize E (evaluationFormula op) (extend f (extend n (extend p params))) ↔
      IsEvaluation E op params p n f := by
  simp only [evaluationFormula, realize_and, realize_functionOnAt,
    realize_recursionFormula, IsEvaluation]
  rfl

/-- The operational meaning uses the actual restriction of the completed
graph to all earlier internal indices. -/
theorem evaluation_iff (hZF : ZFModel E) {k : ℕ} (op : Formula (k + 3))
    (params : Fin k → M) (p n f : M) :
    IsEvaluation E op params p n f ↔
      IsFunctionOn E p n ∧ IsFunctionOn E f n ∧
        ∀ i y : M, E i n → Rel E f i y →
          ∃ inst : M, Rel E p i inst ∧
            Operation E op params inst (restrict hZF f i) y := by
  unfold IsEvaluation IsRecursion
  rw [recurrence_iff_restrict hZF]
  simp only [Step, realize_stepFormula]

/-- Exactly the operation hypothesis used by recursion. It is a premise
about the supplied fixed formula, not a claimed concrete evaluator. -/
def TotalOnProgram {k : ℕ} (E : M → M → Prop) (op : Formula (k + 3))
    (params : Fin k → M) (p n : M) : Prop :=
  ∀ i : M, E i n → ∀ inst : M, Rel E p i inst →
    ∀ h : M, IsFunctionOn E h i → ∃! y : M, Operation E op params inst h y

theorem total_step {k : ℕ} {op : Formula (k + 3)} {params : Fin k → M}
    {p n : M} (hp : IsFunctionOn E p n)
    (hop : TotalOnProgram E op params p n) :
    ∀ i : M, E i n → ∀ h : M, IsFunctionOn E h i →
      ∃! y : M, Step E (stepFormula op) (extend p params) i h y := by
  intro i hi h hh
  obtain ⟨inst, hip⟩ := hp.2.2 i hi
  obtain ⟨y, hy, huniq⟩ := hop i hi inst hip h hh
  refine ⟨y, (realize_stepFormula op params p i h y).mpr ⟨inst, hip, hy⟩, ?_⟩
  intro z hz
  obtain ⟨inst', hip', hz⟩ := (realize_stepFormula op params p i h z).mp hz
  have heq : inst' = inst := hp.2.1 i inst' inst hip' hip
  subst inst'
  exact huniq z hz

/-- Internal recursion yields a unique actual evaluation graph even on an
arbitrary internal ordinal. -/
theorem exists_unique_evaluation (hZF : ZFModel E) {k : ℕ}
    (op : Formula (k + 3)) (params : Fin k → M) {p n : M}
    (hn : IsOrdinal E n) (hp : IsFunctionOn E p n)
    (hop : TotalOnProgram E op params p n) :
    ∃! f : M, IsEvaluation E op params p n f := by
  obtain ⟨f, hf, huniq⟩ := exists_unique_recursion hZF hn
    (stepFormula op) (extend p params) (total_step hp hop)
  exact ⟨f, ⟨hp, hf⟩, fun g hg => huniq g hg.2⟩

/-- No external standardness is required of the internal natural length. -/
theorem exists_unique_finite_evaluation (hZF : ZFModel E) {k : ℕ}
    (op : Formula (k + 3)) (params : Fin k → M) {p n : M}
    (hn : IsNatural E n) (hp : IsFunctionOn E p n)
    (hop : TotalOnProgram E op params p n) :
    ∃! f : M, IsEvaluation E op params p n f :=
  exists_unique_evaluation hZF op params
    (natural_isOrdinal hZF ((mem_omega hZF n).mpr hn)) hp hop

theorem evaluation_unique (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n f g : M}
    (hn : IsOrdinal E n) (hop : TotalOnProgram E op params p n)
    (hf : IsEvaluation E op params p n f) (hg : IsEvaluation E op params p n g) :
    f = g := recursion_unique hZF hn (total_step hf.1 hop) hf.2 hg.2

/-- A named actual evaluation graph chosen from the proved unique existence. -/
noncomputable def evaluationGraph (hZF : ZFModel E) {k : ℕ}
    (op : Formula (k + 3)) (params : Fin k → M) {p n : M}
    (hn : IsOrdinal E n) (hp : IsFunctionOn E p n)
    (hop : TotalOnProgram E op params p n) : M :=
  Classical.choose (exists_unique_evaluation hZF op params hn hp hop)

theorem isEvaluation_evaluationGraph (hZF : ZFModel E) {k : ℕ}
    (op : Formula (k + 3)) (params : Fin k → M) {p n : M}
    (hn : IsOrdinal E n) (hp : IsFunctionOn E p n)
    (hop : TotalOnProgram E op params p n) :
    IsEvaluation E op params p n (evaluationGraph hZF op params hn hp hop) :=
  (Classical.choose_spec (exists_unique_evaluation hZF op params hn hp hop)).1

theorem isEvaluation_iff_eq (hZF : ZFModel E) {k : ℕ}
    (op : Formula (k + 3)) (params : Fin k → M) {p n : M}
    (hn : IsOrdinal E n) (hp : IsFunctionOn E p n)
    (hop : TotalOnProgram E op params p n) (f : M) :
    IsEvaluation E op params p n f ↔ f = evaluationGraph hZF op params hn hp hop :=
  ⟨fun hf => evaluation_unique hZF hn hop hf
    (isEvaluation_evaluationGraph hZF op params hn hp hop),
    fun hf => hf.symm ▸ isEvaluation_evaluationGraph hZF op params hn hp hop⟩

/-- Evaluation of an earlier segment is the actual restriction of the full
evaluation, while its program is restricted to the same segment. -/
theorem evaluation_restrict (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n f d : M}
    (hd : IsOrdinal E d) (hdn : Subset E d n)
    (hf : IsEvaluation E op params p n f) :
    IsEvaluation E op params (restrict hZF p d) d (restrict hZF f d) := by
  have hlaw := (evaluation_iff hZF op params p n f).mp hf
  apply (evaluation_iff hZF op params _ _ _).mpr
  refine ⟨functionOn_restrict hZF hlaw.1 hdn,
    functionOn_restrict hZF hlaw.2.1 hdn, ?_⟩
  intro i y hi hiy
  obtain ⟨inst, hip, hop⟩ := hlaw.2.2 i y (hdn i hi)
    ((rel_restrict hZF f d i y).mp hiy).1
  refine ⟨inst, (rel_restrict hZF p d i inst).mpr ⟨hip, hi⟩, ?_⟩
  rw [restrict_restrict_of_subset hZF (hd.1 i hi)]
  exact hop

/-- Local operation totality is inherited by an actual program prefix. -/
theorem totalOnProgram_restrict (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n d : M}
    (hdn : Subset E d n) (hop : TotalOnProgram E op params p n) :
    TotalOnProgram E op params (restrict hZF p d) d := by
  intro i hi inst hip h hh
  exact hop i (hdn i hi) inst ((rel_restrict hZF p d i inst).mp hip).1 h hh

/-- Programs with the same actual graph on a domain have the same evaluation. -/
theorem evaluation_program_congr (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p q n f : M}
    (hq : IsFunctionOn E q n)
    (hpq : ∀ i inst : M, E i n → (Rel E p i inst ↔ Rel E q i inst))
    (hf : IsEvaluation E op params p n f) : IsEvaluation E op params q n f := by
  have hlaw := (evaluation_iff hZF op params p n f).mp hf
  apply (evaluation_iff hZF op params q n f).mpr
  refine ⟨hq, hlaw.2.1, ?_⟩
  intro i y hi hiy
  obtain ⟨inst, hip, hop⟩ := hlaw.2.2 i y hi hiy
  exact ⟨inst, (hpq i inst hi).mp hip, hop⟩

/-- An actual program extension preserves the whole earlier evaluation
segment, including every externally nonstandard earlier position. -/
theorem evaluation_prefix_eq (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p q n m f g : M}
    (hn : IsOrdinal E n) (hnm : Subset E n m)
    (hpq : IsRestriction E p q n) (hop : TotalOnProgram E op params p n)
    (hf : IsEvaluation E op params p n f) (hg : IsEvaluation E op params q m g) :
    f = restrict hZF g n := by
  have hprefix := evaluation_restrict hZF hn hnm hg
  have hp : p = restrict hZF q n := (isRestriction_iff_eq hZF p q n).mp hpq
  rw [← hp] at hprefix
  exact evaluation_unique hZF hn hop hf hprefix

theorem evaluation_prefix_subset (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p q n m f g : M}
    (hn : IsOrdinal E n) (hnm : Subset E n m)
    (hpq : IsRestriction E p q n) (hop : TotalOnProgram E op params p n)
    (hf : IsEvaluation E op params p n f) (hg : IsEvaluation E op params q m g) :
    Subset E f g := by
  rw [evaluation_prefix_eq hZF hn hnm hpq hop hf hg]
  exact restrict_subset hZF g n

/-- Each internal program index has a unique represented value. The fixed
operation is applied to its instruction and its actual complete history. -/
theorem evaluation_value (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n f i : M}
    (hf : IsEvaluation E op params p n f) (hi : E i n) :
    ∃! y : M, Rel E f i y ∧
      ∃ inst : M, Rel E p i inst ∧ Operation E op params inst (restrict hZF f i) y := by
  have hlaw := (evaluation_iff hZF op params p n f).mp hf
  obtain ⟨y, hiy⟩ := hlaw.2.1.2.2 i hi
  exact ⟨y, ⟨hiy, hlaw.2.2 i y hi hiy⟩,
    fun z hz => hlaw.2.1.2.1 i z y hz.1 hiy⟩

/-- The output-at-index predicate quantifies over an actual evaluation graph. -/
def EvaluatesAt {k : ℕ} (E : M → M → Prop) (op : Formula (k + 3))
    (params : Fin k → M) (p n i y : M) : Prop :=
  ∃ f : M, IsEvaluation E op params p n f ∧ Rel E f i y

/-- In `[f,p,n,i,y,parameters]`, select `[f,n,p,parameters]`. -/
def outputEvaluationVars {k : ℕ} : Fin (k + 3) → Fin (k + 5) :=
  Fin.cases 0 (Fin.cases 2 (Fin.cases 1
    (fun j => j.succ.succ.succ.succ.succ)))

theorem outputEvaluation_valuation {k : ℕ} (f p n i y : M) (params : Fin k → M) :
    (fun j => extend f (extend p (extend n (extend i (extend y params))))
      (outputEvaluationVars j)) = extend f (extend n (extend p params)) := by
  funext j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  exact Fin.cases rfl (fun _ => rfl) j

/-- Fixed slots `[program,length,index,value,parameters]`. -/
def outputFormula {k : ℕ} (op : Formula (k + 3)) : Formula (k + 4) :=
  (((evaluationFormula op).rename outputEvaluationVars).and (relAt 0 3 4)).exists_

theorem realize_outputFormula {k : ℕ} (op : Formula (k + 3))
    (params : Fin k → M) (p n i y : M) :
    Realize E (outputFormula op) (extend p (extend n (extend i (extend y params)))) ↔
      EvaluatesAt E op params p n i y := by
  simp only [outputFormula, realize_exists, realize_and, realize_rename,
    outputEvaluation_valuation, realize_evaluationFormula, realize_relAt, EvaluatesAt]
  rfl

theorem evaluatesAt_iff_rel (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n f i y : M}
    (hn : IsOrdinal E n) (hop : TotalOnProgram E op params p n)
    (hf : IsEvaluation E op params p n f) :
    EvaluatesAt E op params p n i y ↔ Rel E f i y := by
  constructor
  · rintro ⟨g, hg, hiy⟩
    exact evaluation_unique hZF hn hop hg hf ▸ hiy
  · intro hiy
    exact ⟨f, hf, hiy⟩

theorem evaluatesAt_typed (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n i y : M}
    (h : EvaluatesAt E op params p n i y) : E i n := by
  obtain ⟨f, hf, hiy⟩ := h
  exact functionOn_typed hZF hf.2.1 hiy

theorem exists_unique_evaluatesAt (hZF : ZFModel E) {k : ℕ}
    (op : Formula (k + 3)) (params : Fin k → M) {p n i : M}
    (hn : IsOrdinal E n) (hp : IsFunctionOn E p n)
    (hop : TotalOnProgram E op params p n) (hi : E i n) :
    ∃! y : M, EvaluatesAt E op params p n i y := by
  obtain ⟨f, hf, _⟩ := exists_unique_evaluation hZF op params hn hp hop
  obtain ⟨y, hiy⟩ := hf.2.1.2.2 i hi
  refine ⟨y, ⟨f, hf, hiy⟩, ?_⟩
  intro z hz
  exact hf.2.1.2.1 i z y ((evaluatesAt_iff_rel hZF hn hop hf).mp hz) hiy

/-- The final output of a nonempty successor-length program is its value at
the unique predecessor of the length. -/
def FinalOutput {k : ℕ} (E : M → M → Prop) (op : Formula (k + 3))
    (params : Fin k → M) (p n y : M) : Prop :=
  ∃ i : M, IsSuccessor E n i ∧ EvaluatesAt E op params p n i y

/-- In `[index,program,length,value,parameters]`, select
`[program,length,index,value,parameters]`. -/
def finalOutputVars {k : ℕ} : Fin (k + 4) → Fin (k + 4) :=
  Fin.cases 1 (Fin.cases 2 (Fin.cases 0 (Fin.cases 3
    (fun j => j.succ.succ.succ.succ))))

theorem finalOutput_valuation {k : ℕ} (i p n y : M) (params : Fin k → M) :
    (fun j => extend i (extend p (extend n (extend y params))) (finalOutputVars j)) =
      extend p (extend n (extend i (extend y params))) := by
  funext j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  exact Fin.cases rfl (fun _ => rfl) j

/-- One fixed formula for all internal program lengths. Its slots are
`[program,length,value,parameters]`; the length is data, not formula size. -/
def finalOutputFormula {k : ℕ} (op : Formula (k + 3)) : Formula (k + 3) :=
  ((successorAt 2 0).and ((outputFormula op).rename finalOutputVars)).exists_

theorem realize_finalOutputFormula {k : ℕ} (op : Formula (k + 3))
    (params : Fin k → M) (p n y : M) :
    Realize E (finalOutputFormula op) (extend p (extend n (extend y params))) ↔
      FinalOutput E op params p n y := by
  simp only [finalOutputFormula, realize_exists, realize_and, realize_successorAt,
    realize_rename, finalOutput_valuation, realize_outputFormula, FinalOutput]
  rfl

theorem finalOutput_unique (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n y z : M}
    (hn : IsOrdinal E n) (hop : TotalOnProgram E op params p n)
    (hy : FinalOutput E op params p n y) (hz : FinalOutput E op params p n z) : y = z := by
  obtain ⟨i, hni, hiy⟩ := hy
  obtain ⟨j, hnj, hjz⟩ := hz
  have hin := evaluatesAt_typed hZF hiy
  have hsucc : succ hZF i = succ hZF j :=
    ((isSuccessor_iff hZF n i).mp hni).symm.trans ((isSuccessor_iff hZF n j).mp hnj)
  have hij := InternalInfiniteCardinals.ordinal_succ_injective hZF (isOrdinal_of_mem hn hin) hsucc
  subst j
  obtain ⟨f, hf, hfy⟩ := hiy
  exact hf.2.1.2.1 i y z hfy ((evaluatesAt_iff_rel hZF hn hop hf).mp hjz)

/-- Every nonempty internally finite program has one actual final output. -/
theorem exists_unique_finalOutput (hZF : ZFModel E) {k : ℕ}
    (op : Formula (k + 3)) (params : Fin k → M) {p n : M}
    (hn : IsNatural E n) (hne : n ≠ empty hZF) (hp : IsFunctionOn E p n)
    (hop : TotalOnProgram E op params p n) :
    ∃! y : M, FinalOutput E op params p n y := by
  have hnω := (mem_omega hZF n).mpr hn
  have hnord := natural_isOrdinal hZF hnω
  rcases natural_eq_empty_or_succ hZF hnω with hzero | ⟨i, _, hni⟩
  · exact False.elim (hne hzero)
  · have hin : E i n := hni.symm ▸ (mem_succ hZF i i).mpr (Or.inr rfl)
    obtain ⟨y, hiy, _⟩ := exists_unique_evaluatesAt hZF op params hnord hp hop hin
    refine ⟨y, ⟨i, (isSuccessor_iff hZF n i).mpr hni, hiy⟩, ?_⟩
    intro z hz
    exact finalOutput_unique hZF hnord hop hz ⟨i, (isSuccessor_iff hZF n i).mpr hni, hiy⟩

/-- The empty program has no last-instruction output. -/
theorem not_finalOutput_empty (hZF : ZFModel E) {k : ℕ}
    (op : Formula (k + 3)) (params : Fin k → M) (p y : M) :
    ¬ FinalOutput E op params p (empty hZF) y := by
  rintro ⟨i, _, hi⟩
  exact mem_empty hZF i (evaluatesAt_typed hZF hi)

/-- The empty program has the actual empty evaluation graph. -/
theorem evaluation_empty (hZF : ZFModel E) {k : ℕ}
    (op : Formula (k + 3)) (params : Fin k → M) :
    IsEvaluation E op params (empty hZF) (empty hZF) (empty hZF) := by
  have hf := functionOn_of_function (isFunction_empty hZF (empty hZF))
  apply (evaluation_iff hZF op params _ _ _).mpr
  exact ⟨hf, hf, fun i _ hi _ => False.elim (mem_empty hZF i hi)⟩

/-- Appending one instruction leaves exactly the old program on its old domain. -/
theorem program_update_prefix (hZF : ZFModel E) {p n inst : M}
    (hp : IsFunctionOn E p n) : IsRestriction E p (update hZF p n inst) n := by
  obtain ⟨B, hpB⟩ := functionOn_bound hZF hp
  apply (isRestriction_iff_eq hZF _ _ _).mpr
  exact (restrict_update_at_domain hZF hpB.1.1).symm

/-- A proved operation result extends an actual evaluation by one actual
instruction and one actual value. Earlier prefix histories are unchanged. -/
theorem evaluation_update (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n f inst y : M}
    (hn : IsOrdinal E n) (hf : IsEvaluation E op params p n f)
    (hy : Operation E op params inst f y) :
    IsEvaluation E op params (update hZF p n inst) (succ hZF n) (update hZF f n y) := by
  have hlaw := (evaluation_iff hZF op params p n f).mp hf
  have hp' := functionOn_update hZF hlaw.1 (not_mem_self hZF n) (b := inst)
  have hf' := functionOn_update hZF hlaw.2.1 (not_mem_self hZF n) (b := y)
  apply (evaluation_iff hZF op params _ _ _).mpr
  refine ⟨hp', hf', ?_⟩
  intro i z hi hiz
  rcases (mem_succ hZF i n).mp hi with hin | hin
  · have hiz' : Rel E f i z := by
      rcases (rel_update hZF f n y i z).mp hiz with hold | ⟨heq, _⟩
      · exact hold
      · exact False.elim (not_mem_self hZF n (heq ▸ hin))
    obtain ⟨inst', hip, hop⟩ := hlaw.2.2 i z hin hiz'
    refine ⟨inst', rel_mono (update_extends hZF p n inst) hip, ?_⟩
    rw [restrict_update_before_domain hZF hn hin]
    exact hop
  · subst i
    have hzy : z = y := hf'.2.1 n z y hiz (rel_update_at hZF f n y)
    subst z
    obtain ⟨B, hfB⟩ := functionOn_bound hZF hlaw.2.1
    refine ⟨inst, rel_update_at hZF p n inst, ?_⟩
    rw [restrict_update_at_domain hZF hfB.1.1]
    exact hy

/-- Totality for the enlarged program follows from old totality and the
new instruction's totality on every actual history of the new length. -/
theorem totalOnProgram_update (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n inst : M}
    (hp : IsFunctionOn E p n) (hop : TotalOnProgram E op params p n)
    (hnext : ∀ h : M, IsFunctionOn E h n → ∃! y : M, Operation E op params inst h y) :
    TotalOnProgram E op params (update hZF p n inst) (succ hZF n) := by
  intro i hi inst' hip h hh
  rcases (mem_succ hZF i n).mp hi with hin | hin
  · have hip' : Rel E p i inst' := by
      rcases (rel_update hZF p n inst i inst').mp hip with hold | ⟨heq, _⟩
      · exact hold
      · exact False.elim (not_mem_self hZF n (heq ▸ hin))
    exact hop i hin inst' hip' h hh
  · subst i
    have hp' := functionOn_update hZF hp (not_mem_self hZF n) (b := inst)
    have heq := hp'.2.1 n inst' inst hip (rel_update_at hZF p n inst)
    subst inst'
    exact hnext h hh

/-- Any evaluation of a one-instruction program extension has exactly the
old evaluation as its earlier history. -/
theorem evaluation_update_restrict (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n f g inst : M}
    (hn : IsOrdinal E n) (hop : TotalOnProgram E op params p n)
    (hf : IsEvaluation E op params p n f)
    (hg : IsEvaluation E op params (update hZF p n inst) (succ hZF n) g) :
    restrict hZF g n = f :=
  (evaluation_prefix_eq hZF hn
    (fun i hi => (mem_succ hZF i n).mpr (Or.inl hi))
    (program_update_prefix hZF hf.1) hop hf hg).symm

/-- The appended node has a unique value, obtained by applying its operation
to the whole old evaluation graph, rather than a truncated external history. -/
theorem evaluation_update_value (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n f g inst : M}
    (hn : IsOrdinal E n) (hop : TotalOnProgram E op params p n)
    (hf : IsEvaluation E op params p n f)
    (hg : IsEvaluation E op params (update hZF p n inst) (succ hZF n) g) :
    ∃! y : M, Rel E g n y ∧ Operation E op params inst f y := by
  obtain ⟨y, ⟨hny, inst', hni, hy⟩, _⟩ :=
    evaluation_value hZF hg ((mem_succ hZF n n).mpr (Or.inr rfl))
  have hi : inst' = inst := hg.1.2.1 n inst' inst hni (rel_update_at hZF p n inst)
  subst inst'
  rw [evaluation_update_restrict hZF hn hop hf hg] at hy
  exact ⟨y, ⟨hny, hy⟩, fun z hz => hg.2.1.2.1 n z y hz.1 hny⟩

/-- Concrete one-instruction construction with its exact old history and
its represented new operation value. -/
theorem exists_evaluation_update (hZF : ZFModel E) {k : ℕ}
    {op : Formula (k + 3)} {params : Fin k → M} {p n f inst : M}
    (hn : IsOrdinal E n) (hf : IsEvaluation E op params p n f)
    (hnext : ∃ y : M, Operation E op params inst f y) :
    ∃ g y : M, IsEvaluation E op params (update hZF p n inst) (succ hZF n) g ∧
      IsRestriction E f g n ∧ Rel E g n y ∧ Operation E op params inst f y := by
  obtain ⟨y, hy⟩ := hnext
  exact ⟨update hZF f n y, y, evaluation_update hZF hn hf hy,
    program_update_prefix hZF hf.2.1, rel_update_at hZF f n y, hy⟩

end Boffa.InternalProgramEvaluation
