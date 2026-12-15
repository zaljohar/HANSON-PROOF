import Boffa.InternalTermValues

/-!
# Concrete evaluation of actual finite stage-operation programs

Each instruction reads only an actual earlier history. Its unique output
is proved from the concrete leaf or stage-operation rule. Thus the general
recursor's totality hypothesis is discharged for every valid program.
This evaluator does not yet restrict seed leaves to manuscript row data.
-/

namespace Boffa.InternalTermEvaluation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFormulaCodes InternalFiniteSequences InternalOrdinals InternalOmega
  InternalFunctionUpdates InternalFunctionRestrictions InternalUnboundedFunctions
  InternalTermInstructions InternalTermValues

universe u
variable {M : Type u} {E : M → M → Prop}

def StepValue (E : M → M → Prop) (A B inst h z : M) : Prop :=
  (∃ x : M, Leaf E inst x ∧ E x B ∧ z = x) ∨
  (∃ α e r s : M, Apply E inst α e r ∧ Values E h r s ∧
    InternalDefinableOperation.Value E A α e s z)

/-- Slots `[inst,h,z,A,B]`. -/
def operationFormula : Formula 5 :=
  (((leafAt 1 0).and ((Formula.member 0 5).and (Formula.equal 3 0))).exists_).or
    (((applyAt 4 3 2 1).and ((valuesAt 5 1 0).and
      (InternalDefinableOperation.valueAt 7 3 2 0 6))).exists_.exists_.exists_.exists_)

@[simp] theorem realize_operationFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E operationFormula env ↔
      StepValue E (env 3) (env 4) (env 0) (env 1) (env 2) := by
  simp only [operationFormula, realize_or, realize_exists, realize_and,
    realize_leafAt, realize_applyAt, realize_valuesAt,
    InternalDefinableOperation.realize_valueAt, Realize, StepValue]
  rfl

def parameters (A B : M) : Fin 2 → M := extend A (extend B Fin.elim0)

theorem operation_iff (A B inst h z : M) :
    InternalProgramEvaluation.Operation E operationFormula (parameters A B) inst h z ↔
      StepValue E A B inst h z := by
  rw [InternalProgramEvaluation.Operation, realize_operationFormula]
  rfl

theorem step_unique (hZF : ZFModel E) {A B inst h z w : M}
    (hz : StepValue E A B inst h z) (hw : StepValue E A B inst h w) : z = w := by
  rcases hz with ⟨x, hx, _, rfl⟩ | ⟨α, e, r, s, hi, hs, hz⟩
  · rcases hw with ⟨y, hy, _, rfl⟩ | ⟨α, e, r, s, hi, _, _⟩
    · exact leaf_unique hZF hx hy
    · exact False.elim (leaf_not_apply hZF hx hi)
  · rcases hw with ⟨x, hx, _, _⟩ | ⟨β, d, q, t, hj, ht, hw⟩
    · exact False.elim (leaf_not_apply hZF hx hi)
    · obtain ⟨rfl, rfl, rfl⟩ := apply_unique hZF hi hj
      have hst := values_unique hZF hs ht
      subst t
      exact InternalDefinableOperation.value_unique hZF hz hw

theorem exists_unique_step (hZF : ZFModel E) (A : M) {B i inst h : M}
    (hi : ValidAt E B i inst) (hh : IsFunctionOn E h i) :
    ∃! z : M, StepValue E A B inst h z := by
  rcases hi with ⟨x, hx, hxB⟩ | ⟨α, e, r, hi, _, _, m, _, hr⟩
  · exact ⟨x, Or.inl ⟨x, hx, hxB, rfl⟩,
      fun z hz => step_unique hZF hz (Or.inl ⟨x, hx, hxB, rfl⟩)⟩
  · obtain ⟨s, hs, _⟩ := exists_unique_values hZF hr hh
    obtain ⟨z, hz, _⟩ := InternalDefinableOperation.exists_unique_value hZF A α e s
    exact ⟨z, Or.inr ⟨α, e, r, s, hi, hs, hz⟩,
      fun w hw => step_unique hZF hw (Or.inr ⟨α, e, r, s, hi, hs, hz⟩)⟩

theorem totalOnProgram (hZF : ZFModel E) (A : M) {B p n : M}
    (hp : InternalTermInstructions.IsProgram E B p n) :
    InternalProgramEvaluation.TotalOnProgram E operationFormula (parameters A B) p n := by
  intro i _ inst hip h hh
  obtain ⟨z, hz, hu⟩ := exists_unique_step hZF A (hp.2.2 i inst hip) hh
  exact ⟨z, (operation_iff A B inst h z).mpr hz,
    fun w hw => hu w ((operation_iff A B inst h w).mp hw)⟩

def IsEvaluation (E : M → M → Prop) (A B p n f : M) : Prop :=
  InternalTermInstructions.IsProgram E B p n ∧
    InternalProgramEvaluation.IsEvaluation E operationFormula (parameters A B) p n f

def evaluationFormula : Formula 5 :=
  (programAt 1 2 3).and
    ((InternalProgramEvaluation.evaluationFormula operationFormula).rename
      (InternalDefinabilityHierarchy.fiveVars 4 3 2 0 1))

@[simp] theorem realize_evaluationFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E evaluationFormula env ↔
      IsEvaluation E (env 0) (env 1) (env 2) (env 3) (env 4) := by
  simp only [evaluationFormula, realize_and,
    InternalTermInstructions.realize_programAt, realize_rename]
  have he : (fun i => env (InternalDefinabilityHierarchy.fiveVars 4 3 2 0 1 i)) =
      extend (env 4) (extend (env 3) (extend (env 2) (parameters (env 0) (env 1)))) := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => ?_) i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [he, InternalProgramEvaluation.realize_evaluationFormula]
  rfl

def evaluationAt {n : ℕ} (A B p m f : Fin n) : Formula n :=
  evaluationFormula.rename (InternalDefinabilityHierarchy.fiveVars A B p m f)

@[simp] theorem realize_evaluationAt (E : M → M → Prop) {n : ℕ}
    (A B p m f : Fin n) (env : Fin n → M) :
    Realize E (evaluationAt A B p m f) env ↔
      IsEvaluation E (env A) (env B) (env p) (env m) (env f) := by
  simp only [evaluationAt, realize_rename, realize_evaluationFormula]
  rfl

theorem exists_unique_evaluation (hZF : ZFModel E) (A : M) {B p n : M}
    (hp : InternalTermInstructions.IsProgram E B p n) :
    ∃! f : M, IsEvaluation E A B p n f := by
  obtain ⟨f, hf, hu⟩ := InternalProgramEvaluation.exists_unique_finite_evaluation hZF
    operationFormula (parameters A B) hp.1 hp.2.1 (totalOnProgram hZF A hp)
  exact ⟨f, ⟨hp, hf⟩, fun g hg => hu g hg.2⟩

theorem evaluation_unique (hZF : ZFModel E) {A B p n f g : M}
    (hf : IsEvaluation E A B p n f) (hg : IsEvaluation E A B p n g) : f = g :=
  InternalProgramEvaluation.evaluation_unique hZF (program_ordinal hZF hf.1)
    (totalOnProgram hZF A hf.1) hf.2 hg.2

def NodeValue (E : M → M → Prop) (A B p n i x : M) : Prop :=
  ∃ f : M, IsEvaluation E A B p n f ∧ Rel E f i x

/-- Slots `[A,B,p,n,i,x]`. -/
def nodeValueFormula : Formula 6 :=
  ((evaluationAt 1 2 3 4 0).and (relAt 0 5 6)).exists_

@[simp] theorem realize_nodeValueFormula (E : M → M → Prop) (env : Fin 6 → M) :
    Realize E nodeValueFormula env ↔
      NodeValue E (env 0) (env 1) (env 2) (env 3) (env 4) (env 5) := by
  simp only [nodeValueFormula, realize_exists, realize_and,
    realize_evaluationAt, realize_relAt, NodeValue]
  rfl

def sixVars {n : ℕ} (a b c d e f : Fin n) : Fin 6 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (Fin.cases f Fin.elim0)))))

def nodeValueAt {n : ℕ} (A B p m i x : Fin n) : Formula n :=
  nodeValueFormula.rename (sixVars A B p m i x)

@[simp] theorem realize_nodeValueAt (E : M → M → Prop) {n : ℕ}
    (A B p m i x : Fin n) (env : Fin n → M) :
    Realize E (nodeValueAt A B p m i x) env ↔
      NodeValue E (env A) (env B) (env p) (env m) (env i) (env x) := by
  simp only [nodeValueAt, realize_rename, realize_nodeValueFormula]
  rfl

theorem nodeValue_iff_rel (hZF : ZFModel E) {A B p n f : M}
    (hf : IsEvaluation E A B p n f) (i x : M) :
    NodeValue E A B p n i x ↔ Rel E f i x := by
  constructor
  · rintro ⟨g, hg, hix⟩
    exact evaluation_unique hZF hg hf ▸ hix
  · exact fun hix => ⟨f, hf, hix⟩

theorem exists_unique_nodeValue (hZF : ZFModel E) (A : M) {B p n i : M}
    (hp : InternalTermInstructions.IsProgram E B p n) (hi : E i n) :
    ∃! x : M, NodeValue E A B p n i x := by
  obtain ⟨f, hf, _⟩ := exists_unique_evaluation hZF A hp
  obtain ⟨x, hix⟩ := hf.2.2.1.2.2 i hi
  exact ⟨x, ⟨f, hf, hix⟩, fun y hy =>
    hf.2.2.1.2.1 i y x ((nodeValue_iff_rel hZF hf i y).mp hy) hix⟩

theorem nodeValue_typed (hZF : ZFModel E) {A B p n i x : M}
    (hx : NodeValue E A B p n i x) : E i n := by
  obtain ⟨f, hf, hix⟩ := hx
  exact functionOn_typed hZF hf.2.2.1 hix

end Boffa.InternalTermEvaluation
