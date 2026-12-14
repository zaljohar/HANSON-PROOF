import Boffa.InternalTermSubstitution

/-!
# Fixed evaluation with a separate actual finite seed table

The symbolic program contains leaf indices; their values are supplied by
one actual table. A unique actual substitution program feeds the already
proved concrete evaluator. Both substitution and evaluation are fixed
standard formulas. This does not assert that the seed table is old.
-/

namespace Boffa.InternalParameterizedTerms

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFormulaCodes InternalFiniteSequences InternalOrdinals InternalOmega
  InternalFunctionUpdates InternalFunctionRestrictions InternalUnboundedFunctions
  InternalTermInstructions InternalTermSubstitution

universe u
variable {M : Type u} {E : M → M → Prop}

theorem program_seed_mono {B C p n : M}
    (hp : InternalTermInstructions.IsProgram E B p n) (hBC : Subset E B C) :
    InternalTermInstructions.IsProgram E C p n := by
  refine ⟨hp.1, hp.2.1, ?_⟩
  intro i inst hip
  rcases hp.2.2 i inst hip with ⟨x, hx, hxB⟩ | h
  · exact Or.inl ⟨x, hx, hBC x hxB⟩
  · exact Or.inr h

theorem step_seed_mono {A B C inst h z : M}
    (hz : InternalTermEvaluation.StepValue E A B inst h z) (hBC : Subset E B C) :
    InternalTermEvaluation.StepValue E A C inst h z := by
  rcases hz with ⟨x, hx, hxB, rfl⟩ | h
  · exact Or.inl ⟨_, hx, hBC _ hxB, rfl⟩
  · exact Or.inr h

theorem evaluation_seed_mono (hZF : ZFModel E) {A B C p n f : M}
    (hf : InternalTermEvaluation.IsEvaluation E A B p n f) (hBC : Subset E B C) :
    InternalTermEvaluation.IsEvaluation E A C p n f := by
  refine ⟨program_seed_mono hf.1 hBC, ?_⟩
  have hlaw := (InternalProgramEvaluation.evaluation_iff hZF
    InternalTermEvaluation.operationFormula (InternalTermEvaluation.parameters A B) p n f).mp hf.2
  apply (InternalProgramEvaluation.evaluation_iff hZF
    InternalTermEvaluation.operationFormula (InternalTermEvaluation.parameters A C) p n f).mpr
  refine ⟨hlaw.1, hlaw.2.1, ?_⟩
  intro i x hi hix
  obtain ⟨inst, hip, hstep⟩ := hlaw.2.2 i x hi hix
  exact ⟨inst, hip, (InternalTermEvaluation.operation_iff A C inst _ x).mpr
    (step_seed_mono ((InternalTermEvaluation.operation_iff A B inst _ x).mp hstep) hBC)⟩

theorem nodeValue_seed_mono (hZF : ZFModel E) {A B C p n i x : M}
    (hx : InternalTermEvaluation.NodeValue E A B p n i x) (hBC : Subset E B C) :
    InternalTermEvaluation.NodeValue E A C p n i x := by
  obtain ⟨f, hf, hix⟩ := hx
  exact ⟨f, evaluation_seed_mono hZF hf hBC, hix⟩

def IsEvaluation (E : M → M → Prop) (A B m v t n f : M) : Prop :=
  IsFunction E v m B ∧ InternalTermInstructions.IsProgram E m t n ∧
    ∃ p : M, Substitution E v t p n ∧ InternalTermEvaluation.IsEvaluation E A B p n f

/-- Slots `[A,B,m,v,t,n,f]`. -/
def evaluationFormula : Formula 7 :=
  (functionFormula.rename (ternaryVars 3 2 1)).and
    ((programAt 2 4 5).and
      (((substitutionAt 4 5 0 6).and
        (InternalTermEvaluation.evaluationAt 1 2 0 6 7)).exists_))

@[simp] theorem realize_evaluationFormula (E : M → M → Prop) (env : Fin 7 → M) :
    Realize E evaluationFormula env ↔
      IsEvaluation E (env 0) (env 1) (env 2) (env 3) (env 4) (env 5) (env 6) := by
  simp only [evaluationFormula, realize_and, realize_rename, realize_functionFormula,
    InternalTermInstructions.realize_programAt, realize_exists, realize_substitutionAt,
    InternalTermEvaluation.realize_evaluationAt, IsEvaluation]
  rfl

def sevenVars {n : ℕ} (a b c d e f g : Fin n) : Fin 7 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d
    (Fin.cases e (Fin.cases f (Fin.cases g Fin.elim0))))))

def evaluationAt {k : ℕ} (A B m v t n f : Fin k) : Formula k :=
  evaluationFormula.rename (sevenVars A B m v t n f)

@[simp] theorem realize_evaluationAt (E : M → M → Prop) {k : ℕ}
    (A B m v t n f : Fin k) (env : Fin k → M) :
    Realize E (evaluationAt A B m v t n f) env ↔
      IsEvaluation E (env A) (env B) (env m) (env v) (env t) (env n) (env f) := by
  simp only [evaluationAt, realize_rename, realize_evaluationFormula]
  rfl

theorem evaluation_unique (hZF : ZFModel E) {A B m v t n f g : M}
    (hf : IsEvaluation E A B m v t n f) (hg : IsEvaluation E A B m v t n g) : f = g := by
  obtain ⟨_, _, p, hp, hf⟩ := hf
  obtain ⟨_, _, q, hq, hg⟩ := hg
  have hpq := substitution_unique hZF hp hq
  subst q
  exact InternalTermEvaluation.evaluation_unique hZF hf hg

theorem exists_unique_evaluation (hZF : ZFModel E) (A : M) {B m v t n : M}
    (hv : IsFunction E v m B) (ht : InternalTermInstructions.IsProgram E m t n) :
    ∃! f : M, IsEvaluation E A B m v t n f := by
  obtain ⟨p, hp, hvalid⟩ := exists_substitution hZF hv ht
  obtain ⟨f, hf, _⟩ := InternalTermEvaluation.exists_unique_evaluation hZF A hvalid
  exact ⟨f, ⟨hv, ht, p, hp, hf⟩,
    fun g hg => evaluation_unique hZF hg ⟨hv, ht, p, hp, hf⟩⟩

def NodeValue (E : M → M → Prop) (A B m v t n i x : M) : Prop :=
  ∃ f : M, IsEvaluation E A B m v t n f ∧ Rel E f i x

/-- Slots `[A,B,m,v,t,n,i,x]`. -/
def nodeValueFormula : Formula 8 :=
  ((evaluationAt 1 2 3 4 5 6 0).and (relAt 0 7 8)).exists_

@[simp] theorem realize_nodeValueFormula (E : M → M → Prop) (env : Fin 8 → M) :
    Realize E nodeValueFormula env ↔
      NodeValue E (env 0) (env 1) (env 2) (env 3) (env 4) (env 5) (env 6) (env 7) := by
  simp only [nodeValueFormula, realize_exists, realize_and,
    realize_evaluationAt, realize_relAt, NodeValue]
  rfl

def eightVars {n : ℕ} (a b c d e f g h : Fin n) : Fin 8 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d
    (Fin.cases e (Fin.cases f (Fin.cases g (Fin.cases h Fin.elim0)))))))

def nodeValueAt {k : ℕ} (A B m v t n i x : Fin k) : Formula k :=
  nodeValueFormula.rename (eightVars A B m v t n i x)

@[simp] theorem realize_nodeValueAt (E : M → M → Prop) {k : ℕ}
    (A B m v t n i x : Fin k) (env : Fin k → M) :
    Realize E (nodeValueAt A B m v t n i x) env ↔
      NodeValue E (env A) (env B) (env m) (env v) (env t) (env n) (env i) (env x) := by
  simp only [nodeValueAt, realize_rename, realize_nodeValueFormula]
  rfl

theorem nodeValue_iff_rel (hZF : ZFModel E) {A B m v t n f : M}
    (hf : IsEvaluation E A B m v t n f) (i x : M) :
    NodeValue E A B m v t n i x ↔ Rel E f i x := by
  constructor
  · rintro ⟨g, hg, hix⟩
    exact evaluation_unique hZF hg hf ▸ hix
  · exact fun hix => ⟨f, hf, hix⟩

theorem exists_unique_nodeValue (hZF : ZFModel E) (A : M) {B m v t n i : M}
    (hv : IsFunction E v m B) (ht : InternalTermInstructions.IsProgram E m t n)
    (hi : E i n) : ∃! x : M, NodeValue E A B m v t n i x := by
  obtain ⟨f, hf, _⟩ := exists_unique_evaluation hZF A hv ht
  obtain ⟨p, _, hpf⟩ := hf.2.2
  obtain ⟨x, hix⟩ := hpf.2.2.1.2.2 i hi
  exact ⟨x, ⟨f, hf, hix⟩, fun y hy =>
    hpf.2.2.1.2.1 i y x ((nodeValue_iff_rel hZF hf i y).mp hy) hix⟩

theorem nodeValue_of_substitution {A B m v t p n i x : M}
    (hv : IsFunction E v m B) (ht : InternalTermInstructions.IsProgram E m t n)
    (hp : Substitution E v t p n) (hx : InternalTermEvaluation.NodeValue E A B p n i x) :
    NodeValue E A B m v t n i x := by
  obtain ⟨f, hf, hix⟩ := hx
  exact ⟨f, ⟨hv, ht, p, hp, hf⟩, hix⟩

theorem nodeValue_unique (hZF : ZFModel E) {A B m v t n i x y : M}
    (hx : NodeValue E A B m v t n i x) (hy : NodeValue E A B m v t n i y) : x = y := by
  obtain ⟨f, hf, hix⟩ := hx
  obtain ⟨p, _, hpf⟩ := hf.2.2
  exact hpf.2.2.1.2.1 i x y hix ((nodeValue_iff_rel hZF hf i y).mp hy)

end Boffa.InternalParameterizedTerms
