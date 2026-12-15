import Boffa.InternalSequenceCons
import Boffa.InternalFormulaCodes
import Boffa.InternalProgramEvaluation

/-!
# A concrete standard operation for internal set satisfaction

Each instruction returns an actual subset of the full set of internally
finite valuations. The operations are equality, membership, implication,
and universal quantification over the supplied set A. Falsity and invalid
instruction shapes give the empty truth set. Every operation is a single
standard formula, and Separation proves its totality and uniqueness on
every actual history, without an assumed satisfaction callback.
-/

namespace Boffa.InternalSatisfactionStep

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFiniteSequences InternalSequenceCons InternalFormulaCodes
  InternalProgramEvaluation

universe u
variable {M : Type u} {E : M → M → Prop}

def fourVars {n : ℕ} (a b c d : Fin n) : Fin 4 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

def Lookup (E : M → M → Prop) (h i s : M) : Prop :=
  ∃ V : M, Rel E h i V ∧ E s V

def lookupFormula : Formula 3 :=
  ((relAt 1 2 0).and (Formula.member 3 0)).exists_

@[simp] theorem realize_lookupFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E lookupFormula env ↔ Lookup E (env 0) (env 1) (env 2) := by
  simp only [lookupFormula, realize_exists, realize_and, realize_relAt, Realize, Lookup]
  rfl

def lookupAt {n : ℕ} (h i s : Fin n) : Formula n :=
  lookupFormula.rename (ternaryVars h i s)

@[simp] theorem realize_lookupAt (E : M → M → Prop) {n : ℕ}
    (h i s : Fin n) (env : Fin n → M) :
    Realize E (lookupAt h i s) env ↔ Lookup E (env h) (env i) (env s) := by
  simp only [lookupAt, realize_rename, realize_lookupFormula]
  rfl

def EqualAt (E : M → M → Prop) (s a b : M) : Prop :=
  ∃ x : M, Rel E s a x ∧ Rel E s b x

def equalFormula : Formula 3 :=
  ((relAt 1 2 0).and (relAt 1 3 0)).exists_

@[simp] theorem realize_equalFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E equalFormula env ↔ EqualAt E (env 0) (env 1) (env 2) := by
  simp only [equalFormula, realize_exists, realize_and, realize_relAt, EqualAt]
  rfl

def equalAt {n : ℕ} (s a b : Fin n) : Formula n :=
  equalFormula.rename (ternaryVars s a b)

@[simp] theorem realize_equalAt (E : M → M → Prop) {n : ℕ}
    (s a b : Fin n) (env : Fin n → M) :
    Realize E (equalAt s a b) env ↔ EqualAt E (env s) (env a) (env b) := by
  simp only [equalAt, realize_rename, realize_equalFormula]
  rfl

def MemberAt (E : M → M → Prop) (s a b : M) : Prop :=
  ∃ x y : M, Rel E s a x ∧ Rel E s b y ∧ E x y

def memberFormula : Formula 3 :=
  ((relAt 2 3 1).and ((relAt 2 4 0).and (Formula.member 1 0))).exists_.exists_

@[simp] theorem realize_memberFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E memberFormula env ↔ MemberAt E (env 0) (env 1) (env 2) := by
  simp only [memberFormula, realize_exists, realize_and, realize_relAt, Realize, MemberAt]
  rfl

def memberAt {n : ℕ} (s a b : Fin n) : Formula n :=
  memberFormula.rename (ternaryVars s a b)

@[simp] theorem realize_memberAt (E : M → M → Prop) {n : ℕ}
    (s a b : Fin n) (env : Fin n → M) :
    Realize E (memberAt s a b) env ↔ MemberAt E (env s) (env a) (env b) := by
  simp only [memberAt, realize_rename, realize_memberFormula]
  rfl

def UniversalAt (E : M → M → Prop) (A h a s : M) : Prop :=
  ∀ x : M, E x A → ∃ t : M, Cons E t x s ∧ Lookup E h a t

/-- Slots `[A,history,child,valuation]`. -/
def universalFormula : Formula 4 :=
  .all ((Formula.member 0 1).implies
    (((consAt 0 1 5).and (lookupAt 3 4 0)).exists_))

@[simp] theorem realize_universalFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E universalFormula env ↔
      UniversalAt E (env 0) (env 1) (env 2) (env 3) := by
  simp only [universalFormula, Realize, realize_exists, realize_and,
    realize_consAt, realize_lookupAt, UniversalAt]
  rfl

def universalAt {n : ℕ} (A h a s : Fin n) : Formula n :=
  universalFormula.rename (fourVars A h a s)

@[simp] theorem realize_universalAt (E : M → M → Prop) {n : ℕ}
    (A h a s : Fin n) (env : Fin n → M) :
    Realize E (universalAt A h a s) env ↔ UniversalAt E (env A) (env h) (env a) (env s) := by
  simp only [universalAt, realize_rename, realize_universalFormula]
  rfl

def HoldsStep (E : M → M → Prop) (inst h A s : M) : Prop :=
  ∃ a b : M,
    (Opcode E 1 inst a b ∧ EqualAt E s a b) ∨
    (Opcode E 2 inst a b ∧ MemberAt E s a b) ∨
    (Opcode E 3 inst a b ∧ (Lookup E h a s → Lookup E h b s)) ∨
    (Opcode E 4 inst a b ∧ UniversalAt E A h a s)

/-- Slots `[valuation,instruction,history,A]`. -/
def holdsStepFormula : Formula 4 :=
  (((opcodeAt 1 3 1 0).and (equalAt 2 1 0)).or
    (((opcodeAt 2 3 1 0).and (memberAt 2 1 0)).or
      (((opcodeAt 3 3 1 0).and ((lookupAt 4 1 2).implies (lookupAt 4 0 2))).or
        ((opcodeAt 4 3 1 0).and (universalAt 5 4 1 2))))).exists_.exists_

@[simp] theorem realize_holdsStepFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E holdsStepFormula env ↔ HoldsStep E (env 1) (env 2) (env 3) (env 0) := by
  simp only [holdsStepFormula, realize_exists, realize_or, realize_and,
    realize_opcodeAt, realize_equalAt, realize_memberAt, Realize,
    realize_lookupAt, realize_universalAt, HoldsStep]
  rfl

def TruthOperation (E : M → M → Prop) (inst h V A S : M) : Prop :=
  ∀ s : M, E s V ↔ E s S ∧ HoldsStep E inst h A s

/-- Operation slots `[instruction,history,result,A,valuationSet]`. -/
def operationFormula : Formula 5 :=
  .all ((Formula.member 0 3).iff
    ((Formula.member 0 5).and (holdsStepFormula.rename (fourVars 0 1 2 4))))

@[simp] theorem realize_operationFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E operationFormula env ↔
      TruthOperation E (env 0) (env 1) (env 2) (env 3) (env 4) := by
  simp only [operationFormula, Realize, realize_iff, realize_and,
    realize_rename, realize_holdsStepFormula, TruthOperation]
  rfl

def parameters (A S : M) : Fin 2 → M := extend A (extend S Fin.elim0)

theorem operation_iff (inst h V A S : M) :
    Operation E operationFormula (parameters A S) inst h V ↔
      TruthOperation E inst h V A S :=
  realize_operationFormula E _

/-- This is the concrete totality proof needed by the internal evaluator. -/
theorem exists_unique_operation (hZF : ZFModel E) (inst h A S : M) :
    ∃! V : M, Operation E operationFormula (parameters A S) inst h V := by
  obtain ⟨V, hV⟩ := hZF.separation 3 holdsStepFormula
    (extend inst (extend h (extend A Fin.elim0))) S
  have hspec : TruthOperation E inst h V A S := by
    intro s
    exact (hV s).trans (and_congr_right (fun _ => realize_holdsStepFormula E _))
  refine ⟨V, (operation_iff inst h V A S).mpr hspec, ?_⟩
  intro V' hnew
  have hnew' := (operation_iff inst h V' A S).mp hnew
  apply hZF.extensionality
  intro s
  exact (hnew' s).trans (hspec s).symm

theorem operation_subset {inst h V A S : M}
    (hV : Operation E operationFormula (parameters A S) inst h V) : Subset E V S :=
  fun s hs => ((operation_iff inst h V A S).mp hV s).mp hs |>.1

theorem totalOnProgram (hZF : ZFModel E) (A S p n : M) :
    TotalOnProgram E operationFormula (parameters A S) p n :=
  fun _ _ inst _ h _ => exists_unique_operation hZF inst h A S

end Boffa.InternalSatisfactionStep
