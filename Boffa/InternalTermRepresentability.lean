import Boffa.InternalTermEvaluation

/-!
# Fixed-formula term representability with arbitrary existing prefixes

The stronger representability predicate says that every actual valid
program can be extended to a program having the requested value at a node.
This permits internally finite parameter assembly without concatenating
separately compiled programs or renumbering their earlier references.
These are definitions and elementary consequences, not a representation
theorem for hierarchy members or for the manuscript's permitted row leaves.
-/

namespace Boffa.InternalTermRepresentability

open MembershipLanguage InternalSets InternalFunctionFormulas
  InternalTermInstructions InternalTermEvaluation

universe u
variable {M : Type u} {E : M → M → Prop}

def ExtendsTo (E : M → M → Prop) (A B p x : M) : Prop :=
  ∃ q n i : M, InternalTermInstructions.IsProgram E B q n ∧
    Subset E p q ∧ NodeValue E A B q n i x

/-- Slots `[A,B,p,x]`. -/
def extendsToFormula : Formula 4 :=
  (((programAt 4 2 1).and
    ((subsetFormula.rename (binaryVars 5 2)).and
      (nodeValueAt 3 4 2 1 0 6))).exists_.exists_.exists_)

@[simp] theorem realize_extendsToFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E extendsToFormula env ↔
      ExtendsTo E (env 0) (env 1) (env 2) (env 3) := by
  simp only [extendsToFormula, realize_exists, realize_and, realize_programAt,
    realize_rename, realize_subsetFormula, realize_nodeValueAt, ExtendsTo]
  rfl

def extendsToAt {n : ℕ} (A B p x : Fin n) : Formula n :=
  extendsToFormula.rename (InternalDefinability.fourVars A B p x)

@[simp] theorem realize_extendsToAt (E : M → M → Prop) {n : ℕ}
    (A B p x : Fin n) (env : Fin n → M) :
    Realize E (extendsToAt A B p x) env ↔
      ExtendsTo E (env A) (env B) (env p) (env x) := by
  simp only [extendsToAt, realize_rename, realize_extendsToFormula]
  rfl

def Represented (E : M → M → Prop) (A B x : M) : Prop :=
  ∀ p n : M, InternalTermInstructions.IsProgram E B p n → ExtendsTo E A B p x

/-- Slots `[A,B,x]`; both existing program and length are internal objects. -/
def representedFormula : Formula 3 :=
  .all (.all ((programAt 3 1 0).implies (extendsToAt 2 3 1 4)))

@[simp] theorem realize_representedFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E representedFormula env ↔ Represented E (env 0) (env 1) (env 2) := by
  simp only [representedFormula, Realize, realize_programAt, realize_extendsToAt,
    Represented]
  rfl

def representedAt {n : ℕ} (A B x : Fin n) : Formula n :=
  representedFormula.rename (ternaryVars A B x)

@[simp] theorem realize_representedAt (E : M → M → Prop) {n : ℕ}
    (A B x : Fin n) (env : Fin n → M) :
    Realize E (representedAt A B x) env ↔ Represented E (env A) (env B) (env x) := by
  simp only [representedAt, realize_rename, realize_representedFormula]
  rfl

/-- The same predicate with induction slots `[x,A,B]`. -/
def representedPredicate : Formula 3 := representedAt 1 2 0

@[simp] theorem realize_representedPredicate (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E representedPredicate env ↔ Represented E (env 1) (env 2) (env 0) := by
  exact realize_representedAt E 1 2 0 env

def HasTerm (E : M → M → Prop) (A B x : M) : Prop :=
  ∃ p n i : M, NodeValue E A B p n i x

/-- Slots `[A,B,x]`, expressing an actual internally finite program witness. -/
def hasTermFormula : Formula 3 :=
  (nodeValueAt 3 4 2 1 0 5).exists_.exists_.exists_

@[simp] theorem realize_hasTermFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E hasTermFormula env ↔ HasTerm E (env 0) (env 1) (env 2) := by
  simp only [hasTermFormula, realize_exists, realize_nodeValueAt, HasTerm]
  rfl

def hasTermAt {n : ℕ} (A B x : Fin n) : Formula n :=
  hasTermFormula.rename (ternaryVars A B x)

@[simp] theorem realize_hasTermAt (E : M → M → Prop) {n : ℕ}
    (A B x : Fin n) (env : Fin n → M) :
    Realize E (hasTermAt A B x) env ↔ HasTerm E (env A) (env B) (env x) := by
  simp only [hasTermAt, realize_rename, realize_hasTermFormula]
  rfl

theorem represented_hasTerm (hZF : ZFModel E) {A B x : M}
    (hx : Represented E A B x) : HasTerm E A B x := by
  obtain ⟨p, n, i, _, _, hi⟩ := hx (empty hZF) (empty hZF) (empty_program hZF B)
  exact ⟨p, n, i, hi⟩

end Boffa.InternalTermRepresentability
