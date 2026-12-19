import Boffa.MembershipLanguage

/-!
# Concrete variable renaming and derived logical connectives

These operations stay inside the existing pure membership syntax. Variable
renaming lifts through binders without capturing the newly bound variable,
and its satisfaction theorem holds over every membership structure. The
connectives below are classical abbreviations in the existing implication,
falsity, and universal-quantifier language.
-/

namespace Boffa.MembershipLanguage

universe u
variable {M : Type u}

/-- Lift a variable map through one binder, fixing the newly bound variable. -/
def liftRename {n m : ℕ} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (f i).succ)

@[simp]
theorem liftRename_zero {n m : ℕ} (f : Fin n → Fin m) : liftRename f 0 = 0 := rfl

@[simp]
theorem liftRename_succ {n m : ℕ} (f : Fin n → Fin m) (i : Fin n) :
    liftRename f i.succ = (f i).succ := rfl

/-- Capture-avoiding renaming of all free variables. -/
def Formula.rename : {n m : ℕ} → Formula n → (Fin n → Fin m) → Formula m
  | _, _, .falsum, _ => .falsum
  | _, _, .equal i j, f => .equal (f i) (f j)
  | _, _, .member i j, f => .member (f i) (f j)
  | _, _, .implies a b, f => .implies (a.rename f) (b.rename f)
  | _, _, .all a, f => .all (a.rename (liftRename f))

/-- The lifted variable map respects valuation extension exactly. -/
theorem extend_liftRename {n m : ℕ} (f : Fin n → Fin m)
    (x : M) (env : Fin m → M) :
    (fun i => extend x env (liftRename f i)) = extend x (fun i => env (f i)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

/-- Renaming changes a formula's valuation by the same variable map. -/
@[simp]
theorem realize_rename (E : M → M → Prop) {n m : ℕ}
    (a : Formula n) (f : Fin n → Fin m) (env : Fin m → M) :
    Realize E (a.rename f) env ↔ Realize E a (fun i => env (f i)) := by
  induction a generalizing m with
  | falsum => exact Iff.rfl
  | equal i j => exact Iff.rfl
  | member i j => exact Iff.rfl
  | implies a b iha ihb => exact imp_congr (iha f env) (ihb f env)
  | all a ih =>
      change (∀ x : M, Realize E (a.rename (liftRename f)) (extend x env)) ↔ _
      constructor
      · intro h x
        have hx := (ih (liftRename f) (extend x env)).mp (h x)
        simpa only [extend_liftRename] using hx
      · intro h x
        apply (ih (liftRename f) (extend x env)).mpr
        simpa only [extend_liftRename] using h x

/-- Classical conjunction, encoded using implication and falsity. -/
def Formula.and {n : ℕ} (a b : Formula n) : Formula n :=
  (a.implies b.neg).neg

/-- Classical disjunction, encoded using implication and falsity. -/
def Formula.or {n : ℕ} (a b : Formula n) : Formula n :=
  a.neg.implies b

/-- Biconditional, encoded as conjunction of the two implications. -/
def Formula.iff {n : ℕ} (a b : Formula n) : Formula n :=
  (a.implies b).and (b.implies a)

@[simp]
theorem realize_and {E : M → M → Prop} {n : ℕ}
    (a b : Formula n) (env : Fin n → M) :
    Realize E (a.and b) env ↔ Realize E a env ∧ Realize E b env := by
  classical
  change (¬ (Realize E a env → ¬ Realize E b env)) ↔ _
  simp only [Classical.not_imp, not_not]

@[simp]
theorem realize_or {E : M → M → Prop} {n : ℕ}
    (a b : Formula n) (env : Fin n → M) :
    Realize E (a.or b) env ↔ Realize E a env ∨ Realize E b env := by
  classical
  change (¬ Realize E a env → Realize E b env) ↔ _
  simp only [imp_iff_not_or, not_not]

@[simp]
theorem realize_iff {E : M → M → Prop} {n : ℕ}
    (a b : Formula n) (env : Fin n → M) :
    Realize E (a.iff b) env ↔ (Realize E a env ↔ Realize E b env) := by
  rw [Formula.iff, realize_and]
  exact iff_def.symm

end Boffa.MembershipLanguage
