import Boffa.InternalFormulaCompilation

/-!
# Bounded formulas are absolute for internal transitive set structures

The displayed bounded syntax embeds in the existing standard membership
language. Every quantifier is bounded by an existing variable. Structural
induction on that standard syntax proves agreement of stage-relative and
ambient satisfaction when the stage is internally transitive and contains
the valuation. No ZF axiom, external well-foundedness, or internal-code
standardness hypothesis is used by the absoluteness theorem.
-/

namespace Boffa.InternalBoundedAbsoluteness

open MembershipLanguage InternalOrdinals InternalFormulaCompilation

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Each binder ranges over the set denoted by one existing free variable. -/
inductive BoundedFormula : ℕ → Type where
  | falsum {n : ℕ} : BoundedFormula n
  | equal {n : ℕ} : Fin n → Fin n → BoundedFormula n
  | member {n : ℕ} : Fin n → Fin n → BoundedFormula n
  | implies {n : ℕ} : BoundedFormula n → BoundedFormula n → BoundedFormula n
  | allIn {n : ℕ} : Fin n → BoundedFormula (n + 1) → BoundedFormula n

namespace BoundedFormula

def toFormula : {n : ℕ} → BoundedFormula n → Formula n
  | _, .falsum => .falsum
  | _, .equal i j => .equal i j
  | _, .member i j => .member i j
  | _, .implies p q => p.toFormula.implies q.toFormula
  | _, .allIn i p => .all ((Formula.member 0 i.succ).implies p.toFormula)

def neg {n : ℕ} (p : BoundedFormula n) : BoundedFormula n :=
  p.implies .falsum

def and {n : ℕ} (p q : BoundedFormula n) : BoundedFormula n :=
  (p.implies q.neg).neg

def or {n : ℕ} (p q : BoundedFormula n) : BoundedFormula n :=
  p.neg.implies q

def iff {n : ℕ} (p q : BoundedFormula n) : BoundedFormula n :=
  (p.implies q).and (q.implies p)

def existsIn {n : ℕ} (i : Fin n) (p : BoundedFormula (n + 1)) : BoundedFormula n :=
  (allIn i p.neg).neg

def rename : {n m : ℕ} → BoundedFormula n → (Fin n → Fin m) → BoundedFormula m
  | _, _, .falsum, _ => .falsum
  | _, _, .equal i j, f => .equal (f i) (f j)
  | _, _, .member i j, f => .member (f i) (f j)
  | _, _, .implies p q, f => .implies (p.rename f) (q.rename f)
  | _, _, .allIn i p, f => .allIn (f i) (p.rename (liftRename f))

@[simp] theorem toFormula_neg {n : ℕ} (p : BoundedFormula n) :
    p.neg.toFormula = p.toFormula.neg := rfl

@[simp] theorem toFormula_and {n : ℕ} (p q : BoundedFormula n) :
    (p.and q).toFormula = p.toFormula.and q.toFormula := rfl

@[simp] theorem toFormula_or {n : ℕ} (p q : BoundedFormula n) :
    (p.or q).toFormula = p.toFormula.or q.toFormula := rfl

@[simp] theorem toFormula_iff {n : ℕ} (p q : BoundedFormula n) :
    (p.iff q).toFormula = p.toFormula.iff q.toFormula := rfl

@[simp] theorem toFormula_rename {n m : ℕ} (p : BoundedFormula n) (f : Fin n → Fin m) :
    (p.rename f).toFormula = p.toFormula.rename f := by
  induction p generalizing m with
  | falsum => rfl
  | equal i j => rfl
  | member i j => rfl
  | implies p q ihp ihq =>
      simp only [rename, toFormula, Formula.rename, ihp, ihq]
  | allIn i p ih =>
      simp only [rename, toFormula, Formula.rename, liftRename_zero, liftRename_succ, ih]

end BoundedFormula

@[simp] theorem realize_allIn {n : ℕ} (i : Fin n) (p : BoundedFormula (n + 1))
    (env : Fin n → M) :
    Realize E (BoundedFormula.allIn i p).toFormula env ↔
      ∀ x : M, E x (env i) → Realize E p.toFormula (extend x env) := Iff.rfl

@[simp] theorem realize_existsIn {n : ℕ} (i : Fin n) (p : BoundedFormula (n + 1))
    (env : Fin n → M) :
    Realize E (BoundedFormula.existsIn i p).toFormula env ↔
      ∃ x : M, E x (env i) ∧ Realize E p.toFormula (extend x env) := by
  classical
  change (¬ ∀ x : M, E x (env i) → ¬ Realize E p.toFormula (extend x env)) ↔ _
  simp only [not_forall, Classical.not_imp, not_not]
  constructor <;> rintro ⟨x, hx, hp⟩ <;> exact ⟨x, hx, hp⟩

/-- Bounded formulas agree with ambient satisfaction in any transitive set
containing their parameters. The induction is on external standard syntax. -/
theorem realizeWithin_iff {V : M} (hV : Transitive E V) {n : ℕ}
    (p : BoundedFormula n) (env : Fin n → M) (henv : ∀ i : Fin n, E (env i) V) :
    RealizeWithin E V p.toFormula env ↔ Realize E p.toFormula env := by
  induction p with
  | falsum => rfl
  | equal i j => rfl
  | member i j => rfl
  | implies p q ihp ihq =>
      exact imp_congr (ihp env henv) (ihq env henv)
  | @allIn n i p ih =>
      change (∀ x : M, E x V → E x (env i) →
        RealizeWithin E V p.toFormula (extend x env)) ↔
        (∀ x : M, E x (env i) → Realize E p.toFormula (extend x env))
      have henv' : ∀ x : M, E x V → ∀ j : Fin (n + 1), E (extend x env j) V := by
        intro x hx j
        exact Fin.cases hx (fun k => henv k) j
      constructor
      · intro h x hxi
        have hx := hV (env i) (henv i) x hxi
        exact (ih (extend x env) (henv' x hx)).mp (h x hx hxi)
      · intro h x hx hxi
        exact (ih (extend x env) (henv' x hx)).mpr (h x hxi)

end Boffa.InternalBoundedAbsoluteness
