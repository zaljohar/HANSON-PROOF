import Boffa

/-! Reference schema written directly in the existing pure membership syntax. -/
namespace ReferenceNF

open Boffa Boffa.MembershipLanguage

def respects : {n : ℕ} → Formula n → (Fin n → ℕ) → Prop
  | _, .falsum, _ => True
  | _, .equal i j, a => a i = a j
  | _, .member i j, a => Nat.succ (a i) = a j
  | _, .implies p q, a => respects p a ∧ respects q a
  | _, .all p, a => ∃ k : ℕ, respects p (Fin.cases k a)

def stratified {n : ℕ} (p : Formula n) : Prop :=
  ∃ a : Fin n → ℕ, respects p a

theorem respects_iff {n : ℕ} (p : Formula n) (a : Fin n → ℕ) :
    respects p a ↔ NewFoundations.Stratifies id p a := by
  induction p with
  | falsum | equal | member => rfl
  | implies p q ihp ihq => exact and_congr (ihp a) (ihq a)
  | all p ih => exact exists_congr fun k => ih (Fin.cases k a)

theorem stratified_iff {n : ℕ} (p : Formula n) :
    stratified p ↔ NewFoundations.Stratified p :=
  exists_congr (respects_iff p)

def ext : Formula 0 := .all (.all
  ((Formula.all ((Formula.member 0 2).iff (.member 0 1))).implies (.equal 1 0)))

def comp {n : ℕ} (p : Formula (n + 1)) : Formula n :=
  (Formula.all ((Formula.member 0 1).iff (p.rename (Fin.cases 0 fun i => i.succ.succ)))).exists_

def theory : RelationalLogic.Theory Unit :=
  {q | q = RelationalLogic.pure () ext ∨
    ∃ (n : ℕ) (p : Formula (n + 1)), stratified p ∧
      q = RelationalLogic.pure () (ZFSentences.close (comp p))}

theorem theory_eq : theory = NewFoundations.theory := by
  have he : ext = NewFoundations.extensionality := rfl
  have hc {n : ℕ} (p : Formula (n + 1)) : comp p = NewFoundations.comprehension p := rfl
  ext q
  change (_ ∨ ∃ n p, stratified p ∧ q = RelationalLogic.pure () (ZFSentences.close (comp (n := n) p))) ↔
    (q = RelationalLogic.pure () NewFoundations.extensionality ∨
      ∃ n p, NewFoundations.Stratified p ∧
        q = RelationalLogic.pure () (ZFSentences.close (NewFoundations.comprehension (n := n) p)))
  simp only [he, hc, stratified_iff]

def Models {M : Type u} (E : M → M → Prop) : Prop :=
  (∀ a b : M, (∀ x, E x a ↔ E x b) → a = b) ∧
  ∀ (n : ℕ) (p : Formula (n + 1)), stratified p → ∀ a : Fin n → M,
    ∃ y : M, ∀ x : M, E x y ↔ Realize E p (extend x a)

theorem models_iff {M : Type u} {E : M → M → Prop} (c : ℕ → M) :
    (∀ p ∈ theory, RelationalLogic.Holds (fun _ : Unit => E) c p) ↔ Models E := by
  rw [theory_eq, NewFoundations.models]
  simp only [Models, stratified_iff]

end ReferenceNF
