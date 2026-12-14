import Boffa.FormulaOperations
import Mathlib.Data.Finset.Union
import Mathlib.Data.Countable.Basic
import Mathlib.Tactic.DeriveCountable

/-!
# First-order logic with equality and binary relations

Numerals on the left of a term are auxiliary constant symbols used in
derivations. Variables on the right are scope-indexed de Bruijn variables.
The binder allocates variable zero, as in the pure membership syntax.
-/
namespace Boffa.RelationalLogic

open MembershipLanguage (extend)
universe u v w

abbrev Term (n : ℕ) := ℕ ⊕ Fin n

inductive Formula (R : Type u) : ℕ → Type u where
  | falsum {n} : Formula R n
  | eq {n} : Term n → Term n → Formula R n
  | rel {n} : R → Term n → Term n → Formula R n
  | imp {n} : Formula R n → Formula R n → Formula R n
  | all {n} : Formula R (n+1) → Formula R n

deriving instance Countable for Formula

abbrev Sentence (R : Type u) := Formula R 0
abbrev Theory (R : Type u) := Set (Sentence R)

variable {R : Type u} {S : Type v} {M : Type w}

def termValue {n} (c : ℕ → M) (a : Fin n → M) : Term n → M :=
  Sum.elim c a

def Realize (D : R → M → M → Prop) (c : ℕ → M) :
    {n : ℕ} → Formula R n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .eq s t, a => termValue c a s = termValue c a t
  | _, .rel r s t, a => D r (termValue c a s) (termValue c a t)
  | _, .imp p q, a => Realize D c p a → Realize D c q a
  | _, .all p, a => ∀ x, Realize D c p (extend x a)

abbrev Holds (D : R → M → M → Prop) (c : ℕ → M) (p : Sentence R) :=
  Realize D c p Fin.elim0

def Formula.neg {n} (p : Formula R n) : Formula R n := .imp p .falsum
def Formula.and {n} (p q : Formula R n) : Formula R n := (Formula.imp p q.neg).neg
def Formula.iff {n} (p q : Formula R n) : Formula R n := (Formula.imp p q).and (.imp q p)
def Formula.ex {n} (p : Formula R (n+1)) : Formula R n := p.neg.all.neg

@[simp] theorem realize_and {D : R → M → M → Prop} {c} {n}
    (p q : Formula R n) (a) : Realize D c (p.and q) a ↔ Realize D c p a ∧ Realize D c q a := by
  classical
  simp [Formula.and, Formula.neg, Realize]

@[simp] theorem realize_iff {D : R → M → M → Prop} {c} {n}
    (p q : Formula R n) (a) : Realize D c (p.iff q) a ↔ (Realize D c p a ↔ Realize D c q a) := by
  rw [Formula.iff,realize_and]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

@[simp] theorem realize_ex {D : R → M → M → Prop} {c} {n}
    (p : Formula R (n+1)) (a) : Realize D c p.ex a ↔ ∃ x, Realize D c p (extend x a) := by
  classical
  simp [Formula.ex, Formula.neg, Realize]

def termConstants {n} : Term n → Finset ℕ
  | .inl c => {c}
  | .inr _ => ∅

def constants : {n : ℕ} → Formula R n → Finset ℕ
  | _, .falsum => ∅
  | _, .eq s t | _, .rel _ s t => termConstants s ∪ termConstants t
  | _, .imp p q => constants p ∪ constants q
  | _, .all p => constants p

theorem termValue_congr {n} {c d : ℕ → M} {a : Fin n → M} (t : Term n)
    (h : ∀ i ∈ termConstants t, c i = d i) : termValue c a t = termValue d a t := by
  cases t with
  | inl i => exact h i (Finset.mem_singleton_self _)
  | inr i => rfl

theorem realize_congr {D : R → M → M → Prop} {c d : ℕ → M} {n : ℕ}
    (p : Formula R n) (a : Fin n → M) (h : ∀ i ∈ constants p, c i = d i) :
    Realize D c p a ↔ Realize D d p a := by
  induction p with
  | falsum => rfl
  | eq s t =>
      change (termValue c a s = termValue c a t) ↔ (termValue d a s = termValue d a t)
      rw [termValue_congr s (fun _ hi => h _ (Finset.mem_union_left _ hi)),
          termValue_congr t (fun _ hi => h _ (Finset.mem_union_right _ hi))]
  | rel r s t =>
      change D r (termValue c a s) (termValue c a t) ↔ D r (termValue d a s) (termValue d a t)
      rw [termValue_congr s (fun _ hi => h _ (Finset.mem_union_left _ hi)),
          termValue_congr t (fun _ hi => h _ (Finset.mem_union_right _ hi))]
  | imp p q ihp ihq =>
      exact imp_congr (ihp a (fun _ hi => h _ (Finset.mem_union_left _ hi)))
        (ihq a (fun _ hi => h _ (Finset.mem_union_right _ hi)))
  | all p ih => exact forall_congr' (fun x => ih (extend x a) h)

def raise {n} : Term n → Term (n+1)
  | .inl c => .inl c
  | .inr i => .inr i.succ

def lift {n m} (f : Fin n → Term m) : Fin (n+1) → Term (m+1) :=
  Fin.cases (.inr 0) (fun i => raise (f i))

def substTerm {n m} (f : Fin n → Term m) : Term n → Term m := Sum.elim Sum.inl f

def substitute : {n m : ℕ} → (Fin n → Term m) → Formula R n → Formula R m
  | _, _, _, .falsum => .falsum
  | _, _, f, .eq s t => .eq (substTerm f s) (substTerm f t)
  | _, _, f, .rel r s t => .rel r (substTerm f s) (substTerm f t)
  | _, _, f, .imp p q => .imp (substitute f p) (substitute f q)
  | _, _, f, .all p => .all (substitute (lift f) p)

def inst {n} (p : Formula R (n+1)) (t : Term n) : Formula R n :=
  substitute (Fin.cases t Sum.inr) p

theorem substTerm_value {n m} (c : ℕ → M) (a : Fin m → M) (f : Fin n → Term m)
    (s : Term n) : termValue c a (substTerm f s) = termValue c (fun i => termValue c a (f i)) s := by
  cases s <;> rfl

theorem lift_value {n m} (c : ℕ → M) (a : Fin m → M) (x : M) (f : Fin n → Term m) :
    (fun i => termValue c (extend x a) (lift f i)) = extend x (fun i => termValue c a (f i)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  show termValue c (extend x a) (raise (f j)) = termValue c a (f j)
  cases f j <;> rfl

theorem realize_substitute {D : R → M → M → Prop} {c : ℕ → M} {n m}
    (p : Formula R n) (f : Fin n → Term m) (a : Fin m → M) :
    Realize D c (substitute f p) a ↔ Realize D c p (fun i => termValue c a (f i)) := by
  induction p generalizing m with
  | falsum => rfl
  | eq s t => simp only [substitute, Realize, substTerm_value]
  | rel r s t => simp only [substitute, Realize, substTerm_value]
  | imp p q ihp ihq => exact imp_congr (ihp f a) (ihq f a)
  | all p ih =>
      exact forall_congr' (fun x => (ih (lift f) (extend x a)).trans (by rw [lift_value]))

theorem realize_inst {D : R → M → M → Prop} {c : ℕ → M} {n}
    (p : Formula R (n+1)) (t : Term n) (a : Fin n → M) :
    Realize D c (inst p t) a ↔ Realize D c p (extend (termValue c a t) a) := by
  rw [inst,realize_substitute]
  have h : (fun i => termValue c a (Fin.cases t Sum.inr i)) = extend (termValue c a t) a := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  rw [h]

def map (f : R → S) : {n : ℕ} → Formula R n → Formula S n
  | _, .falsum => .falsum
  | _, .eq s t => .eq s t
  | _, .rel r s t => .rel (f r) s t
  | _, .imp p q => .imp (map f p) (map f q)
  | _, .all p => .all (map f p)

theorem realize_map (f : R → S) (D : S → M → M → Prop) (c : ℕ → M)
    {n} (p : Formula R n) (a : Fin n → M) :
    Realize D c (map f p) a ↔ Realize (fun r => D (f r)) c p a := by
  induction p with
  | falsum | eq | rel => rfl
  | imp p q ihp ihq => exact imp_congr (ihp a) (ihq a)
  | all p ih => exact forall_congr' (fun x => ih (extend x a))

theorem map_substitute (f : R → S) {n m} (s : Fin n → Term m) (p : Formula R n) :
    map f (substitute s p) = substitute s (map f p) := by
  induction p generalizing m with
  | falsum | eq | rel => rfl
  | imp p q ihp ihq => simp only [substitute,map,ihp,ihq]
  | all p ih => simp only [substitute,map,ih]

@[simp] theorem constants_map (f : R → S) {n} (p : Formula R n) :
    constants (map f p) = constants p := by
  induction p with
  | falsum | eq | rel => rfl
  | imp p q ihp ihq => simp only [map,constants,ihp,ihq]
  | all p ih => exact ih

def pure (r : R) : {n : ℕ} → MembershipLanguage.Formula n → Formula R n
  | _, .falsum => .falsum
  | _, .equal i j => .eq (.inr i) (.inr j)
  | _, .member i j => .rel r (.inr i) (.inr j)
  | _, .implies p q => .imp (pure r p) (pure r q)
  | _, .all p => .all (pure r p)

@[simp] theorem constants_pure (r : R) {n} (p : MembershipLanguage.Formula n) :
    constants (pure r p) = ∅ := by
  induction p with
  | falsum => rfl
  | equal | member => simp [pure,constants,termConstants]
  | implies p q ihp ihq => simp [pure,constants,ihp,ihq]
  | all p ih => exact ih

theorem pure_spec {D : R → M → M → Prop} (r : R) (c : ℕ → M) {n}
    (p : MembershipLanguage.Formula n) (a : Fin n → M) :
    Realize D c (pure r p) a ↔ MembershipLanguage.Realize (D r) p a := by
  induction p with
  | falsum | equal | member => rfl
  | implies p q ihp ihq => exact imp_congr (ihp a) (ihq a)
  | all p ih => exact forall_congr' (fun x => ih (extend x a))

@[simp] theorem map_pure (f : R → S) (r : R) {n} (p : MembershipLanguage.Formula n) :
    map f (pure r p) = pure (f r) p := by
  induction p with
  | falsum | equal | member => rfl
  | implies p q ihp ihq => simp only [pure,map,ihp,ihq]
  | all p ih => simp only [pure,map,ih]

end Boffa.RelationalLogic
