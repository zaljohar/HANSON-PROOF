import Boffa.InternalFormulaCodes
import Boffa.InternalSequenceCons

/-!
# Actual valuations for standard external formulas

The internal satisfaction system accepts arbitrary internally finite
valuation graphs. This bridge represents every standard finite tuple by
such a graph and proves that actual prepend realizes the de Bruijn binder
convention of MembershipLanguage. External induction is used only for the
standard-formula adequacy bridge, never to exhaust internal finite codes.
-/

namespace Boffa.InternalValuations

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFiniteSequences InternalFormulaCodes InternalSequenceCons

universe u
variable {M : Type u} {E : M → M → Prop}

def Represents (hZF : ZFModel E) (A : M) {n : ℕ} (env : Fin n → M) (s : M) : Prop :=
  IsFunction E s (numeral hZF n) A ∧
    ∀ i : Fin n, Rel E s (numeral hZF i.val) (env i)

theorem represents_finiteSequence (hZF : ZFModel E) {A : M} {n : ℕ}
    {env : Fin n → M} {s : M} (hs : Represents hZF A env s) :
    IsFiniteSequence E s A := ⟨numeral hZF n, numeral_natural hZF n, hs.1⟩

theorem represents_values (hZF : ZFModel E) {A : M} {n : ℕ}
    {env : Fin n → M} {s : M} (hs : Represents hZF A env s) (i : Fin n) : E (env i) A :=
  (rel_typed hZF hs.1.1.1 (hs.2 i)).2

theorem represents_empty (hZF : ZFModel E) (A : M) :
    Represents hZF A (Fin.elim0 : Fin 0 → M) (empty hZF) :=
  ⟨isFunction_empty hZF A, fun i => Fin.elim0 i⟩

theorem represents_cons (hZF : ZFModel E) {A : M} {n : ℕ}
    {env : Fin n → M} {s x t : M} (hs : Represents hZF A env s)
    (hx : E x A) (ht : Cons E t x s) : Represents hZF A (extend x env) t := by
  refine ⟨cons_function hZF (numeral_mem_omega hZF n) hs.1 hx ht, ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (rel_cons_empty hZF ht x).mpr rfl
  · exact (rel_cons_succ hZF
      (InternalOmega.natural_isOrdinal hZF (numeral_mem_omega hZF j.val)) ht (env j)).mpr
        (hs.2 j)

/-- Every standard finite tuple has an actual internal representing graph. -/
theorem exists_representation (hZF : ZFModel E) (A : M) {n : ℕ}
    (env : Fin n → M) (henv : ∀ i : Fin n, E (env i) A) :
    ∃ s : M, Represents hZF A env s := by
  induction n with
  | zero =>
    refine ⟨empty hZF, isFunction_empty hZF A, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih (fun i => env i.succ) (fun i => henv i.succ)
    obtain ⟨t, ht, _⟩ := exists_unique_cons hZF
      (represents_finiteSequence hZF hs) (henv 0)
    refine ⟨t, ?_⟩
    have heq : extend (env 0) (fun i : Fin n => env i.succ) = env := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [← heq]
    exact represents_cons hZF hs (henv 0) ht

theorem equalAt_iff {A : M} (hZF : ZFModel E) {n : ℕ}
    {env : Fin n → M} {s : M} (hs : Represents hZF A env s) (i j : Fin n) :
    (∃ x : M, Rel E s (numeral hZF i.val) x ∧ Rel E s (numeral hZF j.val) x) ↔
      env i = env j := by
  constructor
  · rintro ⟨x, hi, hj⟩
    exact (hs.1.1.2 _ _ _ (hs.2 i) hi).trans (hs.1.1.2 _ _ _ hj (hs.2 j))
  · intro h
    exact ⟨env i, hs.2 i, h.symm ▸ hs.2 j⟩

theorem memberAt_iff {A : M} (hZF : ZFModel E) {n : ℕ}
    {env : Fin n → M} {s : M} (hs : Represents hZF A env s) (i j : Fin n) :
    (∃ x y : M, Rel E s (numeral hZF i.val) x ∧
      Rel E s (numeral hZF j.val) y ∧ E x y) ↔ E (env i) (env j) := by
  constructor
  · rintro ⟨x, y, hi, hj, hxy⟩
    have hx := hs.1.1.2 _ _ _ hi (hs.2 i)
    have hy := hs.1.1.2 _ _ _ hj (hs.2 j)
    exact hx ▸ hy ▸ hxy
  · intro h
    exact ⟨env i, env j, hs.2 i, hs.2 j, h⟩

end Boffa.InternalValuations
