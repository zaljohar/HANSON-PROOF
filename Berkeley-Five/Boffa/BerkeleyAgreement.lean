import Boffa.BerkeleyCompactness
import Boffa.InternalSequenceOrder
import Boffa.InternalFormulaCodes
import Boffa.InternalUnboundedFunctions

/-! Section 1. Compile each *standard finite list* of unary tests into one
ordinary membership formula defining a coloring. This avoids any predicate
for truth of arbitrary formulas of the universe. -/
namespace Berkeley
open Boffa MembershipLanguage InternalFunctionFormulas InternalRelationOperations
  InternalFormulaCodes InternalSets InternalOmega InternalUnboundedFunctions
  InternalSequenceOrder ScottCardinals

variable {M : Type} {E : M → M → Prop}

/-- Property (i), for the finite ordinals needed in the compactness argument.
We allow any internal natural bound, including nonstandard ones. -/
def Monochrome (E : M → M → Prop) (hz : ZFModel E) (S : M) : Prop :=
  ∀ h m, E m (omega hz) → IsFunction E h S m →
    ∃ s t c, E s S ∧ E t S ∧ Tail E hz s t ∧ Rel E h s c ∧ Rel E h t c

/-- Property (ii), stated using an actual internal function graph. -/
def Assignment (E : M → M → Prop) (hz : ZFModel E) (S F : M) : Prop :=
  IsFunctionOn E F S ∧
  (∀ s c, E s S → Rel E F s c → ∃ x, Scott E x c) ∧
  ∀ s t c d, E s S → E t S → Tail E hz s t → Rel E F s c → Rel E F t d → Step E c d

section Bits
variable (φ : ℕ → Formula 1)

open Classical in
noncomputable def bits (E : M → M → Prop) (c : M) : ℕ → ℕ
  | 0 => 0
  | n+1 => bits E c n + if Realize E (φ n) (fun _ => c) then 2^n else 0

theorem bits_lt (c : M) (n : ℕ) : bits φ E c n < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [bits, Nat.pow_succ]
    split <;> omega

theorem bits_agree {c d : M} {n : ℕ} (he : bits φ E c n = bits φ E d n) :
    ∀ k < n, Realize E (φ k) (fun _ => c) ↔ Realize E (φ k) (fun _ => d) := by
  induction n with
  | zero => exact fun k h => False.elim (Nat.not_lt_zero k h)
  | succ n ih =>
    have hc := bits_lt (E := E) φ c n
    have hd := bits_lt (E := E) φ d n
    rw [bits,bits] at he
    have h : bits φ E c n = bits φ E d n ∧
        (Realize E (φ n) (fun _ => c) ↔ Realize E (φ n) (fun _ => d)) := by
      split at he <;> split at he <;> first | omega | exact ⟨by omega, by simp_all⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hlt
    · exact h.2
    · exact ih h.1 k hlt

/-- Context c,z. At a leaf the accumulated offset is a standard numeral. -/
def tree : ℕ → ℕ → Formula 2
  | 0, a => numeralAt a 1
  | n+1, a =>
    let test := (φ n).rename (unaryVars (0 : Fin 2))
    .or (.and test (tree n (a + 2^n))) (.and test.neg (tree n a))

theorem tree_spec (hz : ZFModel E) (n a : ℕ) (v : Fin 2 → M) :
    Realize E (tree φ n a) v ↔ v 1 = numeral hz (a + bits φ E (v 0) n) := by
  classical
  induction n generalizing a with
  | zero => exact (realize_numeralAt E a 1 v).trans (numeral_iff_eq hz a _)
  | succ n ih =>
    simp only [tree, realize_or, realize_and, realize_neg, ih, realize_rename, unaryVars, bits]
    by_cases h : Realize E (φ n) (fun _ => v 0)
    · simp [h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [h]

def colorFormula (n : ℕ) : Formula 3 :=
  .exists_ (.and (relAt 3 1 0) ((tree φ n 0).rename (binaryVars 0 2)))

theorem color_spec (hz : ZFModel E) (n : ℕ) (s z F : M) :
    Realize E (colorFormula φ n) (extend s (extend z (fun _ : Fin 1 => F))) ↔
      ∃ c, Rel E F s c ∧ z = numeral hz (bits φ E c n) := by
  simp only [colorFormula, realize_exists, realize_and, realize_relAt, realize_rename,
    tree_spec φ hz, Nat.zero_add]
  rfl

theorem numeral_lt (hz : ZFModel E) {k n : ℕ} (h : k < n) :
    E (numeral hz k) (numeral hz n) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k h)
  | succ n ih =>
    apply (mem_succ hz _ _).mpr
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|hlt
    · exact .inr rfl
    · exact .inl (ih hlt)

/-- The graph of the truth-bit map exists by Separation in the model. -/
theorem color_graph (hz : ZFModel E) {S F : M} (hf : IsFunctionOn E F S) (n : ℕ) :
    ∃ h, IsFunction E h S (numeral hz (2^n)) ∧
      ∀ s z, Rel E h s z → ∃ c, Rel E F s c ∧ z = numeral hz (bits φ E c n) := by
  let a : Fin 1 → M := fun _ => F
  refine ⟨graph hz (colorFormula φ n) a S (numeral hz (2^n)),
    graph_function hz _ _ _ _ ?_ ?_,?_⟩
  · intro s y z _ _ _ hy hz'
    obtain ⟨c,hc,rfl⟩ := (color_spec φ hz n s y F).mp hy
    obtain ⟨d,hd,rfl⟩ := (color_spec φ hz n s z F).mp hz'
    rw [hf.2.1 s c d hc hd]
  · intro s hs
    obtain ⟨c,hc⟩ := hf.2.2 s hs
    exact ⟨_, numeral_lt hz (bits_lt (E := E) φ c n),
      (color_spec φ hz n s _ F).mpr ⟨c,hc,rfl⟩⟩
  · intro s z hr
    exact (color_spec φ hz n s z F).mp ((rel_graph hz _ _ _ _ _ _).mp hr).2.2

end Bits

theorem finite_agreement (hz : ZFModel E) {S F : M}
    (hm : Monochrome E hz S) (hf : Assignment E hz S F) : FiniteAgreement.{0} stepFormula := by
  intro φ n
  obtain ⟨h,hh,readColor⟩ := color_graph φ hz hf.1 n
  obtain ⟨s,t,z,hs,ht,htail,hz₁,hz₂⟩ := hm h _ (numeral_mem_omega hz _) hh
  obtain ⟨c,hc,ec⟩ := readColor s z hz₁
  obtain ⟨d,hd,ed⟩ := readColor t z hz₂
  exact ⟨M,E,pairEnv c d,hz,(step_spec _).mpr (hf.2.2 s t c d hs ht htail hc hd),
    bits_agree φ (numeral_injective hz (ec.symm.trans ed))⟩

/-- PDF Lemma 1. No use of a ZFC ground or the pre-existing forward theorem. -/
theorem lemma_one (hz : ZFModel E) {S F : M}
    (hm : Monochrome E hz S) (hf : Assignment E hz S F) : BoffaTheory.CountableShift :=
  shift_of_agreement (finite_agreement hz hm hf)

end Berkeley
