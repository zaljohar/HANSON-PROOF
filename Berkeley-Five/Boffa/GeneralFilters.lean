import Boffa.GenericQuotient
import Mathlib.Data.Countable.Defs
import Mathlib.Order.Monotone.Defs

/-!
# Constructing filters on arbitrary preorders

Conditions are ordered with stronger conditions smaller. A descending chain
chosen through countably many dense predicates yields an actual nonempty,
directed, weaker-condition-closed filter. The construction requires no
countability assumption on the condition preorder and no openness assumption
on the dense predicates.
-/

namespace Boffa.GeneralFilters

open ForcingSemantics GenericQuotient

universe u v
variable {P : Type u} [Preorder P] {Index : Type v}

noncomputable def sequence (p : P) (D : ℕ → P → Prop) (hdense : ∀ n, Dense (D n)) :
    ℕ → P
  | 0 => p
  | n + 1 => Classical.choose (hdense n (sequence p D hdense n))

theorem sequence_step (p : P) (D : ℕ → P → Prop) (hdense : ∀ n, Dense (D n)) (n : ℕ) :
    sequence p D hdense (n + 1) ≤ sequence p D hdense n ∧
      D n (sequence p D hdense (n + 1)) :=
  Classical.choose_spec (hdense n (sequence p D hdense n))

theorem sequence_antitone (p : P) (D : ℕ → P → Prop) (hdense : ∀ n, Dense (D n)) :
    ∀ ⦃n m : ℕ⦄, n ≤ m → sequence p D hdense m ≤ sequence p D hdense n := by
  intro n m hnm
  induction hnm with
  | refl => exact le_refl _
  | @step m _ ih => exact le_trans (sequence_step p D hdense m).1 ih

noncomputable def family (p : P) (D : ℕ → P → Prop) (hdense : ∀ n, Dense (D n)) : Set P :=
  {q | ∃ n, sequence p D hdense n ≤ q}

theorem sequence_mem_family (p : P) (D : ℕ → P → Prop)
    (hdense : ∀ n, Dense (D n)) (n : ℕ) :
    sequence p D hdense n ∈ family p D hdense := ⟨n, le_refl _⟩

theorem initial_mem_family (p : P) (D : ℕ → P → Prop) (hdense : ∀ n, Dense (D n)) :
    p ∈ family p D hdense := ⟨0, le_refl _⟩

theorem family_filter (p : P) (D : ℕ → P → Prop) (hdense : ∀ n, Dense (D n)) :
    OrderFilter (family p D hdense) := by
  refine ⟨⟨p, initial_mem_family p D hdense⟩, ?_, ?_⟩
  · rintro a ⟨n, hna⟩ b ⟨m, hmb⟩
    refine ⟨sequence p D hdense (max n m), sequence_mem_family p D hdense _, ?_, ?_⟩
    · exact le_trans (sequence_antitone p D hdense (Nat.le_max_left n m)) hna
    · exact le_trans (sequence_antitone p D hdense (Nat.le_max_right n m)) hmb
  · rintro a ⟨n, hna⟩ b hab
    exact ⟨n, le_trans hna hab⟩

theorem family_meets (p : P) (D : ℕ → P → Prop) (hdense : ∀ n, Dense (D n)) (n : ℕ) :
    ∃ q ∈ family p D hdense, D n q :=
  ⟨sequence p D hdense (n + 1), sequence_mem_family p D hdense _,
    (sequence_step p D hdense n).2⟩

theorem exists_filter_meeting_nat (p : P) (D : ℕ → P → Prop)
    (hdense : ∀ n, Dense (D n)) :
    ∃ G : Set P, OrderFilter G ∧ p ∈ G ∧ ∀ n, ∃ q ∈ G, D n q :=
  ⟨family p D hdense, family_filter p D hdense, initial_mem_family p D hdense,
    family_meets p D hdense⟩

/-- Actual Rasiowa--Sikorski construction for every countable requirement
index type, including an empty one. The poset itself need not be countable. -/
theorem exists_filter_meeting [Countable Index] (p : P)
    (D : Index → P → Prop) (hdense : ∀ i, Dense (D i)) :
    ∃ G : Set P, OrderFilter G ∧ p ∈ G ∧ ∀ i, ∃ q ∈ G, D i q := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat Index
  letI : Countable (Option Index) := ⟨fun x => match x with
    | none => 0
    | some i => (f i).succ, by
      intro a b hab
      cases a <;> cases b
      · rfl
      · contradiction
      · contradiction
      · exact congrArg some (hf (Nat.succ.inj hab))⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Option Index)
  let E : ℕ → P → Prop := fun n q =>
    match e n with
    | none => True
    | some i => D i q
  have hE : ∀ n, Dense (E n) := by
    intro n q
    cases hn : e n with
    | none => exact ⟨q, le_refl _, by simp [E, hn]⟩
    | some i =>
      obtain ⟨r, hrq, hrD⟩ := hdense i q
      exact ⟨r, hrq, by simpa [E, hn] using hrD⟩
  obtain ⟨G, hG, hpG, hmeet⟩ := exists_filter_meeting_nat p E hE
  refine ⟨G, hG, hpG, ?_⟩
  intro i
  obtain ⟨n, hn⟩ := he (some i)
  obtain ⟨q, hq, hDq⟩ := hmeet n
  exact ⟨q, hq, by simpa [E, hn] using hDq⟩

end Boffa.GeneralFilters
