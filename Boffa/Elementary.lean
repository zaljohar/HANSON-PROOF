import Mathlib.Data.Set.Function
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Elementary components of the Boffa power-set shift

This file proves elementary set-theoretic reductions used on pages 2 and 4 of
`boffa-zfc.pdf`.  It does NOT prove the forcing or model-theoretic claims.
All results here concern ordinary types and sets in Lean's metatheory.
-/

namespace Boffa

/-- Tail of a sequence of natural numbers. -/
def tail (u : ℕ → ℕ) : ℕ → ℕ := fun n => u (n + 1)

/-- Coordinatewise order. -/
def pointwiseLE (u v : ℕ → ℕ) : Prop := ∀ n, u n ≤ v n

/-- Strictly increasing integer sequences, as used to index colors. -/
def StrictSequence (u : ℕ → ℕ) : Prop := StrictMono u

/-- A strictly increasing sequence is pointwise bounded above by its tail. -/
theorem le_tail (u : ℕ → ℕ) (hu : StrictSequence u) :
    pointwiseLE u (tail u) := by
  intro n
  exact le_of_lt (hu (Nat.lt_succ_self n))

/-- Each tail of a strictly increasing sequence is strictly increasing. -/
theorem strict_tail (u : ℕ → ℕ) (hu : StrictSequence u) :
    StrictSequence (tail u) := by
  intro m n hmn
  exact hu (Nat.add_lt_add_right hmn 1)

/-- The coordinatewise minimum is no larger than either argument. -/
def pointwiseMin (u v : ℕ → ℕ) : ℕ → ℕ := fun n => min (u n) (v n)

theorem min_le_left (u v : ℕ → ℕ) :
    pointwiseLE (pointwiseMin u v) u := by
  intro n
  exact _root_.min_le_left _ _

theorem min_le_right (u v : ℕ → ℕ) :
    pointwiseLE (pointwiseMin u v) v := by
  intro n
  exact _root_.min_le_right _ _

/-- A direct image of subsets along an injective map is injective. -/
def directImage (f : α → β) (s : Set α) : Set β :=
  {y | ∃ x, x ∈ s ∧ f x = y}

theorem directImage_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (directImage f) := by
  intro s t hst
  apply Set.ext
  intro x
  have hx (r : Set α) : x ∈ r ↔ f x ∈ directImage f r := by
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    · rintro ⟨a, ha, hax⟩
      have h : a = x := hf hax
      simpa [h] using ha
  have hm : f x ∈ directImage f s ↔ f x ∈ directImage f t := by rw [hst]
  exact (hx s).trans (hm.trans (hx t).symm)

/-- Inverse image of subsets along a surjective map is injective. -/
def inverseImage (f : α → β) (s : Set β) : Set α := {x | f x ∈ s}

theorem inverseImage_injective {f : α → β} (hf : Function.Surjective f) :
    Function.Injective (inverseImage f) := by
  intro s t hst
  apply Set.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  have hm : x ∈ inverseImage f s ↔ x ∈ inverseImage f t := by rw [hst]
  exact hm

/-- Conditional set-power injection from an injection `t ↪ P(u)`. -/
theorem forward_powerset_injection
    (e : α → Set β) (he : Function.Injective e) :
    ∃ f : Set α → Set (Set β), Function.Injective f := by
  exact ⟨directImage e, directImage_injective he⟩

/-- Conditional set-power injection from a surjection `t ↠ P(u)`. -/
theorem backward_powerset_injection
    (q : α → Set β) (hq : Function.Surjective q) :
    ∃ f : Set (Set β) → Set α, Function.Injective f := by
  exact ⟨inverseImage q, inverseImage_injective hq⟩

end Boffa
