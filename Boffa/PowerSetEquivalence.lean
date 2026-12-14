import Boffa.Obligations
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# The conditional Cantor--Bernstein reduction

This theorem completes the elementary two-map reduction for ambient sets.
Constructing `CodingMaps` in the same first-order inner model and identifying
the internal power sets and Scott cardinals are separate obligations.
-/

namespace Boffa

universe u v
variable {α : Type u} {β : Type v}

theorem codingMaps_powerset_bijection (c : CodingMaps α β) :
    ∃ f : Set α → Set (Set β), Function.Bijective f := by
  exact Function.Embedding.schroeder_bernstein
    (directImage_injective c.encode_injective)
    (inverseImage_injective c.decode_surjective)

theorem codingMaps_powerset_equiv (c : CodingMaps α β) :
    Nonempty (Set α ≃ Set (Set β)) := by
  obtain ⟨f, hf⟩ := codingMaps_powerset_bijection c
  exact ⟨Equiv.ofBijective f hf⟩

end Boffa
