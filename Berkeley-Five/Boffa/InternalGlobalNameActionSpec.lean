import Boffa.InternalNameActionInverse
import Boffa.InternalSetRecursion

/-!
# Global hereditary-name action: exact internal proof obligation

The ground set of *all* hereditary forcing names does not exist: the names
form a proper class. The target is a single first-order formula defining a
class-function, with an actual set-graph for its restriction to each ground
set of names. This file states the required semantics without postulating
existence, or introducing a custom axiom or `sorry`.

The mathematical construction is documented in
`GLOBAL_NAME_ACTION_RECURSION.md`.
-/

namespace Boffa.InternalGlobalNameActionSpec

open MembershipLanguage InternalSets InternalFunctionFormulas InternalSetNames
  InternalNameActionStep InternalNameActionInverse

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A ground-coded condition bijection, given by its actual relation graph.
The existence of this graph is proved separately by the internal forcing
construction. -/
def ConditionPermutation (P F : M) (π : M ≃ M) : Prop :=
  Represents E F P P π

/-- Correct relational equation for a name action induced by an externally
specified condition bijection. This proposition is only a *specification*;
its existence is the unfinished global recursion theorem. -/
def ActionEquation (P : M) (π : M ≃ M) (h : M → M) : Prop :=
  (∀ τ : M, IsName E P τ → IsName E P (h τ)) ∧
  (∀ τ : M, IsName E P τ → ∀ ρ p : M,
    Rel E (h τ) ρ p ↔
      ∃ ρ₀ p₀ : M, Rel E τ ρ₀ p₀ ∧
        ρ = h ρ₀ ∧ p = π p₀)

/-- Two-sided inverse data, to be proved using a second internal recursion
for the inverse condition permutation. -/
def InverseActionEquation (P : M) (π : M ≃ M)
    (forward backward : M → M) : Prop :=
  ActionEquation (E := E) P π forward ∧
  ActionEquation (E := E) P π.symm backward ∧
  (∀ τ : M, IsName E P τ → backward (forward τ) = τ) ∧
  (∀ τ : M, IsName E P τ → forward (backward τ) = τ)

/-- In ZF there is no actual ground set containing every object. Hence a
universal *set-sized* name-action graph is not the appropriate endpoint. -/
theorem no_universal_ground_set (hZF : ZFModel E) :
    ¬ ∃ U : M, ∀ x : M, E x U := by
  rintro ⟨U, hU⟩
  exact (not_mem_self hZF U) (hU U)

/-- Every child of a hereditary forcing name is itself a name, with its
condition in the ground condition set. This is the induction step needed
for the proper class recursion. -/
theorem child_is_name (hZF : ZFModel E) {P τ ρ p : M}
    (hτ : IsName E P τ) (hchild : Rel E τ ρ p) :
    IsName E P ρ ∧ E p P :=
  name_child hZF hτ hchild

/-- A candidate class action sends each hereditary-name child-condition
pair to the matching renamed pair. This is a consequence of its exact
recursive equation, not an axiom. -/
theorem action_maps_child {P : M} {π : M ≃ M}
    {h : M → M} (hh : ActionEquation (E := E) P π h)
    {τ ρ p : M} (hτ : IsName E P τ)
    (hchild : Rel E τ ρ p) :
    Rel E (h τ) (h ρ) (π p) := by
  exact (hh.2 τ hτ (h ρ) (π p)).2 ⟨ρ, p, hchild, rfl, rfl⟩

end Boffa.InternalGlobalNameActionSpec
