import Boffa.ForcedUniqueOutput
import Boffa.ForcingSymmetry

/-!
# Fixed generic-row parameters and forcing evaluation

This module isolates the finite-parameter calculation in the proof of Lemma 2.
The underlying name symmetry and its concrete row-action equation remain
explicit hypotheses. In particular, we do NOT postulate that every graph
permutation extends to a hereditary-name permutation.

The input tuple `b` has a fixed external `Fin n` length. This lemma is useful
for any externally fixed `n`; the general *internally finite*, possibly
externally nonstandard, ground tuple still requires the internal proof.
-/

namespace Boffa.FixedRowEvaluation

open Boffa.MembershipLanguage Boffa.ForcingSemantics Boffa.ForcingSymmetry

universe u v w z
variable {P : Type u} {Name : Type v} {X : Type w} {J : Type z}
variable [Preorder P] {F : AtomicForcing P Name}

/-- A concrete row-action equation fixes a row whenever its vertex and
fiber coordinate are fixed. This is independent of any equality of
forcing names chosen to represent an evaluated output. -/
theorem fixed_row (σ : Symmetry F) (row : X → J → Name)
    (g : X ≃ X) (fiber : X → J → J)
    (hRow : ∀ x i, σ.names (row x i) = row (g x) (fiber x i))
    (x : X) (i : J) (hg : g x = x) (hf : fiber x i = i) :
    σ.names (row x i) = row x i := by
  rw [hRow, hg, hf]

/-- The same statement for a finite tuple of row indices. -/
theorem fixed_row_parameters (σ : Symmetry F) (row : X → J → Name)
    (g : X ≃ X) (fiber : X → J → J)
    (hRow : ∀ x i, σ.names (row x i) = row (g x) (fiber x i))
    {n : ℕ} (b : Fin n → X × J)
    (hVertices : ∀ k, g (b k).1 = (b k).1)
    (hFibers : ∀ k, fiber (b k).1 (b k).2 = (b k).2) :
    ∀ k, σ.names (row (b k).1 (b k).2) = row (b k).1 (b k).2 := by
  intro k
  exact fixed_row σ row g fiber hRow (b k).1 (b k).2
    (hVertices k) (hFibers k)

/-- A forcing symmetry preserves all standard formulas when its name
map fixes the complete valuation, not only some selected names. -/
theorem forces_of_fixed_valuation (σ : Symmetry F)
    {n : ℕ} (φ : Formula n) (env : Fin n → Name)
    (hFixed : ∀ k, σ.names (env k) = env k) (p : P) :
    Forces F (σ.condition p) φ env ↔ Forces F p φ env := by
  have hEnv : (fun k => σ.names (env k)) = env := by
    funext k
    exact hFixed k
  simpa only [hEnv] using (Boffa.ForcingSymmetry.forces_iff σ p φ env)

/-- The complete finite row valuation is preserved under the same
hypotheses, so every standard formula in those rows transports unchanged. -/
theorem forces_fixed_rows (σ : Symmetry F) (row : X → J → Name)
    (g : X ≃ X) (fiber : X → J → J)
    (hRow : ∀ x i, σ.names (row x i) = row (g x) (fiber x i))
    {n : ℕ} (b : Fin n → X × J)
    (hVertices : ∀ k, g (b k).1 = (b k).1)
    (hFibers : ∀ k, fiber (b k).1 (b k).2 = (b k).2)
    (φ : Formula n) (p : P) :
    Forces F (σ.condition p) φ
      (fun k => row (b k).1 (b k).2) ↔
    Forces F p φ (fun k => row (b k).1 (b k).2) := by
  apply forces_of_fixed_valuation σ φ _ _ p
  exact fixed_row_parameters σ row g fiber hRow b hVertices hFibers

end Boffa.FixedRowEvaluation
