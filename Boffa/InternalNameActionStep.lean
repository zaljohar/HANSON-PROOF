import Boffa.InternalSetNames
import Boffa.InternalRelationOperations

/-!
# Constructing one internal hereditary-name permutation step

This is a genuine ground-set operation, not an external image of the
membership structure.  Given ground relation graphs `F` and `H` describing
the condition permutation and the already computed action on child names,
Separation produces an actual set of the renamed child-condition pairs.

The recursive global name action is **not** yet supplied here.  Establishing
one graph `H` recursively on every internally coded hereditary name remains
the next construction obligation.
-/

namespace Boffa.InternalNameActionStep

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalSetNames

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Parameter vector `[τ,H,F]`, where `τ` is the original hereditary
name and `H`, `F` are actual ground graphs of the two actions. -/
def actionParams (τ H F : M) : Fin 3 → M :=
  extend τ (extend H (extend F Fin.elim0))

/-- The graph-formula context is `[a,p,τ,H,F]`.  After two existential
quantifiers it is `[q,x,a,p,τ,H,F]`. -/
def actionPairFormula : Formula 5 :=
  ((relAt 4 1 0).and ((relAt 5 1 2).and (relAt 6 0 3))).exists_.exists_

/-- Construct the renamed name by first-order Separation in `D' × P'`.
Both the original name and the action graphs are ordinary ground parameters. -/
noncomputable def actionStep (hZF : ZFModel E)
    (τ H F D' P' : M) : M :=
  graph hZF actionPairFormula (actionParams τ H F) D' P'

/-- The resulting object is actually a ground-coded relation with children
in `D'` and conditions in `P'`. -/
theorem actionStep_typed (hZF : ZFModel E)
    (τ H F D' P' : M) :
    IsRelation E (actionStep hZF τ H F D' P') D' P' := by
  exact graph_relation hZF actionPairFormula (actionParams τ H F) D' P'

/-- Literal characterization of every pair in the constructed ground set.
This is the exact local equation required by rank recursion. -/
theorem actionStep_spec (hZF : ZFModel E)
    (τ H F D' P' a p : M) :
    Rel E (actionStep hZF τ H F D' P') a p ↔
      E a D' ∧ E p P' ∧
      ∃ x q : M, Rel E τ x q ∧ Rel E H x a ∧ Rel E F q p := by
  rw [actionStep, rel_graph]
  simp only [actionPairFormula, actionParams, realize_exists,
    realize_and, realize_relAt]
  rfl

/-- As soon as `D'` is a closed family of hereditary names, the image of
one name is itself an actual hereditary name.  No external replacement of
an arbitrary predicate with a ground set is being made. -/
theorem actionStep_isName (hZF : ZFModel E)
    (τ H F D' P' : M)
    (hD : ClosedNames E P' D') :
    IsName E P' (actionStep hZF τ H F D' P') := by
  exact name_of_relation hZF hD
    (actionStep_typed hZF τ H F D' P')

/-- A pair in the original name is sent to a pair in the actual renamed
name, when both images lie in the stated target domains. -/
theorem child_forward (hZF : ZFModel E)
    (τ H F D' P' x q a p : M)
    (hchild : Rel E τ x q)
    (hx : Rel E H x a) (hq : Rel E F q p)
    (ha : E a D') (hp : E p P') :
    Rel E (actionStep hZF τ H F D' P') a p := by
  exact (actionStep_spec hZF τ H F D' P' a p).2
    ⟨ha, hp, x, q, hchild, hx, hq⟩


/-- The child-pair equation determines the action's value uniquely among
actual ground relation graphs. This is the uniqueness half of the local
step needed by `InternalSetRecursion`. -/
theorem actionStep_unique (hZF : ZFModel E)
    (τ H F D' P' S : M)
    (hS : IsRelation E S D' P')
    (hspec : ∀ a p : M,
      Rel E S a p ↔
        E a D' ∧ E p P' ∧
        ∃ x q : M, Rel E τ x q ∧ Rel E H x a ∧ Rel E F q p) :
    S = actionStep hZF τ H F D' P' := by
  apply graph_ext hZF hS (actionStep_typed hZF τ H F D' P')
  intro a p
  exact (hspec a p).trans (actionStep_spec hZF τ H F D' P' a p).symm

end Boffa.InternalNameActionStep
