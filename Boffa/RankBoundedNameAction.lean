import Mathlib.Logic.Equiv.Basic

/-!
# Concrete action on rank-bounded forcing names

This is an executable, structurally recursive action of an equivalence of
forcing conditions on *finite-rank, finitely branching* hereditary names.
It is not the internal transfinite recursion on the full ground set-name
carrier used in the Boffa manuscript. In particular, the model's possibly
nonstandard finite lengths are not represented here.

Unlike the abstract `ForcingSymmetry.Symmetry` interface, the name action
here is constructed from the underlying condition permutation.
-/

namespace Boffa.RankBoundedNameAction

universe u

/-- Names of depth at most `n`, with a finite list of condition-labelled
subnames at each successor level. -/
def Name (P : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => List (Name P n × P)

/-- Concrete hereditary renaming of a finite-rank name. -/
def act {P : Type u} (σ : P ≃ P) : (n : Nat) → Name P n → Name P n
  | 0, _ => PUnit.unit
  | n + 1, xs => xs.map (fun entry => (act σ n entry.1, σ entry.2))

/-- Renaming by the inverse permutation undoes the original renaming. -/
theorem act_symm_act {P : Type u} (σ : P ≃ P) :
    ∀ (n : Nat) (t : Name P n), act σ.symm n (act σ n t) = t := by
  intro n
  induction n with
  | zero =>
      intro t
      cases t
      rfl
  | succ n ih =>
      intro t
      induction t with
      | nil => rfl
      | cons head tail ihTail =>
          rcases head with ⟨a, p⟩
          simp only [act, List.map_cons, ih a, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          exact congrArg (List.cons (a,p)) ihTail

/-- In the opposite direction, renaming followed by inverse renaming
also gives back the initial name. -/
theorem act_act_symm {P : Type u} (σ : P ≃ P) :
    ∀ (n : Nat) (t : Name P n), act σ n (act σ.symm n t) = t := by
  intro n
  induction n with
  | zero =>
      intro t
      cases t
      rfl
  | succ n ih =>
      intro t
      induction t with
      | nil => rfl
      | cons head tail ihTail =>
          rcases head with ⟨a, p⟩
          simp only [act, List.map_cons, ih a, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          exact congrArg (List.cons (a,p)) ihTail

/-- Thus renaming is a genuine equivalence at every fixed finite rank. -/
def nameEquiv {P : Type u} (σ : P ≃ P) (n : Nat) :
    Name P n ≃ Name P n where
  toFun := act σ n
  invFun := act σ.symm n
  left_inv := act_symm_act σ n
  right_inv := act_act_symm σ n

/-- The source-level relation for a labelled child of a successor name. -/
def Child {P : Type u} {n : Nat}
    (a : Name P n) (p : P) (b : Name P (n+1)) : Prop :=
  (a,p) ∈ (show List (Name P n × P) from b)

/-- The image of a labelled child is a labelled child after renaming. -/
theorem child_map {P : Type u} (σ : P ≃ P) {n : Nat}
    {a : Name P n} {p : P} {b : Name P (n+1)}
    (h : Child a p b) :
    Child (act σ n a) (σ p) (act σ (n+1) b) := by
  change (act σ n a, σ p) ∈ b.map (fun entry => (act σ n entry.1, σ entry.2))
  exact List.mem_map.mpr ⟨(a,p),h,rfl⟩

/-- The corresponding equivalence: no extra child pairs are created. -/
theorem child_iff {P : Type u} (σ : P ≃ P) {n : Nat}
    (a : Name P n) (p : P) (b : Name P (n+1)) :
    Child (act σ n a) (σ p) (act σ (n+1) b) ↔ Child a p b := by
  constructor
  · intro h
    have h' := child_map σ.symm h
    simpa [act_symm_act] using h'
  · exact child_map σ

end Boffa.RankBoundedNameAction
