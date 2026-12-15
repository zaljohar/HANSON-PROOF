import Boffa.InternalChoiceSelection

/-!
# Ground coding of uniformly definable dense families

A single standard formula, with an internal index and fixed parameters,
defines an actual internal family of its fibers. The family graph is built
by Separation and its values are actual subsets of the specified carrier.
This coding does not appeal to arbitrary external-predicate comprehension.

The order considered here is extension by graph inclusion, as in the
constructed partial-function forcing. Density and downward closure are
stated relative to the actual carrier C.
-/

namespace Boffa.InternalDenseFamilies

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalChoiceSelection

universe u
variable {M : Type u} {E : M → M → Prop}

def Dense (E : M → M → Prop) (C d : M) : Prop :=
  ∀ p : M, E p C → ∃ q : M, E q C ∧ Subset E p q ∧ E q d

def DownwardClosed (E : M → M → Prop) (C d : M) : Prop :=
  ∀ p q : M, E p d → E q C → Subset E p q → E q d

/-- Slots `[i,s,C,params]`: s is exactly the bounded fiber at index i. -/
def denseFiberFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 3) :=
  (fiberFormula φ).rename swapArguments

theorem realize_denseFiberFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (i s C : M) :
    Realize E (denseFiberFormula φ) (extend i (extend s (extend C params))) ↔
      IsFiber E φ params s i C := by
  simp only [denseFiberFormula, realize_rename, swap_valuation, realize_fiberFormula]

/-- A genuine ground graph assigning the formula's entire bounded fiber
to each internal index. It exists without internal Choice. -/
noncomputable def definableFamily (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (I C : M) : M :=
  graph hZF (denseFiberFormula φ) (extend C params) I (power hZF C)

theorem rel_definableFamily (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (I C i s : M) :
    Rel E (definableFamily hZF φ params I C) i s ↔
      E i I ∧ IsFiber E φ params s i C := by
  rw [definableFamily, rel_graph, realize_denseFiberFormula]
  constructor
  · rintro ⟨hi, _, hs⟩
    exact ⟨hi, hs⟩
  · rintro ⟨hi, hs⟩
    exact ⟨hi, (mem_power hZF s C).mpr (fun y hy => ((hs y).mp hy).1), hs⟩

theorem definableFamily_function (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (I C : M) :
    IsFunction E (definableFamily hZF φ params I C) I (power hZF C) := by
  refine ⟨⟨graph_relation hZF (denseFiberFormula φ) (extend C params) I
    (power hZF C), ?_⟩, ?_⟩
  · intro i s t his hit
    exact fiber_unique hZF
      ((rel_definableFamily hZF φ params I C i s).mp his).2
      ((rel_definableFamily hZF φ params I C i t).mp hit).2
  · intro i hi
    obtain ⟨s, hs⟩ := exists_fiber hZF φ params i C
    exact ⟨s, (rel_definableFamily hZF φ params I C i s).mpr ⟨hi, hs⟩⟩

theorem definableFamily_members (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 2)} {params : Fin n → M} {I C i s : M}
    (his : Rel E (definableFamily hZF φ params I C) i s) (p : M) :
    E p s ↔ E p C ∧ Realize E φ (extend i (extend p params)) :=
  ((rel_definableFamily hZF φ params I C i s).mp his).2 p

/-- Uniform density of one actual formula gives density of every member
of its actual coded family. -/
theorem definableFamily_dense (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 2)} {params : Fin n → M} {I C : M}
    (hdense : ∀ i : M, E i I → ∀ p : M, E p C →
      ∃ q : M, E q C ∧ Subset E p q ∧ Realize E φ (extend i (extend q params))) :
    ∀ i s : M, E i I → Rel E (definableFamily hZF φ params I C) i s →
      Dense E C s := by
  intro i s hi his p hp
  obtain ⟨q, hq, hpq, hφ⟩ := hdense i hi p hp
  exact ⟨q, hq, hpq, (definableFamily_members hZF his q).mpr ⟨hq, hφ⟩⟩

theorem definableFamily_downwardClosed (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 2)} {params : Fin n → M} {I C : M}
    (hmono : ∀ i : M, E i I → ∀ p q : M, E p C → E q C →
      Subset E p q → Realize E φ (extend i (extend p params)) →
        Realize E φ (extend i (extend q params))) :
    ∀ i s : M, E i I → Rel E (definableFamily hZF φ params I C) i s →
      DownwardClosed E C s := by
  intro i s hi his p q hp hq hpq
  have hp' := (definableFamily_members hZF his p).mp hp
  exact (definableFamily_members hZF his q).mpr
    ⟨hq, hmono i hi p q hp'.1 hq hpq hp'.2⟩

end Boffa.InternalDenseFamilies
