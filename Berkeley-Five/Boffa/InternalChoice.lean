import Boffa.InternalFunctions

/-!
# The ordinary internal Axiom of Choice

Choice is stated in its usual set-family form: every set of nonempty sets
has a function selecting an element from each member. The function graph
and all its inputs/outputs belong to the supplied membership structure.
The exact pure-membership sentence is constructed and interpreted below.

This is an explicit model axiom, not Lean's external Classical.choice and
not a closure or preservation principle for the forcing poset. The
manuscript already has a ground model of ZFC. No existence of that ground
model from a consistency assumption is claimed in this module.
-/

namespace Boffa.InternalChoice

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions

universe u
variable {M : Type u} {E : M → M → Prop}

def NonemptyFamily (E : M → M → Prop) (C : M) : Prop :=
  ∀ s : M, E s C → ∃ x : M, E x s

/-- Every member of the selecting graph is an appropriate pair; the
graph is functional and covers the whole family. -/
def IsChoiceFunction (E : M → M → Prop) (f C : M) : Prop :=
  IsFunctional E f ∧
    (∀ z : M, E z f → ∃ s : M, E s C ∧ ∃ x : M, E x s ∧ IsOrderedPair E z s x) ∧
    (∀ s : M, E s C → ∃ x : M, Rel E f s x)

/-- Ordinary Choice for a set of nonempty sets, interpreted in E. -/
def Choice (E : M → M → Prop) : Prop :=
  ∀ C : M, NonemptyFamily E C → ∃ f : M, IsChoiceFunction E f C

/-- The manuscript's ground-model theory: the represented full ZF
schemes together with the ordinary internal Choice axiom. -/
def ZFCModel (E : M → M → Prop) : Prop := ZFModel E ∧ Choice E

/-- Slot `[C]`: every member of C has a member. -/
def nonemptyFamilyFormula : Formula 1 :=
  .all ((Formula.member 0 1).implies (Formula.member 0 1).exists_)

theorem realize_nonemptyFamilyFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E nonemptyFamilyFormula env ↔ NonemptyFamily E (env 0) := by
  simp only [nonemptyFamilyFormula, Realize, realize_exists, NonemptyFamily]
  rfl

/-- Slots `[f,C]`: every graph pair chooses from its first component. -/
def choiceRelationFormula : Formula 2 :=
  .all ((Formula.member 0 1).implies
    ((Formula.member 0 3).and
      ((Formula.member 0 1).and (orderedPairAt 2 1 0)).exists_).exists_)

theorem realize_choiceRelationFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E choiceRelationFormula env ↔
      ∀ z : M, E z (env 0) → ∃ s : M, E s (env 1) ∧
        ∃ x : M, E x s ∧ IsOrderedPair E z s x := by
  simp only [choiceRelationFormula, Realize, realize_exists, realize_and,
    realize_orderedPairAt]
  rfl

/-- Slots `[f,C]`: the selecting graph is functional and total on C. -/
def choiceFunctionFormula : Formula 2 :=
  (functionalAt 0).and (choiceRelationFormula.and
    (.all ((Formula.member 0 2).implies (relAt 2 1 0).exists_)))

theorem realize_choiceFunctionFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E choiceFunctionFormula env ↔ IsChoiceFunction E (env 0) (env 1) := by
  simp only [choiceFunctionFormula, realize_and, realize_functionalAt,
    realize_choiceRelationFormula, Realize, realize_exists, realize_relAt,
    IsChoiceFunction]
  rfl

/-- An actual sentence in the pure membership language expressing Choice. -/
def choiceSentence : Formula 0 :=
  .all (nonemptyFamilyFormula.implies choiceFunctionFormula.exists_)

theorem realize_choiceSentence (E : M → M → Prop) :
    Realize E choiceSentence Fin.elim0 ↔ Choice E := by
  simp only [choiceSentence, Realize, realize_nonemptyFamilyFormula,
    realize_exists, realize_choiceFunctionFormula, Choice]
  rfl

/-- The selected output really belongs to its input set. Graph typing
and internal pair injectivity exclude any spurious representation. -/
theorem choiceFunction_picks (hZF : ZFModel E) {f C s x : M}
    (hf : IsChoiceFunction E f C) (hsx : Rel E f s x) : E x s := by
  have hmem := (rel_iff_mem_orderedPair hZF f s x).mp hsx
  obtain ⟨a, _, b, hba, hp⟩ := hf.2.1 _ hmem
  have heq : orderedPair hZF s x = orderedPair hZF a b :=
    (isOrderedPair_iff hZF _ a b).mp hp
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hZF s x a b).mp heq
  exact hba

theorem choiceFunction_function (hZF : ZFModel E) {f C : M}
    (hf : IsChoiceFunction E f C) : IsFunction E f C (union hZF C) := by
  refine ⟨⟨?_, hf.1⟩, hf.2.2⟩
  intro z hz
  obtain ⟨s, hs, x, hxs, hp⟩ := hf.2.1 z hz
  exact ⟨s, hs, x, (mem_union hZF x C).mpr ⟨s, hs, hxs⟩, hp⟩

/-- An actual internal set containing every nonempty subset of B. -/
theorem exists_nonemptySubsets (hZF : ZFModel E) (B : M) :
    ∃ C : M, ∀ s : M, E s C ↔ Subset E s B ∧ ∃ x : M, E x s := by
  let φ : Formula 1 := (Formula.member 0 1).exists_
  obtain ⟨C, hC⟩ := hZF.separation 0 φ Fin.elim0 (power hZF B)
  refine ⟨C, ?_⟩
  intro s
  rw [hC s, mem_power hZF s B]
  simp only [φ, realize_exists, Realize]
  rfl

/-- Ordinary internal Choice provides one actual choosing graph for all
nonempty internal subsets of a prescribed bound B. -/
theorem exists_choice_on_subsets (hZF : ZFModel E) (hAC : Choice E) (B : M) :
    ∃ C c : M,
      (∀ s : M, E s C ↔ Subset E s B ∧ ∃ x : M, E x s) ∧
      IsFunction E c C B ∧ ∀ s x : M, Rel E c s x → E x s := by
  obtain ⟨C, hC⟩ := exists_nonemptySubsets hZF B
  obtain ⟨c, hc⟩ := hAC C (fun s hs => ((hC s).mp hs).2)
  refine ⟨C, c, hC, ⟨⟨?_, hc.1⟩, hc.2.2⟩, ?_⟩
  · intro z hz
    obtain ⟨s, hs, x, hxs, hp⟩ := hc.2.1 z hz
    exact ⟨s, hs, x, ((hC s).mp hs).1 x hxs, hp⟩
  · intro s x hsx
    exact choiceFunction_picks hZF hc hsx

end Boffa.InternalChoice
