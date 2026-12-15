import Boffa.BerkeleyRanks
import Boffa.InternalDisplacement

/-!
# Coordinate permutations in the ground model (§§6–7)

The coordinates are pairs of vertices and natural numbers. All permutations,
including the permutations of individual fibres, have graphs in the given
membership model. Small supports use the model's own finite enumerations.
-/

namespace Berkeley.WGroup

open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalWellOrdering InternalFiniteSets InternalOmega
  InternalDisplacement

universe u
variable {M : Type u} {E : M → M → Prop}

def Over (hz : ZFModel E) (I R B C g : M) : Prop :=
  Automorphism E I R B g ∧
  IsBijection E C (product hz I (omega hz)) (product hz I (omega hz)) ∧
  (∀ u v x i y j, Rel E C u v → IsOrderedPair E u x i → IsOrderedPair E v y j →
    Rel E g x y)

def Small (hz : ZFModel E) (I b : M) : Prop :=
  Enumerated E (omega hz) b ∧ Subset E b (product hz I (omega hz))

def Fix (E : M → M → Prop) (C b : M) : Prop :=
  ∀ x, E x b → Rel E C x x

variable (hz : ZFModel E) {I R B C g b c : M}

theorem Small.empty (I : M) : Small hz I (InternalSets.empty hz) :=
  ⟨Ranks.enum_nat hz (empty_mem_omega hz),fun x hx => (mem_empty hz x hx).elim⟩

theorem Small.union (hb : Small hz I b) (hc : Small hz I c) :
    Small hz I (binaryUnion hz b c) :=
  ⟨enumerated_union hz hb.1 hc.1,fun i hi =>
    ((mem_binaryUnion hz i b c).mp hi).elim (hb.2 i) (hc.2 i)⟩

include hz in
/-- Convert an internal bijection to a permutation of the ambient type by
extending by the identity off its domain. -/
theorem permutation {A f : M} (hf : IsBijection E f A A) :
    ∃ σ : M ≃ M, (∀ x, E x A → Rel E f x (σ x)) ∧
      (∀ x y, Rel E f x y → σ x = y) ∧ (∀ x, ¬ E x A → σ x = x) := by
  classical
  let t := fun x => if hx : E x A then Classical.choose (hf.1.1.2 x hx) else x
  have ht : ∀ x, E x A → Rel E f x (t x) := by
    intro x hx
    rw [show t x = _ from dif_pos hx]
    exact Classical.choose_spec (hf.1.1.2 x hx)
  have off : ∀ x, ¬ E x A → t x = x := fun x hx => dif_neg hx
  have mem : ∀ x, E (t x) A ↔ E x A := by
    intro x
    by_cases hx : E x A
    · exact iff_of_true (rel_typed hz hf.1.1.1.1 (ht x hx)).2 hx
    · rw [off x hx]
  have val : ∀ x y, Rel E f x y → t x = y := fun x y hy =>
    hf.1.1.1.2 _ _ _ (ht x (rel_typed hz hf.1.1.1.1 hy).1) hy
  have hi : Function.Injective t := by
    intro x y he
    have hxy : E x A ↔ E y A := (mem x).symm.trans (he ▸ mem y)
    by_cases hx : E x A
    · exact hf.1.2 _ _ _ (ht x hx) (he.symm ▸ ht y (hxy.mp hx))
    · exact (off x hx).symm.trans (he.trans (off y (mt hxy.mpr hx)))
  have hs : Function.Surjective t := by
    intro y
    by_cases hy : E y A
    · obtain ⟨x,h⟩ := hf.2 y hy
      exact ⟨x,val x y h⟩
    · exact ⟨y,off y hy⟩
  exact ⟨Equiv.ofBijective t ⟨hi,hs⟩,ht,val,off⟩

end Berkeley.WGroup
