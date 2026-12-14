import Boffa.Displacement
import Boffa.PermutationConditions

/-!
# Constructing fiber permutations and compatible forcing conditions

For a prescribed permutation `g` of the first coordinate, this file constructs
the remaining permutations of the second coordinate. The resulting map is
`(x, i) ↦ (g x, σ x i)`, with an explicit inverse. It fixes the protected pairs
and moves every other used pair outside the used set. The final theorem lifts
this map to bit coordinates and constructs a small common extension of a
condition and its image.

All cardinal bounds and choices here are in Lean's ambient metatheory. This
does not yet interpret the construction inside an arbitrary ground model or
establish the forcing theorem or its symmetry lemma.
-/

namespace Boffa.FiberPermutations

open Cardinal

universe u
variable {V K Xi : Type u}

/-- The second coordinates used in a specified row. -/
def fiber (S : Set (V × K)) (x : V) : Set K := {i | (x, i) ∈ S}

theorem mk_fiber_le (S : Set (V × K)) (x : V) : #(fiber S x) ≤ #S := by
  let f : fiber S x → S := fun i => ⟨(x, i.1), i.2⟩
  apply Cardinal.mk_le_of_injective (f := f)
  intro i j hij
  apply Subtype.ext
  exact congrArg (fun z : S => z.1.2) hij

theorem fiber_small {κ : Cardinal.{u}} {S : Set (V × K)}
    (hS : #S < κ) (x : V) : #(fiber S x) < κ :=
  (mk_fiber_le S x).trans_lt hS

/-- A prescribed first-coordinate permutation and a family of second-coordinate
permutations combine into a permutation of pairs. -/
def fiberPerm (g : Equiv.Perm V) (σ : V → Equiv.Perm K) : Equiv.Perm (V × K) where
  toFun := fun c => (g c.1, σ c.1 c.2)
  invFun := fun c => (g.symm c.1, (σ (g.symm c.1)).symm c.2)
  left_inv := by
    rintro ⟨x, i⟩
    simp
  right_inv := by
    rintro ⟨x, i⟩
    simp

@[simp] theorem fiberPerm_apply (g : Equiv.Perm V) (σ : V → Equiv.Perm K)
    (x : V) (i : K) : fiberPerm g σ (x, i) = (g x, σ x i) := rfl

@[simp] theorem fiberPerm_fst (g : Equiv.Perm V) (σ : V → Equiv.Perm K)
    (c : V × K) : (fiberPerm g σ c).1 = g c.1 := rfl

/-- Choose the row permutations from cardinal bounds. No displacing permutation
is an input. The protected pairs may be globally large if each row is small. -/
theorem exists_fiberPerm_of_small_fibers
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hcarrier : κ ≤ #K)
    (S B : Set (V × K)) (g : Equiv.Perm V)
    (hg : ∀ c ∈ B, g c.1 = c.1)
    (hS : ∀ x, #(fiber S x) < κ) (hB : ∀ x, #(fiber B x) < κ) :
    ∃ σ : V → Equiv.Perm K,
      (∀ c ∈ B, fiberPerm g σ c = c) ∧
      (∀ c ∈ S \ B, fiberPerm g σ c ∉ S) := by
  classical
  have hex : ∀ x : V, ∃ σx : Equiv.Perm K,
      (∀ i ∈ fiber B x, σx i = i) ∧
      (∀ i ∈ fiber S x \ fiber B x, σx i ∉ fiber S (g x)) := by
    intro x
    exact Displacement.exists_perm_of_small κ hκ hcarrier
      (fiber S x) (fiber S (g x)) (fiber B x) (hS x) (hS (g x)) (hB x)
  choose σ hfix hmove using hex
  refine ⟨σ, ?_, ?_⟩
  · rintro ⟨x, i⟩ hxi
    exact Prod.ext (hg (x, i) hxi) (hfix x i hxi)
  · rintro ⟨x, i⟩ hxi
    exact hmove x i hxi

/-- Global smallness implies every row bound required by the construction. -/
theorem exists_fiberPerm_of_small
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hcarrier : κ ≤ #K)
    (S B : Set (V × K)) (g : Equiv.Perm V)
    (hg : ∀ c ∈ B, g c.1 = c.1) (hS : #S < κ) (hB : #B < κ) :
    ∃ σ : V → Equiv.Perm K,
      (∀ c ∈ B, fiberPerm g σ c = c) ∧
      (∀ c ∈ S \ B, fiberPerm g σ c ∉ S) :=
  exists_fiberPerm_of_small_fibers κ hκ hcarrier S B g hg
    (fiber_small hS) (fiber_small hB)

/-- Lift the pair permutation while leaving the bit-index coordinate fixed. -/
def bitPerm (g : Equiv.Perm V) (σ : V → Equiv.Perm K) :
    Equiv.Perm ((V × K) × Xi) :=
  Equiv.prodCongr (fiberPerm g σ) (Equiv.refl Xi)

@[simp] theorem bitPerm_apply (g : Equiv.Perm V) (σ : V → Equiv.Perm K)
    (c : V × K) (ξ : Xi) : bitPerm g σ (c, ξ) = (fiberPerm g σ c, ξ) := rfl

theorem bitPerm_fixes (g : Equiv.Perm V) (σ : V → Equiv.Perm K)
    (B : Set (V × K)) (hfix : ∀ c ∈ B, fiberPerm g σ c = c) :
    ∀ c : (V × K) × Xi, c.1 ∈ B → bitPerm g σ c = c := by
  rintro ⟨c, ξ⟩ hc
  exact Prod.ext (hfix c hc) rfl

/-- The pair-coordinate projection of the condition domain is small. -/
theorem projected_domain_small {κ : Cardinal.{u}}
    (p : SmallBits κ ((V × K) × Xi)) :
    #(Prod.fst '' bitDomain p.bits) < κ :=
  Cardinal.mk_image_le.trans_lt p.small

/-- Construct a fiber permutation extending `g` for which the condition and
its image have a common extension. The protected pairs, including all their
bit indices, are fixed. Neither the permutation nor compatibility is assumed.

The only size assumptions are the small domain built into `SmallBits`, a small
protected set, and an infinite cardinal bound no larger than the fiber. -/
theorem exists_compatible_bitPerm
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hcarrier : κ ≤ #K)
    (p : SmallBits κ ((V × K) × Xi)) (B : Set (V × K))
    (g : Equiv.Perm V) (hg : ∀ c ∈ B, g c.1 = c.1) (hB : #B < κ) :
    ∃ (σ : V → Equiv.Perm K) (q : SmallBits κ ((V × K) × Xi)),
      (∀ c : (V × K) × Xi, c.1 ∈ B → bitPerm g σ c = c) ∧
      Extends q.bits p.bits ∧
      Extends q.bits (SmallBits.permute (bitPerm g σ) p).bits := by
  let S : Set (V × K) := Prod.fst '' bitDomain p.bits
  obtain ⟨σ, hfix, hmove⟩ := exists_fiberPerm_of_small κ hκ hcarrier
    S B g hg (projected_domain_small p) hB
  have hfixed : ∀ c : (V × K) × Xi, c.1 ∈ B → bitPerm g σ c = c :=
    bitPerm_fixes g σ B hfix
  have hdisplaced : ∀ c ∈ bitDomain p.bits, c.1 ∉ B →
      bitPerm g σ c ∉ bitDomain p.bits := by
    intro c hc hnot himage
    apply hmove c.1 ⟨⟨c, hc, rfl⟩, hnot⟩
    exact ⟨bitPerm g σ c, himage, rfl⟩
  obtain ⟨q, hqp, hqimage⟩ := SmallBits.compatible_permute hκ p (bitPerm g σ)
    {c | c.1 ∈ B} hfixed hdisplaced
  exact ⟨σ, q, hfixed, hqp, hqimage⟩

end Boffa.FiberPermutations
