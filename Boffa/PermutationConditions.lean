import Boffa.ForcingConditions
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Permuting small partial Boolean conditions

This file proves the actual transport and overlap calculation, including the
cardinality bound on the common extension. This module takes a permutation
moving the unprotected domain as input; `FiberPermutations.lean` constructs it
for the manuscript's coordinate fibers. The forcing theorem and application
inside a nonstandard model remain separate obligations. All cardinal arithmetic
here is in Lean's ambient metatheory.
-/

namespace Boffa

universe u
variable {Coord : Type u}

def bitDomain (p : PartialBits Coord) : Set Coord :=
  {c | ∃ b, p c = some b}

def permuteBits (π : Equiv.Perm Coord) (p : PartialBits Coord) : PartialBits Coord :=
  fun c => p (π.symm c)

@[simp] theorem permuteBits_apply (π : Equiv.Perm Coord)
    (p : PartialBits Coord) (c : Coord) :
    permuteBits π p (π c) = p c := by
  simp [permuteBits]

theorem bitDomain_permuteBits (π : Equiv.Perm Coord) (p : PartialBits Coord) :
    bitDomain (permuteBits π p) = π '' bitDomain p := by
  ext c
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨π.symm c, ⟨b, hb⟩, π.apply_symm_apply c⟩
  · rintro ⟨x, ⟨b, hb⟩, rfl⟩
    exact ⟨b, by simpa using hb⟩

theorem bitDomain_joinBits (p q : PartialBits Coord) :
    bitDomain (joinBits p q) = bitDomain p ∪ bitDomain q := by
  ext c
  cases hq : q c with
  | none => simp [bitDomain, joinBits, hq]
  | some b => simp [bitDomain, joinBits, hq]

/-- Displacing the unprotected domain suffices for agreement with the image.
The overlap and agreement are derived here, not included as hypotheses. -/
theorem agreeOnOverlap_permute_of_displacement
    (p : PartialBits Coord) (π : Equiv.Perm Coord) (fixedSet : Set Coord)
    (hfix : ∀ c ∈ fixedSet, π c = c)
    (hmove : ∀ c ∈ bitDomain p, c ∉ fixedSet → π c ∉ bitDomain p) :
    AgreeOnOverlap p (permuteBits π p) := by
  intro c b d hp hq
  have hx : π.symm c ∈ bitDomain p := ⟨d, hq⟩
  have hxfixedSet : π.symm c ∈ fixedSet := by
    by_contra hnot
    have hdisjoint := hmove (π.symm c) hx hnot
    apply hdisjoint
    simpa using (show c ∈ bitDomain p from ⟨b, hp⟩)
  have heq : π.symm c = c := by
    simpa using (hfix (π.symm c) hxfixedSet).symm
  have hp' : p (π.symm c) = some b := by simpa [heq] using hp
  exact Option.some.inj (hp'.symm.trans hq)

theorem compatible_permute_of_displacement
    (p : PartialBits Coord) (π : Equiv.Perm Coord) (fixedSet : Set Coord)
    (hfix : ∀ c ∈ fixedSet, π c = c)
    (hmove : ∀ c ∈ bitDomain p, c ∉ fixedSet → π c ∉ bitDomain p) :
    ∃ q : PartialBits Coord, Extends q p ∧ Extends q (permuteBits π p) := by
  exact ⟨joinBits p (permuteBits π p),
    joinBits_extends_left p (permuteBits π p)
      (agreeOnOverlap_permute_of_displacement p π fixedSet hfix hmove),
    joinBits_extends_right p (permuteBits π p)⟩

/-- The domain size bound used in the manuscript's forcing. -/
structure SmallBits (κ : Cardinal.{u}) (Coord : Type u) where
  bits : PartialBits Coord
  small : Cardinal.mk (bitDomain bits) < κ

namespace SmallBits

def permute {κ : Cardinal.{u}} (π : Equiv.Perm Coord) (p : SmallBits κ Coord) :
    SmallBits κ Coord where
  bits := permuteBits π p.bits
  small := by
    rw [bitDomain_permuteBits, Cardinal.mk_image_eq π.injective]
    exact p.small

/-- Finite unions of domains of size less than an infinite cardinal remain
small. Regularity is not needed for this two-condition union. -/
def join {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (p q : SmallBits κ Coord) : SmallBits κ Coord where
  bits := joinBits p.bits q.bits
  small := by
    rw [bitDomain_joinBits]
    exact (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hκ p.small q.small)

theorem compatible_permute {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (p : SmallBits κ Coord) (π : Equiv.Perm Coord) (fixedSet : Set Coord)
    (hfix : ∀ c ∈ fixedSet, π c = c)
    (hmove : ∀ c ∈ bitDomain p.bits, c ∉ fixedSet → π c ∉ bitDomain p.bits) :
    ∃ q : SmallBits κ Coord,
      Extends q.bits p.bits ∧ Extends q.bits (permute π p).bits := by
  refine ⟨join hκ p (permute π p), ?_, ?_⟩
  · exact joinBits_extends_left p.bits (permuteBits π p.bits)
      (agreeOnOverlap_permute_of_displacement p.bits π fixedSet hfix hmove)
  · exact joinBits_extends_right p.bits (permuteBits π p.bits)

end SmallBits

end Boffa
