import Boffa.NeighborhoodEncoding

/-!
# Abstract compatibility calculation for Lemma 2 (§3)

Partial forcing conditions are modeled here as `Coord → Option Bool`.
This file proves that conditions which agree on their overlap have a
common extension; in particular, two conditions are compatible when
any overlap is restricted to a fixed set on which they agree.

It does NOT establish existence of coordinate permutations with the
required support-displacement property, nor the closure of the
<κ-sized forcing, nor forcing symmetry.
-/

namespace Boffa

universe u
variable {Coord : Type u}

/-- A partial Boolean condition, represented as an optional value. -/
abbrev PartialBits (Coord : Type u) := Coord → Option Bool

/-- Extension order: `q` extends `p` if all decisions made by `p`
are preserved in `q`. -/
def Extends (q p : PartialBits Coord) : Prop :=
  ∀ c b, p c = some b → q c = some b

/-- A pair of conditions agree wherever both make a decision. -/
def AgreeOnOverlap (p q : PartialBits Coord) : Prop :=
  ∀ c b d, p c = some b → q c = some d → b = d

/-- If conditions agree on their overlap, right-biased union is defined
and extends each condition. -/
def joinBits (p q : PartialBits Coord) : PartialBits Coord :=
  fun c => match q c with
  | some b => some b
  | none => p c

/-- Their join preserves all decisions made by the right condition. -/
theorem joinBits_extends_right (p q : PartialBits Coord) :
    Extends (joinBits p q) q := by
  intro c b hq
  simp [joinBits, hq]

/-- Under agreement, their join also extends the left condition. -/
theorem joinBits_extends_left (p q : PartialBits Coord)
    (h : AgreeOnOverlap p q) :
    Extends (joinBits p q) p := by
  intro c b hp
  cases hq : q c with
  | none => simp [joinBits, hq, hp]
  | some d =>
      have hbd : b = d := h c b d hp hq
      simp [joinBits, hq, hbd, hp]

/-- The key calculation of §3: if overlap lies in `fixed` and the conditions
agree there, the two conditions admit a common extension. -/
theorem compatible_of_fixed_overlap (p q : PartialBits Coord)
    (fixed : Set Coord)
    (hoverlap : ∀ c b d, p c = some b → q c = some d → c ∈ fixed)
    (hagrees : ∀ c ∈ fixed, ∀ b d, p c = some b → q c = some d → b = d) :
    ∃ r : PartialBits Coord, Extends r p ∧ Extends r q := by
  have hcompat : AgreeOnOverlap p q := by
    intro c b d hp hq
    exact hagrees c (hoverlap c b d hp hq) b d hp hq
  exact ⟨joinBits p q, joinBits_extends_left p q hcompat,
    joinBits_extends_right p q⟩

/-- Agreement is symmetric. -/
theorem agreeOnOverlap_symm (p q : PartialBits Coord) :
    AgreeOnOverlap p q → AgreeOnOverlap q p := by
  intro h c b d hq hp
  exact (h c d b hp hq).symm

end Boffa
