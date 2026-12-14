import Boffa.GenericTransport
import Boffa.ForcingSemantics

/-!
# The actual forcing order as a partial order

Smaller conditions are stronger. This instance identifies the order used by
the recursive forcing semantics with the already proved partial-bit extension
relation; no new extension or compatibility assumption is introduced.
-/

namespace Boffa.SmallBits

universe u
variable {Coord : Type u} {κ : Cardinal.{u}}

instance : PartialOrder (SmallBits κ Coord) where
  le p q := Extends p.bits q.bits
  le_refl p := extends_refl p.bits
  le_trans _ _ _ hpq hqr := extends_trans hqr hpq
  le_antisymm p q hpq hqp := by
    apply ext_bits
    funext c
    cases hp : p.bits c with
    | none =>
        cases hq : q.bits c with
        | none => rfl
        | some b =>
            have h := hpq c b hq
            rw [hp] at h
            cases h
    | some b => exact (hqp c b hp).symm

theorem le_iff_extends (p q : SmallBits κ Coord) :
    p ≤ q ↔ Extends p.bits q.bits := Iff.rfl

theorem dense_iff_order_dense (D : SmallBits κ Coord → Prop) :
    Dense D ↔ ForcingSemantics.Dense D := Iff.rfl

end Boffa.SmallBits
