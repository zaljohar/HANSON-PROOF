import Boffa.SmallBitsOrder
import Boffa.GenericQuotient

/-!
# A concrete atomic forcing structure for the actual bit conditions

The names are coordinate points `some c` and one distinguished set name
`none`. The atomic assertion `some c ∈ none` is forced exactly when the
condition assigns true at c; all other membership atoms are false. Equality
is literal equality of these names. Every atomic-interface requirement,
including density stability, is proved from the actual partial-bit forcing.

The quotient membership is identified with the already constructed union
of a directed family. This is a concrete instance of the forcing/truth
machinery, not a construction or assertion of a model of ZF.
-/

namespace Boffa.BitForcing

open ForcingSemantics GenericQuotient

universe u
variable {Coord : Type u} {κ : Cardinal.{u}}

/-- If a coordinate is densely true below p, p already assigns true there.
A missing decision is refuted by the actual fresh false extension. -/
theorem true_stable (hκ : Cardinal.aleph0 ≤ κ)
    (p : SmallBits κ Coord) (c : Coord)
    (h : ∀ q : SmallBits κ Coord, q ≤ p →
      ∃ r : SmallBits κ Coord, r ≤ q ∧ r.bits c = some true) :
    p.bits c = some true := by
  cases hp : p.bits c with
  | none =>
      let q := SmallBits.assign hκ p c false
      have hfresh : c ∉ bitDomain p.bits := by
        rintro ⟨b, hb⟩
        rw [hp] at hb
        cases hb
      have hqp : q ≤ p := SmallBits.assign_fresh_extends hκ p c false hfresh
      obtain ⟨r, hrq, hr⟩ := h q hqp
      have hfalse : r.bits c = some false := hrq c false (SmallBits.assign_at hκ p c false)
      rw [hfalse] at hr
      cases hr
  | some b =>
      cases b with
      | false =>
          obtain ⟨r, hrp, hr⟩ := h p le_rfl
          have hfalse : r.bits c = some false := hrp c false hp
          rw [hfalse] at hr
          cases hr
      | true => rfl

def member (p : SmallBits κ Coord) : Option Coord → Option Coord → Prop
  | some c, none => p.bits c = some true
  | _, _ => False

/-- The concrete nonconstant atomic structure. No atomic law is supplied
by the caller; all are proved from the actual conditions and fresh updates. -/
def atomic (hκ : Cardinal.aleph0 ≤ κ) :
    AtomicForcing (SmallBits κ Coord) (Option Coord) where
  eqv := fun _ a b => a = b
  member := member
  eqv_mono := fun _ h => h
  member_mono := by
    intro p q a b hqp h
    cases a with
    | none => exact h.elim
    | some c =>
        cases b with
        | none => exact hqp c true h
        | some d => exact h.elim
  eqv_stable := by
    intro p a b h
    obtain ⟨r, _, hr⟩ := h p le_rfl
    exact hr
  member_stable := by
    intro p a b h
    cases a with
    | none =>
        obtain ⟨r, _, hr⟩ := h p le_rfl
        exact hr
    | some c =>
        cases b with
        | none => exact true_stable hκ p c h
        | some d =>
            obtain ⟨r, _, hr⟩ := h p le_rfl
            exact hr
  eqv_refl := fun _ _ => rfl
  eqv_symm := fun _ _ _ h => h.symm
  eqv_trans := fun _ _ _ _ h₁ h₂ => h₁.trans h₂
  member_congr := by
    intro p a b a' b' ha hb
    subst a'
    subst b'
    rfl

/-- The resulting quotient membership reads the actual directed union bit.
It is not an uninterpreted relation chosen merely to satisfy the interface. -/
theorem quotient_member_iff_union (hκ : Cardinal.aleph0 ≤ κ)
    (G : Set (SmallBits κ Coord)) (hG : OrderFilter G) (c : Coord) :
    relation (atomic hκ) G hG
      (nameClass (atomic hκ) G hG (some c)) (nameClass (atomic hκ) G hG none) ↔
      GenericCopy.union G c = some true := by
  change (∃ p ∈ G, p.bits c = some true) ↔ _
  have hdir : GenericCopy.DirectedFamily G := hG.directed
  exact (GenericCopy.union_some_iff G hdir c true).symm

end Boffa.BitForcing
