import Boffa.InternalBitForcing
import Boffa.GenericQuotient

/-!
# Exact scope of the auxiliary coordinate quotient

Every coordinate name has an empty membership extension in this particular
atomic structure, while literal forcing equality keeps distinct coordinate
names distinct. Consequently two distinct coordinates witness failure of
Extensionality in every filter quotient of this structure.

This is a guard against identifying the auxiliary coordinate/distinguished-
set structure with a full set-name forcing extension. It is not a
counterexample to the manuscript, whose full set-name construction has not
been instantiated by these Option names.
-/

namespace Boffa.InternalBitScope

open MembershipLanguage InternalFreshConditions InternalBitNames
  InternalBitForcing GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

/-- No quotient object belongs to a coordinate-name class. -/
theorem coordinate_has_no_members (hZF : ZFModel E) (A κ : M)
    (hκ : SuccessorClosed hZF κ)
    (G : Set (BitCondition hZF A κ)) (hG : OrderFilter G)
    (c : Coordinate E A)
    (x : Carrier (atomic hZF A κ hκ) G hG) :
    ¬ relation (atomic hZF A κ hκ) G hG x
      (nameClass (atomic hZF A κ hκ) G hG (some c)) := by
  obtain ⟨a, rfl⟩ := nameClass_surjective (atomic hZF A κ hκ) G hG x
  rintro ⟨p, _hp, hmem⟩
  cases a with
  | none => exact hmem
  | some d => exact hmem

/-- Literal atomic equality does not identify distinct coordinate names
in the quotient. -/
theorem coordinate_classes_ne (hZF : ZFModel E) (A κ : M)
    (hκ : SuccessorClosed hZF κ)
    (G : Set (BitCondition hZF A κ)) (hG : OrderFilter G)
    (c d : Coordinate E A) (hcd : c ≠ d) :
    nameClass (atomic hZF A κ hκ) G hG (some c) ≠
      nameClass (atomic hZF A κ hκ) G hG (some d) := by
  intro h
  obtain ⟨p, _hp, heq⟩ :=
    (nameClass_eq_iff (atomic hZF A κ hκ) G hG (some c) (some d)).mp h
  exact hcd (Option.some.inj heq)

/-- Two distinct coordinates refute Extensionality in this auxiliary
quotient; no genericity or satisfaction assumption is needed. -/
theorem not_extensional (hZF : ZFModel E) (A κ : M)
    (hκ : SuccessorClosed hZF κ)
    (G : Set (BitCondition hZF A κ)) (hG : OrderFilter G)
    (c d : Coordinate E A) (hcd : c ≠ d) :
    ¬ (∀ a b : Carrier (atomic hZF A κ hκ) G hG,
      (∀ x, relation (atomic hZF A κ hκ) G hG x a ↔
        relation (atomic hZF A κ hκ) G hG x b) → a = b) := by
  intro hext
  apply coordinate_classes_ne hZF A κ hκ G hG c d hcd
  apply hext
  intro x
  exact iff_of_false (coordinate_has_no_members hZF A κ hκ G hG c x)
    (coordinate_has_no_members hZF A κ hκ G hG d x)

/-- In particular this coordinate quotient is not a ZF model when the
coordinate carrier has two distinct members. This is a scope theorem for
the auxiliary instance, not a claim about the intended full extension. -/
theorem not_ZFModel (hZF : ZFModel E) (A κ : M)
    (hκ : SuccessorClosed hZF κ)
    (G : Set (BitCondition hZF A κ)) (hG : OrderFilter G)
    (c d : Coordinate E A) (hcd : c ≠ d) :
    ¬ ZFModel (relation (atomic hZF A κ hκ) G hG) := by
  intro hModel
  exact not_extensional hZF A κ hκ G hG c d hcd hModel.extensionality

end Boffa.InternalBitScope
