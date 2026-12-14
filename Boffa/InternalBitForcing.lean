import Boffa.InternalFreshConditions
import Boffa.InternalBitNames
import Boffa.GenericQuotient

/-!
# Concrete atomic forcing over the actual internal Boolean conditions

The conditions are the ground structure's actual small partial-function
graphs into its constructed two-element Boolean set. All atomic forcing
laws are proved from those graphs. In particular density stability uses a
constructed fresh extension assigning the opposite Boolean value.

The name carrier consists only of coordinate names and one distinguished
set name. This provides a concrete definable nonconstant forcing structure;
it does not assert that the names form a full set-name universe or that its
generic quotient satisfies ZF. No external closure, external well-foundedness,
or atomic-law callback is assumed.
-/

namespace Boffa.InternalBitForcing

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
open InternalBitNames InternalFreshConditions ForcingSemantics GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

abbrev BitCondition (hZF : ZFModel E) (A κ : M) :=
  InternalForcing.Condition hZF A (booleans hZF) κ

/-- A Boolean is assigned when its actual internal code is related to the
coordinate by the condition's ground function graph. -/
def Assigned (hZF : ZFModel E) {A κ : M} (p : BitCondition hZF A κ)
    (c : Coordinate E A) (b : Bool) : Prop := Rel E p.val c.val (codeBool hZF b)

theorem assigned_mono (hZF : ZFModel E) {A κ : M}
    {p q : BitCondition hZF A κ} (hqp : q ≤ p) (c : Coordinate E A) (b : Bool)
    (hp : Assigned hZF p c b) : Assigned hZF q c b :=
  InternalForcing.rel_of_le hZF hqp hp

/-- Internal graph functionality and the constructed distinct Boolean
codes prove that a condition cannot give two different bits to a coordinate. -/
theorem assigned_unique (hZF : ZFModel E) {A κ : M}
    (p : BitCondition hZF A κ) (c : Coordinate E A) (b d : Bool)
    (hb : Assigned hZF p c b) (hd : Assigned hZF p c d) : b = d :=
  codeBool_injective hZF ((InternalForcing.condition_partial hZF p).2
    c.val (codeBool hZF b) (codeBool hZF d) hb hd)

/-- Every assigned internal value is one of the actual Boolean codes. -/
theorem exists_assigned_iff (hZF : ZFModel E) {A κ : M}
    (p : BitCondition hZF A κ) (c : Coordinate E A) :
    (∃ b : Bool, Assigned hZF p c b) ↔ ∃ y : M, Rel E p.val c.val y := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨codeBool hZF b, hb⟩
  · rintro ⟨y, hy⟩
    have hyB := (rel_typed hZF (InternalForcing.condition_partial hZF p).1 hy).2
    obtain ⟨b, rfl⟩ := (mem_booleans_iff_codeBool hZF y).mp hyB
    exact ⟨b, hy⟩

/-- Actual fresh extensions make coordinate decisions dense on the
constructed internal poset. No density or fresh-extension axiom is supplied. -/
theorem decision_dense (hZF : ZFModel E) {A κ : M}
    (hκ : SuccessorClosed hZF κ) (c : Coordinate E A) :
    Dense (fun p : BitCondition hZF A κ => ∃ b : Bool, Assigned hZF p c b) := by
  intro p
  obtain ⟨q, hqp, hq⟩ := exists_extension_assigning hZF hκ p c.val c.property
    ⟨zero hZF, codeBool_mem hZF false⟩
  exact ⟨q, hqp, (exists_assigned_iff hZF q c).mpr hq⟩

/-- If a fixed Boolean assignment is dense below p, p already makes it.
When p is undecided, assigning the opposite bit gives the required actual
counterextension inside the same ground condition set. -/
theorem assigned_stable (hZF : ZFModel E) {A κ : M}
    (hκ : SuccessorClosed hZF κ) (p : BitCondition hZF A κ)
    (c : Coordinate E A) (b : Bool)
    (h : ∀ q : BitCondition hZF A κ, q ≤ p →
      ∃ r : BitCondition hZF A κ, r ≤ q ∧ Assigned hZF r c b) :
    Assigned hZF p c b := by
  classical
  by_cases hassigned : ∃ y : M, Rel E p.val c.val y
  · obtain ⟨y, hy⟩ := hassigned
    obtain ⟨r, hrp, hr⟩ := h p le_rfl
    have hyb : y = codeBool hZF b := (InternalForcing.condition_partial hZF r).2
      c.val y (codeBool hZF b) (InternalForcing.rel_of_le hZF hrp hy) hr
    change Rel E p.val c.val (codeBool hZF b)
    exact hyb ▸ hy
  · let q := freshExtension hZF hκ p c.val c.property (codeBool hZF (!b))
      (codeBool_mem hZF (!b)) hassigned
    have hqp : q ≤ p := freshExtension_le hZF hκ p c.val c.property
      (codeBool hZF (!b)) (codeBool_mem hZF (!b)) hassigned
    have hq : Assigned hZF q c (!b) := rel_freshExtension_at hZF hκ p c.val c.property
      (codeBool hZF (!b)) (codeBool_mem hZF (!b)) hassigned
    obtain ⟨r, hrq, hr⟩ := h q hqp
    have hbad : (!b) = b := assigned_unique hZF r c (!b) b
      (assigned_mono hZF hrq c (!b) hq) hr
    cases b <;> cases hbad

/-- The actual nonconstant atomic forcing structure. Equality is literal
equality of coordinate/distinguished names; membership reads the actual
internal graph's one-assignment. Every interface law is proved here. -/
noncomputable def atomic (hZF : ZFModel E) (A κ : M) (hκ : SuccessorClosed hZF κ) :
    AtomicForcing (BitCondition hZF A κ) (InternalBitNames.Name E A) where
  eqv := fun _ a b => a = b
  member := fun p => InternalBitNames.Member hZF p.val
  eqv_mono := fun _ h => h
  member_mono := by
    intro p q a b hqp h
    cases a with
    | none => exact h.elim
    | some c =>
        cases b with
        | none => exact InternalForcing.rel_of_le hZF hqp h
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
        | none => exact assigned_stable hZF hκ p c true h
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

end Boffa.InternalBitForcing
