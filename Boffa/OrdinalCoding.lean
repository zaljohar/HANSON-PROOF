import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Concrete von Neumann ordinal codes for the bit indices

An ordinal is represented by the actual set of representations of its
predecessors. Rank equals the original ordinal, proving injectivity. The
result supplies the faithful index coding used by the copied-row construction
when the index type is an ordinal's canonical small representative.
-/

namespace Boffa.OrdinalCoding

universe u

/-- The actual von Neumann set representing an ambient ordinal. -/
noncomputable def ordinalValue (a : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun b : Set.Iio a => ordinalValue b.val)
termination_by a
decreasing_by exact b.property

theorem mem_ordinalValue (a : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ ordinalValue a ↔ ∃ b : Ordinal.{u}, b < a ∧ ordinalValue b = x := by
  rw [ordinalValue, ZFSet.mem_range]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b.val, b.property, hb⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨⟨b, hb⟩, hx⟩

theorem rank_ordinalValue (a : Ordinal.{u}) : ZFSet.rank (ordinalValue a) = a := by
  apply le_antisymm
  · apply ZFSet.rank_le_iff.mpr
    intro x hx
    obtain ⟨b, hb, rfl⟩ := (mem_ordinalValue a x).mp hx
    rw [rank_ordinalValue b]
    exact hb
  · by_contra h
    have hlt : ZFSet.rank (ordinalValue a) < a := lt_of_not_ge h
    have hmem : ordinalValue (ZFSet.rank (ordinalValue a)) ∈ ordinalValue a :=
      (mem_ordinalValue a _).mpr ⟨_, hlt, rfl⟩
    have hrank := ZFSet.rank_lt_of_mem hmem
    rw [rank_ordinalValue (ZFSet.rank (ordinalValue a))] at hrank
    exact (lt_irrefl _ hrank)
termination_by a
decreasing_by
  · exact hb
  · exact hlt

theorem ordinalValue_injective : Function.Injective ordinalValue.{u} := by
  intro a b hab
  simpa only [rank_ordinalValue] using congrArg ZFSet.rank hab

/-- A concrete injective code for every element of an ordinal index type. -/
noncomputable def indexCode (a : Ordinal.{u}) (x : a.ToType) : ZFSet.{u} :=
  ordinalValue (Ordinal.typein (α := a.ToType) (· < ·) x)

theorem indexCode_injective (a : Ordinal.{u}) : Function.Injective (indexCode a) := by
  intro x y h
  exact Ordinal.typein_injective (α := a.ToType) (· < ·) (ordinalValue_injective h)

theorem rank_indexCode_lt (a : Ordinal.{u}) (x : a.ToType) :
    ZFSet.rank (indexCode a x) < a := by
  rw [indexCode, rank_ordinalValue]
  exact Ordinal.typein_lt_self x

end Boffa.OrdinalCoding
