import Boffa.SetDefinability
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# An actual transitive closure and definability hierarchy

The initial transitive closure is constructed by iterating union, starting
from `{A}`. The hierarchy is an actual ordinal recursion through `ZFSet`,
using the concrete `SetDefinability.Def` operation. For a transitive seed the
recursion satisfies the usual zero, successor, and nonzero-limit equations.

All ordinals, membership, and recursions in this file are ambient Lean/ZFSet
objects. No internal/nonstandard ground-model interpretation is asserted.
-/

namespace Boffa.ConcreteHierarchy

open SetDefinability
open Ordinal Order
open scoped ZFSet

universe u

/-- Repeated unions of the singleton containing `A`. -/
def iteratedMembers (A : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => {A}
  | n + 1 => ⋃₀ iteratedMembers A n

/-- The least transitive set containing `A` as an element: `TC({A})`. -/
noncomputable def tc (A : ZFSet.{u}) : ZFSet.{u} :=
  ⋃₀ ZFSet.range (iteratedMembers A)

theorem mem_tc (A x : ZFSet.{u}) :
    x ∈ tc A ↔ ∃ n : ℕ, x ∈ iteratedMembers A n := by
  rw [tc, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨z, hz, hx⟩
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨n, hx⟩
  · rintro ⟨n, hx⟩
    exact ⟨iteratedMembers A n, ZFSet.mem_range.mpr ⟨n, rfl⟩, hx⟩

theorem self_mem_tc (A : ZFSet.{u}) : A ∈ tc A :=
  (mem_tc A A).mpr ⟨0, by simp [iteratedMembers]⟩

theorem transitive_tc (A : ZFSet.{u}) : (tc A).IsTransitive := by
  intro x hx y hy
  obtain ⟨n, hn⟩ := (mem_tc A x).mp hx
  apply (mem_tc A y).mpr
  exact ⟨n + 1, ZFSet.mem_sUnion.mpr ⟨x, hn, hy⟩⟩

theorem tc_least {A T : ZFSet.{u}} (hT : T.IsTransitive) (hA : A ∈ T) :
    tc A ⊆ T := by
  have hiter : ∀ n, iteratedMembers A n ⊆ T := by
    intro n
    induction n with
    | zero =>
        intro x hx
        have heq : x = A := by simpa [iteratedMembers] using hx
        exact heq ▸ hA
    | succ n ih =>
        intro x hx
        obtain ⟨y, hy, hxy⟩ := ZFSet.mem_sUnion.mp hx
        exact hT.mem_trans hxy (ih hy)
  intro x hx
  obtain ⟨n, hn⟩ := (mem_tc A x).mp hx
  exact hiter n hn

/-- Every membership-closed property holding of `A` holds throughout `TC({A})`.
The property need not itself be represented by a set. -/
theorem tc_induction {A : ZFSet.{u}} {P : ZFSet.{u} → Prop}
    (hA : P A) (hmem : ∀ x, P x → ∀ y, y ∈ x → P y)
    {x : ZFSet.{u}} (hx : x ∈ tc A) : P x := by
  obtain ⟨n, hn⟩ := (mem_tc A x).mp hx
  clear hx
  induction n generalizing x with
  | zero =>
      have heq : x = A := by simpa [iteratedMembers] using hn
      exact heq ▸ hA
  | succ n ih =>
      obtain ⟨y, hy, hxy⟩ := ZFSet.mem_sUnion.mp hn
      exact hmem y (ih hy) x hxy

/-- Cumulative recursion using actual definable subsets at all earlier levels.
For a transitive seed this is the usual Def successor/union limit hierarchy. -/
noncomputable def level (seed : ZFSet.{u}) (a : Ordinal.{u}) : ZFSet.{u} :=
  seed ∪ ⋃₀ (ZFSet.range fun b : Set.Iio a => Def (level seed b.val))
termination_by a
decreasing_by exact b.property

theorem mem_level (seed : ZFSet.{u}) (a : Ordinal.{u}) (x : ZFSet.{u}) :
    x ∈ level seed a ↔ x ∈ seed ∨
      ∃ b : Ordinal.{u}, b < a ∧ x ∈ Def (level seed b) := by
  rw [level, ZFSet.mem_union]
  apply or_congr Iff.rfl
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨z, hz, hx⟩
    obtain ⟨b, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨b.val, b.property, hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨Def (level seed b), ZFSet.mem_range.mpr ⟨⟨b, hb⟩, rfl⟩, hx⟩

theorem seed_subset_level (seed : ZFSet.{u}) (a : Ordinal.{u}) :
    seed ⊆ level seed a := by
  intro x hx
  exact (mem_level seed a x).mpr (Or.inl hx)

@[simp] theorem level_zero (seed : ZFSet.{u}) : level seed 0 = seed := by
  apply ZFSet.ext
  intro x
  simp [mem_level]

theorem level_mono (seed : ZFSet.{u}) {a b : Ordinal.{u}} (hab : a ≤ b) :
    level seed a ⊆ level seed b := by
  intro x hx
  rcases (mem_level seed a x).mp hx with hs | ⟨c, hc, hxc⟩
  · exact (mem_level seed b x).mpr (Or.inl hs)
  · exact (mem_level seed b x).mpr (Or.inr ⟨c, hc.trans_le hab, hxc⟩)

theorem Def_subset_level (seed : ZFSet.{u}) {a b : Ordinal.{u}} (hab : a < b) :
    Def (level seed a) ⊆ level seed b := by
  intro x hx
  exact (mem_level seed b x).mpr (Or.inr ⟨a, hab, hx⟩)

theorem transitive_level {seed : ZFSet.{u}} (hseed : seed.IsTransitive)
    (a : Ordinal.{u}) : (level seed a).IsTransitive := by
  intro x hx y hy
  rcases (mem_level seed a x).mp hx with hs | ⟨b, hb, hxb⟩
  · exact seed_subset_level seed a (hseed.mem_trans hy hs)
  · exact Def_subset_level seed hb
      ((transitive_Def (transitive_level hseed b)).mem_trans hy hxb)
termination_by a
decreasing_by exact hb

theorem level_succ {seed : ZFSet.{u}} (hseed : seed.IsTransitive)
    (a : Ordinal.{u}) : level seed (succ a) = Def (level seed a) := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    rcases (mem_level seed (succ a) x).mp hx with hs | ⟨b, hb, hxb⟩
    · exact subset_Def (transitive_level hseed a) (seed_subset_level seed a hs)
    · rcases eq_or_lt_of_le (lt_succ_iff.mp hb) with rfl | hba
      · exact hxb
      · exact subset_Def (transitive_level hseed a) (Def_subset_level seed hba hxb)
  · intro hx
    exact Def_subset_level seed (lt_succ a) hx

theorem level_limit (seed : ZFSet.{u}) {a : Ordinal.{u}} (ha : IsSuccLimit a) :
    level seed a = ⋃₀ ZFSet.range (fun b : Set.Iio a => level seed b.val) := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    apply ZFSet.mem_sUnion.mpr
    rcases (mem_level seed a x).mp hx with hs | ⟨b, hb, hxb⟩
    · refine ⟨level seed 0, ZFSet.mem_range.mpr ⟨⟨0, ha.pos⟩, rfl⟩, ?_⟩
      exact seed_subset_level seed 0 hs
    · refine ⟨level seed (succ b),
        ZFSet.mem_range.mpr ⟨⟨succ b, ha.succ_lt hb⟩, rfl⟩, ?_⟩
      exact Def_subset_level seed (lt_succ b) hxb
  · intro hx
    obtain ⟨z, hz, hxz⟩ := ZFSet.mem_sUnion.mp hx
    obtain ⟨b, rfl⟩ := ZFSet.mem_range.mp hz
    exact level_mono seed b.property.le hxz

/-- The concrete hierarchy with the manuscript's initial `TC({A})`. -/
noncomputable def LLevel (A : ZFSet.{u}) (a : Ordinal.{u}) : ZFSet.{u} :=
  level (tc A) a

@[simp] theorem LLevel_zero (A : ZFSet.{u}) : LLevel A 0 = tc A :=
  level_zero (tc A)

theorem LLevel_succ (A : ZFSet.{u}) (a : Ordinal.{u}) :
    LLevel A (succ a) = Def (LLevel A a) := level_succ (transitive_tc A) a

theorem LLevel_limit (A : ZFSet.{u}) {a : Ordinal.{u}} (ha : IsSuccLimit a) :
    LLevel A a = ⋃₀ ZFSet.range (fun b : Set.Iio a => LLevel A b.val) :=
  level_limit (tc A) ha

theorem transitive_LLevel (A : ZFSet.{u}) (a : Ordinal.{u}) :
    (LLevel A a).IsTransitive := transitive_level (transitive_tc A) a

/-- Membership in the external class obtained by the concrete hierarchy. -/
def InL (A x : ZFSet.{u}) : Prop := ∃ a : Ordinal.{u}, x ∈ LLevel A a

end Boffa.ConcreteHierarchy
