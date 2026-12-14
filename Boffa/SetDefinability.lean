import Boffa.MembershipLanguage
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Definable subsets of an actual ambient set

This module gives the definability operation used at successor levels of a
constructible hierarchy. Satisfaction is recursively defined for the existing
pure membership formulas, with every quantifier restricted to the given set.
The collection `Def M` is a separation of the actual powerset of `M`; no
smallness or collection hypothesis is supplied. The subset operation is total,
returning the empty set when a displayed parameter lies outside `M`.

The formulas and finite parameter lists here are external Lean syntax and the
sets are ambient well-founded `ZFSet` objects. This does not provide an
internal satisfaction definition or nonstandard formula codes for arbitrary W.
-/

namespace Boffa.SetDefinability

open MembershipLanguage

universe u

/-- Satisfaction with quantifiers bounded to the actual set `M`. -/
def realize (M : ZFSet.{u}) : {n : ℕ} → Formula n → (Fin n → ZFSet.{u}) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, env => env i = env j
  | _, .member i j, env => env i ∈ env j
  | _, .implies p q, env => realize M p env → realize M q env
  | _, .all p, env => ∀ x : ZFSet.{u}, x ∈ M → realize M p (extend x env)

/-- The bounded interpretation agrees with ordinary satisfaction in the
membership structure whose carrier is exactly the elements of `M`. -/
theorem realize_iff_carrier (M : ZFSet.{u}) {n : ℕ}
    (p : Formula n) (env : Fin n → M.toSet) :
    realize M p (fun i => (env i).val) ↔
      Realize (fun x y : M.toSet => x.val ∈ y.val) p env := by
  induction p with
  | falsum => exact Iff.rfl
  | equal i j => exact Subtype.coe_inj
  | member i j => exact Iff.rfl
  | implies p q ihp ihq => exact imp_congr (ihp env) (ihq env)
  | all p ih =>
      constructor
      · intro h x
        apply (ih (extend x env)).mp
        simpa only [map_extend] using h x.val x.property
      · intro h x hx
        have hh := (ih (extend (⟨x, hx⟩ : M.toSet) env)).mpr (h ⟨x, hx⟩)
        simpa only [map_extend] using hh

/-- Admissibility of a finite parameter tuple in a set structure. -/
def ValidParams (M : ZFSet.{u}) {n : ℕ} (params : Fin n → ZFSet.{u}) : Prop :=
  ∀ i, params i ∈ M

/-- A total concrete definable-subset operation. Invalid parameter tuples
are assigned the empty set. -/
noncomputable def definableSubset (M : ZFSet.{u}) {n : ℕ}
    (p : Formula (n + 1)) (params : Fin n → ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if ValidParams M params then
    ZFSet.sep (fun x => realize M p (extend x params)) M else ∅

theorem mem_definableSubset (M : ZFSet.{u}) {n : ℕ}
    (p : Formula (n + 1)) (params : Fin n → ZFSet.{u}) (x : ZFSet.{u}) :
    x ∈ definableSubset M p params ↔
      ValidParams M params ∧ x ∈ M ∧ realize M p (extend x params) := by
  classical
  by_cases h : ValidParams M params <;> simp [definableSubset, h]

theorem definableSubset_subset (M : ZFSet.{u}) {n : ℕ}
    (p : Formula (n + 1)) (params : Fin n → ZFSet.{u}) :
    definableSubset M p params ⊆ M := by
  intro x hx
  exact ((mem_definableSubset M p params x).mp hx).2.1

theorem definableSubset_invalid (M : ZFSet.{u}) {n : ℕ}
    (p : Formula (n + 1)) (params : Fin n → ZFSet.{u})
    (h : ¬ ValidParams M params) : definableSubset M p params = ∅ := by
  classical
  simp [definableSubset, h]

theorem definableSubset_falsum (M : ZFSet.{u}) {n : ℕ}
    (params : Fin n → ZFSet.{u}) :
    definableSubset M (Formula.falsum : Formula (n + 1)) params = ∅ := by
  apply ZFSet.ext
  intro x
  simp only [mem_definableSubset, realize, and_false, ZFSet.not_mem_empty]

/-- All definable subsets with parameters in `M`, collected by separation
inside its actual powerset. This has no additional universe-smallness premise. -/
noncomputable def Def (M : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ (n : ℕ) (p : Formula (n + 1))
    (params : Fin n → ZFSet.{u}),
    ValidParams M params ∧ definableSubset M p params = x) (ZFSet.powerset M)

theorem mem_Def (M x : ZFSet.{u}) :
    x ∈ Def M ↔ ∃ (n : ℕ) (p : Formula (n + 1))
      (params : Fin n → ZFSet.{u}),
      ValidParams M params ∧ definableSubset M p params = x := by
  rw [Def, ZFSet.mem_sep]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨n, p, params, _, rfl⟩ := h
    exact ZFSet.mem_powerset.mpr (definableSubset_subset M p params)

theorem subset_of_mem_Def {M x : ZFSet.{u}} (hx : x ∈ Def M) : x ⊆ M :=
  ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp hx).1

theorem Def_subset_powerset (M : ZFSet.{u}) : Def M ⊆ ZFSet.powerset M := by
  intro x hx
  exact (ZFSet.mem_sep.mp hx).1

theorem empty_mem_Def (M : ZFSet.{u}) : (∅ : ZFSet.{u}) ∈ Def M := by
  apply (mem_Def M ∅).mpr
  refine ⟨0, .falsum, Fin.elim0, ?_, definableSubset_falsum M Fin.elim0⟩
  intro i
  exact Fin.elim0 i

/-- Every total operation value belongs to `Def M`, including the empty
default for inadmissible parameters. -/
theorem definableSubset_mem_Def (M : ZFSet.{u}) {n : ℕ}
    (p : Formula (n + 1)) (params : Fin n → ZFSet.{u}) :
    definableSubset M p params ∈ Def M := by
  classical
  by_cases h : ValidParams M params
  · exact (mem_Def M _).mpr ⟨n, p, params, h, rfl⟩
  · rw [definableSubset_invalid M p params h]
    exact empty_mem_Def M

/-- The full domain is definable by the parameter-free formula `x = x`. -/
theorem self_mem_Def (M : ZFSet.{u}) : M ∈ Def M := by
  apply (mem_Def M M).mpr
  refine ⟨0, .equal 0 0, Fin.elim0, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · apply ZFSet.ext
    intro x
    rw [mem_definableSubset]
    simp [ValidParams, realize]

/-- For a transitive domain, each of its elements is definable using itself
as a parameter and the formula `x ∈ y`. -/
theorem subset_Def {M : ZFSet.{u}} (hM : M.IsTransitive) : M ⊆ Def M := by
  intro x hx
  apply (mem_Def M x).mpr
  refine ⟨1, .member 0 1, (fun _ => x), (fun _ => hx), ?_⟩
  apply ZFSet.ext
  intro y
  rw [mem_definableSubset]
  change (ValidParams M (fun _ : Fin 1 => x) ∧ y ∈ M ∧ y ∈ x) ↔ y ∈ x
  constructor
  · exact fun h => h.2.2
  · intro hy
    exact ⟨fun _ => hx, hM.mem_trans hy hx, hy⟩

theorem transitive_Def {M : ZFSet.{u}} (hM : M.IsTransitive) : (Def M).IsTransitive := by
  intro x hx y hy
  exact subset_Def hM ((subset_of_mem_Def hx) hy)

end Boffa.SetDefinability
