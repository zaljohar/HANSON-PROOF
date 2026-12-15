import Boffa.InternalSetRanks
import Boffa.InternalCumulativeProperties
import Boffa.InternalOrdinalUnions

/-!
# Ground Collection from actual hierarchy coverage

Least ordinal levels containing witnesses are uniquely specified by a
standard formula. Functional Replacement collects these least indices, and
the cumulative level at their actual union bounds all required witnesses.
The final theorem discharges hierarchy coverage using the constructed
set-rank theorem, so Collection is derived from ZF alone.
-/

namespace Boffa.InternalCollection

open MembershipLanguage InternalSets InternalFunctionFormulas InternalOrdinals
  InternalCumulativeHierarchy

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Some witness for the given input belongs to the indicated actual level. -/
def WitnessAt (E : M → M → Prop) {n : ℕ} (φ : Formula (n + 2))
    (params : Fin n → M) (x α : M) : Prop :=
  ∃ V : M, IsLevel E α V ∧ ∃ y : M, E y V ∧
    Realize E φ (extend x (extend y params))

def witnessVariables (n : ℕ) : Fin (n + 2) → Fin (n + 4) :=
  Fin.cases 2 (Fin.cases 0 (fun i => i.succ.succ.succ.succ))

/-- Slots `[x,α,params]`. -/
def witnessFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 2) :=
  ((levelAt 2 0).and
    ((Formula.member 0 1).and (φ.rename (witnessVariables n))).exists_).exists_

theorem witness_valuation {n : ℕ} (x α V y : M) (params : Fin n → M) :
    (fun i => extend y (extend V (extend x (extend α params))) (witnessVariables n i)) =
      extend x (extend y params) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i <;> rfl

@[simp] theorem realize_witnessFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (x α : M) :
    Realize E (witnessFormula φ) (extend x (extend α params)) ↔
      WitnessAt E φ params x α := by
  simp only [witnessFormula, realize_exists, realize_and, realize_levelAt, Realize,
    realize_rename, witness_valuation, WitnessAt]
  rfl

def leastVariables (n : ℕ) : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ))

def IsLeastWitness (E : M → M → Prop) {n : ℕ} (φ : Formula (n + 2))
    (params : Fin n → M) (x α : M) : Prop :=
  WitnessAt E φ params x α ∧ ∀ β : M, E β α → ¬ WitnessAt E φ params x β

/-- Slots `[x,α,params]`, suitable for functional Replacement. -/
def leastWitnessFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 2) :=
  (witnessFormula φ).and (.all ((Formula.member 0 2).implies
    ((witnessFormula φ).rename (leastVariables n)).neg))

theorem least_valuation {n : ℕ} (x α β : M) (params : Fin n → M) :
    (fun i => extend β (extend x (extend α params)) (leastVariables n i)) =
      extend x (extend β params) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i <;> rfl

@[simp] theorem realize_leastWitnessFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (x α : M) :
    Realize E (leastWitnessFormula φ) (extend x (extend α params)) ↔
      IsLeastWitness E φ params x α := by
  simp only [leastWitnessFormula, realize_and, realize_witnessFormula, Realize,
    realize_neg, realize_rename, least_valuation, IsLeastWitness]
  rfl

def swapVariables (n : ℕ) : Fin (n + 2) → Fin (n + 2) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

def witnessIndexFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 2) :=
  (witnessFormula φ).rename (swapVariables n)

theorem swap_valuation {n : ℕ} (x α : M) (params : Fin n → M) :
    (fun i => extend α (extend x params) (swapVariables n i)) =
      extend x (extend α params) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i <;> rfl

@[simp] theorem realize_witnessIndexFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (x α : M) :
    Realize E (witnessIndexFormula φ) (extend α (extend x params)) ↔
      WitnessAt E φ params x α := by
  simp only [witnessIndexFormula, realize_rename, swap_valuation, realize_witnessFormula]

theorem witnessAt_ordinal {n : ℕ} {φ : Formula (n + 2)} {params : Fin n → M}
    {x α : M} (h : WitnessAt E φ params x α) : IsOrdinal E α := by
  obtain ⟨V, hV, _⟩ := h
  exact hV.1

theorem leastWitness_unique (hZF : ZFModel E) {n : ℕ} {φ : Formula (n + 2)}
    {params : Fin n → M} {x α β : M}
    (hα : IsLeastWitness E φ params x α) (hβ : IsLeastWitness E φ params x β) : α = β := by
  rcases ordinal_trichotomy hZF (witnessAt_ordinal hα.1) (witnessAt_ordinal hβ.1) with
    hαβ | heq | hβα
  · exact False.elim (hβ.2 α hαβ hα.1)
  · exact heq
  · exact False.elim (hα.2 β hβα hβ.1)

theorem exists_unique_leastWitness (hZF : ZFModel E)
    (hcoverage : ∀ y : M, ∃ α V : M, IsOrdinal E α ∧ IsLevel E α V ∧ E y V)
    {n : ℕ} (φ : Formula (n + 2)) (params : Fin n → M) (x : M)
    (h : ∃ y : M, Realize E φ (extend x (extend y params))) :
    ∃! α : M, IsLeastWitness E φ params x α := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨γ, V, hγ, hV, hyV⟩ := hcoverage y
  have hγw : WitnessAt E φ params x γ := ⟨V, hV, y, hyV, hy⟩
  have hI := isOrdinal_succ hZF hγ
  obtain ⟨α, hα, _⟩ := definable_min hZF (succ hZF γ) hI
    (witnessIndexFormula φ) (extend x params)
    ⟨γ, (mem_succ hZF γ γ).mpr (Or.inr rfl),
      (realize_witnessIndexFormula E φ params x γ).mpr hγw⟩
  have hleast : IsLeastWitness E φ params x α := by
    refine ⟨(realize_witnessIndexFormula E φ params x α).mp hα.2.1, ?_⟩
    intro β hβα hβ
    exact hα.2.2 β (hI.1 α hα.1 β hβα)
      ((realize_witnessIndexFormula E φ params x β).mpr hβ) hβα
  exact ⟨α, hleast, fun β hβ => leastWitness_unique hZF hβ hleast⟩

/-- Functional Replacement of least ordinal witness bounds proves
Collection. Only the hierarchy coverage input remains to be instantiated. -/
theorem collection_of_coverage (hZF : ZFModel E)
    (hcoverage : ∀ y : M, ∃ α V : M, IsOrdinal E α ∧ IsLevel E α V ∧ E y V)
    {n : ℕ} (φ : Formula (n + 2)) (params : Fin n → M) (A : M)
    (h : ∀ x : M, E x A → ∃ y : M, Realize E φ (extend x (extend y params))) :
    ∃ B : M, ∀ x : M, E x A → ∃ y : M, E y B ∧
      Realize E φ (extend x (extend y params)) := by
  have htotal : ∀ x : M, E x A → ∃! α : M,
      Realize E (leastWitnessFormula φ) (extend x (extend α params)) := by
    intro x hx
    obtain ⟨α, hα, huniq⟩ := exists_unique_leastWitness hZF hcoverage φ params x (h x hx)
    exact ⟨α, (realize_leastWitnessFormula E φ params x α).mpr hα,
      fun β hβ => huniq β ((realize_leastWitnessFormula E φ params x β).mp hβ)⟩
  obtain ⟨S, hS⟩ := hZF.replacement n (leastWitnessFormula φ) params A htotal
  have hSord : ∀ α : M, E α S → IsOrdinal E α := by
    intro α hα
    obtain ⟨x, _, hleast⟩ := (hS α).mp hα
    exact witnessAt_ordinal ((realize_leastWitnessFormula E φ params x α).mp hleast).1
  have hU := isOrdinal_union hZF hSord
  refine ⟨level hZF (union hZF S) hU, ?_⟩
  intro x hx
  obtain ⟨α, hα, _⟩ := htotal x hx
  have hαS : E α S := (hS α).mpr ⟨x, hx, hα⟩
  obtain ⟨V, hV, y, hyV, hφ⟩ :=
    ((realize_leastWitnessFormula E φ params x α).mp hα).1
  exact ⟨y, isLevel_mono hZF hV (isLevel_level hZF _ hU)
    (subset_union_of_mem hZF hαS) y hyV, hφ⟩

/-- Ground Collection derived solely from ZF and the constructed internal
set-rank coverage theorem. -/
theorem collection (hZF : ZFModel E) {n : ℕ} (φ : Formula (n + 2))
    (params : Fin n → M) (A : M)
    (h : ∀ x : M, E x A → ∃ y : M, Realize E φ (extend x (extend y params))) :
    ∃ B : M, ∀ x : M, E x A → ∃ y : M, E y B ∧
      Realize E φ (extend x (extend y params)) :=
  collection_of_coverage hZF (InternalSetRanks.exists_level_containing hZF) φ params A h

/-- An input with no witness is assigned the actual empty set. This
converts partial Collection to ordinary Collection without a choice axiom. -/
def totalizedFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 2) :=
  φ.or ((((φ.rename (leastVariables n)).exists_).neg).and (InternalOmega.emptyAt 1))

theorem realize_totalizedFormula (E : M → M → Prop) {n : ℕ} (φ : Formula (n + 2))
    (params : Fin n → M) (x y : M) :
    Realize E (totalizedFormula φ) (extend x (extend y params)) ↔
      Realize E φ (extend x (extend y params)) ∨
        ((¬ ∃ z : M, Realize E φ (extend x (extend z params))) ∧ InternalOmega.IsEmpty E y) := by
  simp only [totalizedFormula, realize_or, realize_and, realize_neg, realize_exists,
    realize_rename, least_valuation, InternalOmega.realize_emptyAt]
  rfl

/-- The actual bound supplies a witness for every input which has any
witness at all. Inputs outside the definable domain impose no requirement. -/
theorem partial_collection (hZF : ZFModel E) {n : ℕ} (φ : Formula (n + 2))
    (params : Fin n → M) (A : M) :
    ∃ B : M, ∀ x : M, E x A →
      (∃ y : M, Realize E φ (extend x (extend y params))) →
      ∃ y : M, E y B ∧ Realize E φ (extend x (extend y params)) := by
  classical
  have htotal : ∀ x : M, E x A → ∃ y : M,
      Realize E (totalizedFormula φ) (extend x (extend y params)) := by
    intro x _
    by_cases h : ∃ y : M, Realize E φ (extend x (extend y params))
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, (realize_totalizedFormula E φ params x y).mpr (Or.inl hy)⟩
    · exact ⟨empty hZF, (realize_totalizedFormula E φ params x (empty hZF)).mpr
        (Or.inr ⟨h, mem_empty hZF⟩)⟩
  obtain ⟨B, hB⟩ := collection hZF (totalizedFormula φ) params A htotal
  refine ⟨B, ?_⟩
  intro x hx hsome
  obtain ⟨y, hyB, hy⟩ := hB x hx
  rcases (realize_totalizedFormula E φ params x y).mp hy with hy | hno
  · exact ⟨y, hyB, hy⟩
  · exact False.elim (hno.1 hsome)

end Boffa.InternalCollection
