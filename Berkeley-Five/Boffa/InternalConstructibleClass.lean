import Boffa.InternalDefinableOperation
import Boffa.InternalCollection

/-!
# The class of members of concrete program-definability stages

Membership in this class is one fixed standard first-order predicate.
The class contains its starting set, is transitive, and contains every
output of the total stage-defining operation. Ground Collection applied
to a fixed formula for ordinal stage witnesses proves that every actual
set of class members is included in a single actual stage.

The hierarchy uses the concrete instruction-program convention. This
module does not claim that the class is a model of ZF, identify it with a
different manuscript coding convention, or prove finite-term representation
or finite support.
-/

namespace Boffa.InternalConstructibleClass

open MembershipLanguage InternalSets InternalFunctionFormulas InternalOrdinals
  InternalOmega InternalTransitiveClosure InternalSatisfactionHierarchy
  InternalSetDefinability

universe u
variable {M : Type u} {E : M → M → Prop}

/-- An element of one actual stage of the concrete hierarchy. -/
def InHierarchy (E : M → M → Prop) (A x : M) : Prop :=
  ∃ α V : M, IsLevel E A α V ∧ E x V

/-- One standard class-membership formula, slots `[A,x]`. -/
def inHierarchyFormula : Formula 2 :=
  (((levelAt 1 0 2).and (Formula.member 3 0)).exists_).exists_

@[simp] theorem realize_inHierarchyFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E inHierarchyFormula env ↔ InHierarchy E (env 0) (env 1) := by
  simp only [inHierarchyFormula, realize_exists, realize_and, realize_levelAt,
    Realize, InHierarchy]
  rfl

def inHierarchyAt {n : ℕ} (A x : Fin n) : Formula n :=
  inHierarchyFormula.rename (binaryVars A x)

@[simp] theorem realize_inHierarchyAt (E : M → M → Prop) {n : ℕ}
    (A x : Fin n) (env : Fin n → M) :
    Realize E (inHierarchyAt A x) env ↔ InHierarchy E (env A) (env x) := by
  simp only [inHierarchyAt, realize_rename, realize_inHierarchyFormula]
  rfl

theorem mem_of_level {A α V x : M} (hV : IsLevel E A α V) (hx : E x V) :
    InHierarchy E A x := ⟨α, V, hV, hx⟩

theorem contains_stage_members {A α V : M} (hV : IsLevel E A α V) :
    ∀ x : M, E x V → InHierarchy E A x := fun _ hx => mem_of_level hV hx

theorem seed_mem (hZF : ZFModel E) (A : M) : InHierarchy E A A :=
  mem_of_level (isLevel_zero hZF A) (mem_transitiveClosure_singleton hZF A)

theorem nonempty (hZF : ZFModel E) (A : M) : ∃ x : M, InHierarchy E A x :=
  ⟨A, seed_mem hZF A⟩

theorem mem_of_mem (hZF : ZFModel E) {A x y : M}
    (hx : InHierarchy E A x) (hy : E y x) : InHierarchy E A y := by
  obtain ⟨α, V, hV, hxV⟩ := hx
  exact mem_of_level hV (isLevel_transitive hZF hV x hxV y hy)

theorem transitive (hZF : ZFModel E) (A : M) :
    ∀ x : M, InHierarchy E A x → ∀ y : M, E y x → InHierarchy E A y :=
  fun _ hx _ hy => mem_of_mem hZF hx hy

/-- Every actual stage is itself a member of the class through its successor. -/
theorem stage_mem (hZF : ZFModel E) {A α V : M} (hV : IsLevel E A α V) :
    InHierarchy E A V :=
  mem_of_level (isLevel_successor hZF hV)
    (levels_mem_successor hZF hV (isLevel_successor hZF hV))

theorem empty_mem (hZF : ZFModel E) (A : M) : InHierarchy E A (empty hZF) :=
  mem_of_level (isLevel_successor hZF (isLevel_zero hZF A)) (empty_mem_Def hZF _)

theorem valid_value_mem (hZF : ZFModel E) {A α e s : M}
    (hgood : InternalDefinableOperation.GoodInput E A α e s) :
    InHierarchy E A (InternalDefinableOperation.value hZF A α e s) := by
  obtain ⟨V, hV, he, hs⟩ := hgood
  exact mem_of_level (isLevel_successor hZF hV)
    (InternalDefinableOperation.value_mem_Def hZF hV he hs)

/-- The empty default also lies in the class, so every total-operation output does. -/
theorem value_mem (hZF : ZFModel E) (A α e s : M) :
    InHierarchy E A (InternalDefinableOperation.value hZF A α e s) := by
  classical
  by_cases hgood : InternalDefinableOperation.GoodInput E A α e s
  · exact valid_value_mem hZF hgood
  · rw [InternalDefinableOperation.value_invalid hZF hgood]
    exact empty_mem hZF A

theorem value_relation_mem (hZF : ZFModel E) {A α e s z : M}
    (hz : InternalDefinableOperation.Value E A α e s z) : InHierarchy E A z := by
  rw [(InternalDefinableOperation.value_iff_eq hZF A α e s z).mp hz]
  exact value_mem hZF A α e s

/-- The ordinal output used by Collection is explicitly first-order definable. -/
def StageWitness (E : M → M → Prop) (A x α : M) : Prop :=
  IsOrdinal E α ∧ ∃ V : M, IsLevel E A α V ∧ E x V

/-- Slots `[x,α,A]`, in the Collection input/output convention. -/
def stageWitnessFormula : Formula 3 :=
  (ordinalFormula.rename (unaryVars 1)).and
    (((levelAt 2 0 3).and (Formula.member 1 0)).exists_)

@[simp] theorem realize_stageWitnessFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E stageWitnessFormula env ↔ StageWitness E (env 2) (env 0) (env 1) := by
  simp only [stageWitnessFormula, realize_and, realize_rename, realize_ordinalFormula,
    realize_exists, realize_levelAt, Realize, StageWitness]
  rfl

theorem inHierarchy_iff_stageWitness (A x : M) :
    InHierarchy E A x ↔ ∃ α : M, StageWitness E A x α := by
  constructor
  · rintro ⟨α, V, hV, hx⟩
    exact ⟨α, isOrdinal_of_isLevel hV, V, hV, hx⟩
  · rintro ⟨α, _, V, hV, hx⟩
    exact ⟨α, V, hV, hx⟩

/-- A set of class members is included in one actual stage. The witnesses
are collected by a standard formula; no external-class Replacement is used. -/
theorem exists_stage_bound (hZF : ZFModel E) (A X : M)
    (hX : ∀ x : M, E x X → InHierarchy E A x) :
    ∃ δ V : M, IsOrdinal E δ ∧ IsLevel E A δ V ∧ Subset E X V := by
  have htotal : ∀ x : M, E x X → ∃ α : M,
      Realize E stageWitnessFormula (extend x (extend α (fun _ : Fin 1 => A))) := by
    intro x hx
    obtain ⟨α, hα⟩ := (inHierarchy_iff_stageWitness A x).mp (hX x hx)
    exact ⟨α, (realize_stageWitnessFormula E _).mpr hα⟩
  obtain ⟨B, hB⟩ := InternalCollection.collection hZF stageWitnessFormula
    (fun _ : Fin 1 => A) X htotal
  obtain ⟨S, hS⟩ := hZF.separation 0 ordinalFormula Fin.elim0 B
  have hSmem : ∀ α : M, E α S ↔ E α B ∧ IsOrdinal E α := by
    intro α
    rw [hS α, realize_ordinalFormula]
    rfl
  have hSord : ∀ α : M, E α S → IsOrdinal E α := fun α hα => ((hSmem α).mp hα).2
  obtain ⟨δ, hδ, hbound⟩ := exists_ordinal_strict_bound hZF hSord
  obtain ⟨V, hV, _⟩ := exists_unique_level hZF A hδ
  refine ⟨δ, V, hδ, hV, ?_⟩
  intro x hx
  obtain ⟨α, hαB, hα⟩ := hB x hx
  obtain ⟨hαord, W, hW, hxW⟩ := (realize_stageWitnessFormula E _).mp hα
  have hαδ := hbound α ((hSmem α).mpr ⟨hαB, hαord⟩)
  exact levels_subset_of_mem hZF hW hV hαδ x hxW

theorem members_inHierarchy_iff_stage_bound (hZF : ZFModel E) (A X : M) :
    (∀ x : M, E x X → InHierarchy E A x) ↔
      ∃ α V : M, IsLevel E A α V ∧ Subset E X V := by
  constructor
  · intro hX
    obtain ⟨α, V, _, hV, hsub⟩ := exists_stage_bound hZF A X hX
    exact ⟨α, V, hV, hsub⟩
  · rintro ⟨α, V, hV, hsub⟩ x hx
    exact mem_of_level hV (hsub x hx)

theorem inHierarchy_iso {N : Type u} {F : N → N → Prop}
    (f : MembershipIso E F) (A x : M) :
    InHierarchy F (f.toEquiv A) (f.toEquiv x) ↔ InHierarchy E A x := by
  have h := realize_iso f inHierarchyFormula (extend A (extend x Fin.elim0))
  exact (realize_inHierarchyFormula F _).symm.trans
    (h.trans (realize_inHierarchyFormula E _))

end Boffa.InternalConstructibleClass
