import Boffa.InternalChoice
import Boffa.InternalFunctionRestrictions
import Boffa.InternalBoundedRecursion

/-!
# Internal Choice for bounded recursion steps

A single actual internal choice graph on the nonempty subsets of B turns
any standard definable, bounded, total step relation into a unique step.
Each step's candidate set is constructed by a genuine Separation instance.
This is internal set Choice; externally selecting witnesses would not
produce the ground recursion graph required here.

The bound B need not be assumed nonempty: totality on the histories that
occur is exactly what guarantees each relevant candidate set is nonempty.
-/

namespace Boffa.InternalChoiceRecursion

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalFunctionRestrictions InternalOrdinals

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The actual subset of allowed values for the step at index i with
history g. The history is one ground object. -/
def IsStepFiber {n : ℕ} (E : M → M → Prop) (φ : Formula (n + 3))
    (params : Fin n → M) (s i g B : M) : Prop :=
  ∀ y : M, E y s ↔ E y B ∧ Realize E φ (extend i (extend g (extend y params)))

def stepWitnessVariables {n : ℕ} : Fin (n + 3) → Fin (n + 3) :=
  Fin.cases 1 (Fin.cases 2 (Fin.cases 0 (fun j => j.succ.succ.succ)))

theorem step_witness_valuation {n : ℕ} (y i g : M) (params : Fin n → M) :
    (fun j => extend y (extend i (extend g params)) (stepWitnessVariables j)) =
      extend i (extend g (extend y params)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem exists_stepFiber (hZF : ZFModel E) {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (i g B : M) :
    ∃ s : M, IsStepFiber E φ params s i g B := by
  obtain ⟨s, hs⟩ := hZF.separation (n + 2) (φ.rename stepWitnessVariables)
    (extend i (extend g params)) B
  refine ⟨s, ?_⟩
  intro y
  simpa only [realize_rename, step_witness_valuation] using hs y

theorem stepFiber_unique (hZF : ZFModel E) {n : ℕ} {φ : Formula (n + 3)}
    {params : Fin n → M} {s t i g B : M}
    (hs : IsStepFiber E φ params s i g B)
    (ht : IsStepFiber E φ params t i g B) : s = t := by
  apply hZF.extensionality
  intro y
  exact (hs y).trans (ht y).symm

def stepFiberVariables {n : ℕ} : Fin (n + 3) → Fin (n + 5) :=
  Fin.cases 2 (Fin.cases 3 (Fin.cases 0 (fun j => j.succ.succ.succ.succ.succ)))

theorem step_fiber_valuation {n : ℕ} (y s i g B : M) (params : Fin n → M) :
    (fun j => extend y (extend s (extend i (extend g (extend B params))))
      (stepFiberVariables j)) = extend i (extend g (extend y params)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

/-- Slots `[s,i,g,B,params]`: s is the full bounded set of permitted values. -/
def stepFiberFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 4) :=
  .all ((Formula.member 0 1).iff
    ((Formula.member 0 4).and (φ.rename stepFiberVariables)))

theorem realize_stepFiberFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) (s i g B : M) :
    Realize E (stepFiberFormula φ) (extend s (extend i (extend g (extend B params)))) ↔
      IsStepFiber E φ params s i g B := by
  simp only [stepFiberFormula, Realize, realize_iff, realize_and, realize_rename,
    step_fiber_valuation, IsStepFiber]
  rfl

def selectedFiberVariables {n : ℕ} : Fin (n + 4) → Fin (n + 6) :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (Fin.cases 4
    (fun j => j.succ.succ.succ.succ.succ.succ))))

theorem selected_fiber_valuation {n : ℕ} (s i g y B c : M) (params : Fin n → M) :
    (fun j => extend s (extend i (extend g (extend y (extend B (extend c params)))))
      (selectedFiberVariables j)) = extend s (extend i (extend g (extend B params))) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

/-- Slots `[i,g,y,B,c,params]`: c selects y from the step's complete fiber. -/
def selectedStepFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 5) :=
  (((stepFiberFormula φ).rename selectedFiberVariables).and (relAt 5 0 3)).exists_

theorem realize_selectedStepFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) (i g y B c : M) :
    Realize E (selectedStepFormula φ)
      (extend i (extend g (extend y (extend B (extend c params))))) ↔
      ∃ s : M, IsStepFiber E φ params s i g B ∧ Rel E c s y := by
  simp only [selectedStepFormula, realize_exists, realize_and, realize_rename,
    selected_fiber_valuation, realize_stepFiberFormula, realize_relAt]
  rfl

/-- Every selected value satisfies the original step relation. -/
theorem selectedStep_implies {n : ℕ} {φ : Formula (n + 3)}
    {params : Fin n → M} {i g y B c : M}
    (hpicks : ∀ s x : M, Rel E c s x → E x s)
    (hy : Realize E (selectedStepFormula φ)
      (extend i (extend g (extend y (extend B (extend c params)))))) :
    E y B ∧ Realize E φ (extend i (extend g (extend y params))) := by
  obtain ⟨s, hs, hsy⟩ := (realize_selectedStepFormula E φ params i g y B c).mp hy
  exact (hs y).mp (hpicks s y hsy)

/-- Nonemptiness of the relevant fiber and the internal choice graph yield
one unique selected output. No external family of choices is introduced. -/
theorem unique_selected_step (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) {B C c i g : M}
    (hC : ∀ s : M, E s C ↔ Subset E s B ∧ ∃ x : M, E x s)
    (hc : IsFunction E c C B)
    (htotal : ∃ y : M, E y B ∧ Realize E φ (extend i (extend g (extend y params)))) :
    ∃! y : M, E y B ∧ Realize E (selectedStepFormula φ)
      (extend i (extend g (extend y (extend B (extend c params))))) := by
  obtain ⟨s, hs⟩ := exists_stepFiber hZF φ params i g B
  have hsC : E s C := by
    apply (hC s).mpr
    refine ⟨fun y hy => ((hs y).mp hy).1, ?_⟩
    obtain ⟨y, hy, hφ⟩ := htotal
    exact ⟨y, (hs y).mpr ⟨hy, hφ⟩⟩
  obtain ⟨y, hsy⟩ := hc.2 s hsC
  refine ⟨y, ⟨(rel_typed hZF hc.1.1 hsy).2,
    (realize_selectedStepFormula E φ params i g y B c).mpr ⟨s, hs, hsy⟩⟩, ?_⟩
  intro z hz
  obtain ⟨t, ht, htz⟩ := (realize_selectedStepFormula E φ params i g z B c).mp hz.2
  have hst := stepFiber_unique hZF hs ht
  subst t
  exact hc.1.2 s z y htz hsy

/-- Internal ZFC constructs a bounded recursion satisfying any standard
step relation that has at least one allowed value for every history. The
returned graph is an actual ground object, even when I is externally
ill-founded or nonstandard. -/
theorem exists_bounded_choice_recursion (hZF : ZFModel E) (hAC : Choice E)
    {I : M} (hI : IsOrdinal E I) {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (B : M)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunction E g i B →
      ∃ y : M, E y B ∧ Realize E φ (extend i (extend g (extend y params)))) :
    ∃ f : M, IsFunction E f I B ∧
      ∀ i y : M, E i I → Rel E f i y →
        Realize E φ (extend i (extend (restrict hZF f i) (extend y params))) := by
  obtain ⟨C, c, hC, hc, hpicks⟩ := exists_choice_on_subsets hZF hAC B
  have hselected : ∀ i : M, E i I → ∀ g : M, IsFunction E g i B →
      ∃! y : M, E y B ∧ Realize E (selectedStepFormula φ)
        (extend i (extend g (extend y (extend B (extend c params))))) := by
    intro i hi g hg
    exact unique_selected_step hZF φ params hC hc (hstep i hi g hg)
  obtain ⟨f, hf, hrec⟩ := InternalBoundedRecursion.exists_bounded_recursion
    hZF hI (selectedStepFormula φ) (extend B (extend c params)) B hselected
  refine ⟨f, hf, ?_⟩
  intro i y hi hiy
  exact (selectedStep_implies hpicks (hrec i y hi hiy)).2

end Boffa.InternalChoiceRecursion
