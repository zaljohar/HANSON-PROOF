import Boffa.InternalSetRecursion
import Boffa.InternalFiniteSequences

/-!
# Actual internally finite dependent choice without Choice

One fixed formula gives the allowed outputs of each actual history.
If every history already satisfying that formula can be extended, internal
omega induction constructs a complete actual graph of any specified internal
finite length. No output bound, unique-output premise, internal Choice, or
external standardness is required. The induction predicate is an explicit
standard formula about existence of actual recursion graphs.

The finite witness-selection corollary applies this result to an actual
input sequence. These are generic finite assembly theorems; their step
premises remain explicit and must be proved by concrete applications.
-/

namespace Boffa.InternalFiniteChoiceRecursion

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalFunctionRestrictions InternalOrdinals
  InternalOmega InternalUnboundedFunctions InternalBoundedRecursion
  InternalTransfiniteRecursion InternalFiniteSequences

universe u
variable {M : Type u} {E : M → M → Prop}

/-- In `[f,k,m,params]`, select `[f,k,params]`. -/
def existsRecursionVars {n : ℕ} : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))

theorem existsRecursion_valuation {n : ℕ} (f k m : M) (params : Fin n → M) :
    (fun i => extend f (extend k (extend m params)) (existsRecursionVars i)) =
      extend f (extend k params) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

/-- Slots `[k,m,params]`: if k is included in m, a recursion on k exists. -/
def finiteRecursionFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 2) :=
  (subsetFormula.rename (binaryVars 0 1)).implies
    (((recursionFormula φ).rename existsRecursionVars).exists_)

theorem realize_finiteRecursionFormula {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (k m : M) :
    Realize E (finiteRecursionFormula φ) (extend k (extend m params)) ↔
      (Subset E k m → ∃ f : M, IsRecursion E φ params k f) := by
  simp only [finiteRecursionFormula, Realize, realize_rename,
    realize_subsetFormula, realize_exists, existsRecursion_valuation,
    realize_recursionFormula]
  rfl

/-- One allowed next value extends an actual recursion on an internal ordinal. -/
theorem extend_finite_recursion (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {k f y : M}
    (hk : IsOrdinal E k) (hf : IsRecursion E φ params k f)
    (hy : Step E φ params k f y) :
    IsRecursion E φ params (succ hZF k) (update hZF f k y) := by
  have hrest : restrict hZF f k = f := by
    obtain ⟨B, hfB⟩ := functionOn_bound hZF hf.1
    exact restrict_eq_self hZF hfB.1.1
  have hy' : Step E φ params k (restrict hZF f k) y := by
    rw [hrest]
    exact hy
  exact (InternalSetRecursion.extend_recursion hZF hk.1 (not_mem_self hZF k)
    (fun _ hx => hx) hf hy').2

/-- Internally finite dependent choice for a fixed standard step formula.
Only histories already obeying the rule need a next value. -/
theorem exists_finite_choice_recursion (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) {m : M}
    (hm : IsNatural E m)
    (hstep : ∀ i : M, E i m → ∀ g : M, IsRecursion E φ params i g →
      ∃ y : M, Step E φ params i g y) :
    ∃ f : M, IsRecursion E φ params m f := by
  have hind := omega_induction hZF (finiteRecursionFormula φ) (extend m params) ?_ ?_
  · exact (realize_finiteRecursionFormula φ params m m).mp
      (hind m ((mem_omega hZF m).mpr hm)) (fun _ hx => hx)
  · apply (realize_finiteRecursionFormula φ params (empty hZF) m).mpr
    intro _
    refine ⟨empty hZF, functionOn_of_function (isFunction_empty hZF (empty hZF)), ?_⟩
    intro i hi
    exact False.elim (mem_empty hZF i hi)
  · intro k hk ih
    apply (realize_finiteRecursionFormula φ params (succ hZF k) m).mpr
    intro hsub
    have hkm : Subset E k m := fun i hi =>
      hsub i ((mem_succ hZF i k).mpr (Or.inl hi))
    obtain ⟨f, hf⟩ := (realize_finiteRecursionFormula φ params k m).mp ih hkm
    have hkinm : E k m := hsub k ((mem_succ hZF k k).mpr (Or.inr rfl))
    obtain ⟨y, hy⟩ := hstep k hkinm f hf
    exact ⟨update hZF f k y, extend_finite_recursion hZF
      (natural_isOrdinal hZF hk) hf hy⟩

/-- A convenient stronger-premise version covering every actual history graph. -/
theorem exists_finite_recursion_of_total (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) {m : M}
    (hm : IsNatural E m)
    (hstep : ∀ i : M, E i m → ∀ g : M, IsFunctionOn E g i →
      ∃ y : M, Step E φ params i g y) :
    ∃ f : M, IsRecursion E φ params m f :=
  exists_finite_choice_recursion hZF φ params hm
    (fun i hi g hg => hstep i hi g hg.1)

/-- The returned whole graph obeys the rule at its actual restricted histories. -/
theorem exists_finite_history (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) {m : M}
    (hm : IsNatural E m)
    (hstep : ∀ i : M, E i m → ∀ g : M, IsRecursion E φ params i g →
      ∃ y : M, Step E φ params i g y) :
    ∃ f : M, IsFunctionOn E f m ∧ ∀ i y : M, E i m → Rel E f i y →
      Step E φ params i (restrict hZF f i) y := by
  obtain ⟨f, hf⟩ := exists_finite_choice_recursion hZF φ params hm hstep
  exact ⟨f, hf.1, (recurrence_iff_restrict hZF φ params m f).mp hf.2⟩

/-- In `[x,i,h,y,s,params]`, select `[x,y,params]`. -/
def selectionStepVars {n : ℕ} : Fin (n + 2) → Fin (n + 5) :=
  Fin.cases 0 (Fin.cases 3 (fun i => i.succ.succ.succ.succ.succ))

theorem selectionStep_valuation {n : ℕ} (x i h y s : M) (params : Fin n → M) :
    (fun j => extend x (extend i (extend h (extend y (extend s params))))
      (selectionStepVars j)) = extend x (extend y params) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) k <;> rfl

/-- Slots `[i,h,y,s,params]`; the history is deliberately unused. -/
def selectionStepFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 4) :=
  ((relAt 4 1 0).and (φ.rename selectionStepVars)).exists_

theorem realize_selectionStepFormula {n : ℕ} (φ : Formula (n + 2))
    (params : Fin n → M) (i h y s : M) :
    Realize E (selectionStepFormula φ)
      (extend i (extend h (extend y (extend s params)))) ↔
      ∃ x : M, Rel E s i x ∧ Realize E φ (extend x (extend y params)) := by
  simp only [selectionStepFormula, realize_exists, realize_and,
    realize_relAt, realize_rename, selectionStep_valuation]
  rfl

/-- Select an actual finite graph of witnesses along an actual input graph,
without an output bound or an internal Choice premise. -/
theorem exists_finite_selection (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) {m s : M}
    (hm : IsNatural E m) (hs : IsFunctionOn E s m)
    (htotal : ∀ i x : M, Rel E s i x →
      ∃ y : M, Realize E φ (extend x (extend y params))) :
    ∃ t : M, IsFunctionOn E t m ∧ ∀ i x y : M,
      Rel E s i x → Rel E t i y → Realize E φ (extend x (extend y params)) := by
  obtain ⟨t, ht⟩ := exists_finite_recursion_of_total hZF
    (selectionStepFormula φ) (extend s params) hm (by
      intro i hi g _
      obtain ⟨x, hix⟩ := hs.2.2 i hi
      obtain ⟨y, hy⟩ := htotal i x hix
      exact ⟨y, (realize_selectionStepFormula φ params i g y s).mpr ⟨x, hix, hy⟩⟩)
  refine ⟨t, ht.1, ?_⟩
  intro i x y hix hiy
  have hiy' := (recurrence_iff_restrict hZF (selectionStepFormula φ)
    (extend s params) m t).mp ht.2 i y (functionOn_typed hZF hs hix) hiy
  obtain ⟨x', hix', hφ⟩ := (realize_selectionStepFormula φ params i
    (restrict hZF t i) y s).mp hiy'
  exact hs.2.1 i x' x hix' hix ▸ hφ

/-- The chosen witnesses also have an actual range and therefore form a
member of a complete internal finite-sequence set. -/
theorem exists_finite_sequence_selection (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) {m s : M}
    (hm : IsNatural E m) (hs : IsFunctionOn E s m)
    (htotal : ∀ i x : M, Rel E s i x →
      ∃ y : M, Realize E φ (extend x (extend y params))) :
    ∃ t R : M, IsFunction E t m R ∧ IsFiniteSequence E t R ∧
      ∀ i x y : M, Rel E s i x → Rel E t i y →
        Realize E φ (extend x (extend y params)) := by
  obtain ⟨t, ht, hφ⟩ := exists_finite_selection hZF φ params hm hs htotal
  obtain ⟨R, hR⟩ := functionOn_bound hZF ht
  exact ⟨t, R, hR, ⟨m, hm, hR⟩, hφ⟩

end Boffa.InternalFiniteChoiceRecursion
