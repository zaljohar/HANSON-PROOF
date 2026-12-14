import Boffa.InternalChoice
import Boffa.InternalRelationOperations

/-!
# Actual internal selection for a bounded definable relation

Ordinary internal Choice yields a selecting function on the set of all
nonempty internal subsets of a fixed bound. Separation constructs each
definable fiber and the graph that applies this selecting function to it.
The resulting function is an actual ground object, not an externally
chosen family of witnesses. The full graph construction uses only one
fixed standard formula with arbitrary ground parameters.

The relational form of Choice is derived from the ordinary set-family
form, and the converse is proved. Neither principle is identified with
Lean's external Classical.choice.
-/

namespace Boffa.InternalChoiceSelection

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop}

def swapArguments {n : ℕ} : Fin (n + 2) → Fin (n + 2) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

theorem swap_valuation {n : ℕ} (x y : M) (params : Fin n → M) :
    (fun i => extend y (extend x params) (swapArguments i)) =
      extend x (extend y params) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- The exact internal subset of B described by φ at input x. -/
def IsFiber {n : ℕ} (E : M → M → Prop) (φ : Formula (n + 2))
    (params : Fin n → M) (s x B : M) : Prop :=
  ∀ y : M, E y s ↔ E y B ∧ Realize E φ (extend x (extend y params))

theorem exists_fiber (hZF : ZFModel E) {n : ℕ} (φ : Formula (n + 2))
    (params : Fin n → M) (x B : M) : ∃ s : M, IsFiber E φ params s x B := by
  obtain ⟨s, hs⟩ := hZF.separation (n + 1) (φ.rename swapArguments) (extend x params) B
  refine ⟨s, ?_⟩
  intro y
  simpa only [realize_rename, swap_valuation] using hs y

theorem fiber_unique (hZF : ZFModel E) {n : ℕ} {φ : Formula (n + 2)}
    {params : Fin n → M} {s t x B : M}
    (hs : IsFiber E φ params s x B) (ht : IsFiber E φ params t x B) : s = t := by
  apply hZF.extensionality
  intro y
  exact (hs y).trans (ht y).symm

def fiberVariables {n : ℕ} : Fin (n + 2) → Fin (n + 4) :=
  Fin.cases 2 (Fin.cases 0 (fun i => i.succ.succ.succ.succ))

theorem fiber_valuation {n : ℕ} (y s x B : M) (params : Fin n → M) :
    (fun i => extend y (extend s (extend x (extend B params))) (fiberVariables i)) =
      extend x (extend y params) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- Slots `[s,x,B,params]`: s is the entire bounded φ-fiber at x. -/
def fiberFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 3) :=
  .all ((Formula.member 0 1).iff
    ((Formula.member 0 3).and (φ.rename fiberVariables)))

theorem realize_fiberFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (s x B : M) :
    Realize E (fiberFormula φ) (extend s (extend x (extend B params))) ↔
      IsFiber E φ params s x B := by
  simp only [fiberFormula, Realize, realize_iff, realize_and, realize_rename,
    fiber_valuation, IsFiber]
  rfl

def selectionFiberVariables {n : ℕ} : Fin (n + 3) → Fin (n + 5) :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 3 (fun i => i.succ.succ.succ.succ.succ)))

theorem selection_fiber_valuation {n : ℕ} (s x y B c : M) (params : Fin n → M) :
    (fun i => extend s (extend x (extend y (extend B (extend c params))))
      (selectionFiberVariables i)) = extend s (extend x (extend B params)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- Slots `[x,y,B,c,params]`: c selects y from the entire φ-fiber at x. -/
def selectionFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 4) :=
  (((fiberFormula φ).rename selectionFiberVariables).and (relAt 4 0 2)).exists_

theorem realize_selectionFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (x y B c : M) :
    Realize E (selectionFormula φ) (extend x (extend y (extend B (extend c params)))) ↔
      ∃ s : M, IsFiber E φ params s x B ∧ Rel E c s y := by
  simp only [selectionFormula, realize_exists, realize_and, realize_rename,
    selection_fiber_valuation, realize_fiberFormula, realize_relAt]
  rfl

/-- Construct a ground function selecting a witness for each input of a
bounded definable relation. Both the fibers and the selecting graph are
actual Separation constructions inside the supplied model. -/
theorem bounded_selection (hZF : ZFModel E) (hAC : Choice E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (A B : M)
    (htotal : ∀ x : M, E x A → ∃ y : M,
      E y B ∧ Realize E φ (extend x (extend y params))) :
    ∃ f : M, IsFunction E f A B ∧
      ∀ x y : M, Rel E f x y → Realize E φ (extend x (extend y params)) := by
  obtain ⟨C, c, hC, hc, hpicks⟩ := exists_choice_on_subsets hZF hAC B
  obtain ⟨f, hrelation, hgraph⟩ := exists_graph hZF (selectionFormula φ)
    (extend B (extend c params)) A B
  have hrel : ∀ x y : M, Rel E f x y ↔ E x A ∧ E y B ∧
      ∃ s : M, IsFiber E φ params s x B ∧ Rel E c s y := by
    intro x y
    rw [hgraph x y, realize_selectionFormula]
  refine ⟨f, ⟨⟨hrelation, ?_⟩, ?_⟩, ?_⟩
  · intro x y z hxy hxz
    obtain ⟨_, _, s, hs, hsy⟩ := (hrel x y).mp hxy
    obtain ⟨_, _, t, ht, htz⟩ := (hrel x z).mp hxz
    have hst := fiber_unique hZF hs ht
    subst t
    exact hc.1.2 s y z hsy htz
  · intro x hx
    obtain ⟨s, hs⟩ := exists_fiber hZF φ params x B
    have hsC : E s C := by
      apply (hC s).mpr
      refine ⟨fun y hy => ((hs y).mp hy).1, ?_⟩
      obtain ⟨y, hy, hφ⟩ := htotal x hx
      exact ⟨y, (hs y).mpr ⟨hy, hφ⟩⟩
    obtain ⟨y, hsy⟩ := hc.2 s hsC
    exact ⟨y, (hrel x y).mpr
      ⟨hx, (rel_typed hZF hc.1.1 hsy).2, s, hs, hsy⟩⟩
  · intro x y hxy
    obtain ⟨_, _, s, hs, hsy⟩ := (hrel x y).mp hxy
    exact ((hs y).mp (hpicks s y hsy)).2

/-- The ordinary relational formulation of internal Choice. -/
def RelationalChoice (E : M → M → Prop) : Prop :=
  ∀ r A B : M, IsRelation E r A B →
    (∀ x : M, E x A → ∃ y : M, Rel E r x y) →
      ∃ f : M, IsFunction E f A B ∧ Subset E f r

def relationPredicate : Formula 3 := relFormula.rename (ternaryVars 2 0 1)

theorem realize_relationPredicate (E : M → M → Prop) (x y r : M) :
    Realize E relationPredicate (extend x (extend y (extend r Fin.elim0))) ↔
      Rel E r x y := by
  simp only [relationPredicate, realize_rename, realize_relFormula]
  rfl

theorem relationalChoice_of_choice (hZF : ZFModel E) (hAC : Choice E) :
    RelationalChoice E := by
  intro r A B hr htotal
  have htotal' : ∀ x : M, E x A → ∃ y : M,
      E y B ∧ Realize E relationPredicate (extend x (extend y (extend r Fin.elim0))) := by
    intro x hx
    obtain ⟨y, hxy⟩ := htotal x hx
    exact ⟨y, (rel_typed hZF hr hxy).2, (realize_relationPredicate E x y r).mpr hxy⟩
  obtain ⟨f, hf, hspec⟩ := bounded_selection hZF hAC relationPredicate
    (extend r Fin.elim0) A B htotal'
  refine ⟨f, hf, ?_⟩
  intro z hz
  obtain ⟨x, _, y, _, hpair⟩ := hf.1.1 z hz
  have hxy : Rel E f x y := ⟨z, hpair, hz⟩
  have hrxy := (realize_relationPredicate E x y r).mp (hspec x y hxy)
  have hzpair := (isOrderedPair_iff hZF z x y).mp hpair
  exact hzpair.symm ▸ (rel_iff_mem_orderedPair hZF r x y).mp hrxy

/-- Conversely the relational formulation supplies the usual choice
function by applying it to the actual bounded membership relation. -/
theorem choice_of_relationalChoice (hZF : ZFModel E) (hAC : RelationalChoice E) :
    Choice E := by
  intro C hC
  let φ : Formula 2 := Formula.member 1 0
  obtain ⟨r, hr, hrel⟩ := exists_graph hZF φ Fin.elim0 C (union hZF C)
  have htotal : ∀ s : M, E s C → ∃ x : M, Rel E r s x := by
    intro s hs
    obtain ⟨x, hx⟩ := hC s hs
    exact ⟨x, (hrel s x).mpr ⟨hs, (mem_union hZF x C).mpr ⟨s, hs, hx⟩, hx⟩⟩
  obtain ⟨f, hf, hsub⟩ := hAC r C (union hZF C) hr htotal
  refine ⟨f, hf.1.2, ?_, hf.2⟩
  intro z hz
  obtain ⟨s, hs, x, _, hpair⟩ := hf.1.1 z hz
  have hrxy : Rel E r s x := ⟨z, hpair, hsub z hz⟩
  have hx : E x s := ((hrel s x).mp hrxy).2.2
  exact ⟨s, hs, x, hx, hpair⟩

theorem choice_iff_relationalChoice (hZF : ZFModel E) :
    Choice E ↔ RelationalChoice E :=
  ⟨relationalChoice_of_choice hZF, choice_of_relationalChoice hZF⟩

end Boffa.InternalChoiceSelection
