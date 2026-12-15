import Boffa.GroundNameMap
import Boffa.InternalIndexedDecisions

/-!
# Simultaneous forcing decisions on an internally small ground domain

The deciding predicate is explicitly compiled from the atomic forcing
representation and the first-order graph of a name assignment. Its ground
index is the original domain D; no size estimate for an external family of
names is used. A supplied internal injection D → I, with I a member of κ,
allows the constructed internal decision sequence to meet every instance.

Individual density and persistence follow from the proved forcing laws.
Thus simultaneous-decision density is a conclusion, under the displayed
internal cardinal witnesses. The full set-name hierarchy, its atomic
representation, and the manuscript's particular name assignment remain
separate inputs.
-/

namespace Boffa.InternalForcingDecisions

open MembershipLanguage ForcingSemantics ForcingTranslation GroundNameMap
  InternalSets InternalFunctionFormulas InternalFunctions InternalOrdinals
  InternalChoice InternalIndexedDecisions

universe u v
variable {M : Type u} {Name : Type v} {E : M → M → Prop}

/-- Free slots are `[nameCode,condition,forcingParams,nameEnvironment]`. -/
def nameDecisionFormula {k n : ℕ} (L : Language k) (a : Formula (n + 1)) :
    Formula (k + n + 2) :=
  (L.decision a).rename bodyVars

variable {S : GroundPoset.Poset E} {k : ℕ} {L : Language k} {params : Fin k → M}
variable {F : AtomicForcing (GroundPoset.Condition S) Name} {nval : Name → M}

theorem realize_nameDecisionFormula
    (R : Representation L E params F Subtype.val nval)
    (p : GroundPoset.Condition S) {n : ℕ} (a : Formula (n + 1))
    (env : Fin n → Name) (x : Name) :
    Realize E (nameDecisionFormula L a)
      (extend (nval x) (valuation params p.val (fun i => nval (env i)))) ↔
      Decision F a (extend x env) p := by
  simp only [nameDecisionFormula, realize_rename, valuation_bodyVars]
  simpa only [map_extend] using realize_decision R p a (extend x env)

/-- In `[nameCode,input,condition,assignmentParams,otherParams]`, select
`[input,nameCode,assignmentParams]`. -/
def assignmentVariables {t m : ℕ} : Fin (t + 2) → Fin (t + m + 3) :=
  Fin.cases 1 (Fin.cases 0 (fun j => (Fin.castAdd m j).succ.succ.succ))

theorem assignment_valuation {t m : ℕ} (y x p : M)
    (graphParams : Fin t → M) (otherParams : Fin m → M) :
    (fun j => extend y (extend x (extend p (Fin.addCases graphParams otherParams)))
      (assignmentVariables j)) = extend x (extend y graphParams) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp [assignmentVariables, extend]

/-- In the same context, select `[nameCode,condition,otherParams]`. -/
def assignedDecisionVariables {t m : ℕ} : Fin (m + 2) → Fin (t + m + 3) :=
  Fin.cases 0 (Fin.cases 2 (fun j => (Fin.natAdd t j).succ.succ.succ))

theorem assigned_decision_valuation {t m : ℕ} (y x p : M)
    (graphParams : Fin t → M) (otherParams : Fin m → M) :
    (fun j => extend y (extend x (extend p (Fin.addCases graphParams otherParams)))
      (assignedDecisionVariables j)) = extend y (extend p otherParams) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp [assignedDecisionVariables, extend]

/-- An actual formula with free slots `[input,condition,parameters]`.
The fixed parameters contain the assignment parameters, the forcing
parameters, and the codes of the remaining name environment. -/
def assignedDecisionFormula {t k n : ℕ} (L : Language k)
    (a : Formula (n + 1)) (graph : Formula (t + 2)) :
    Formula (t + (k + n) + 2) :=
  ((graph.rename assignmentVariables).and
    ((nameDecisionFormula L a).rename assignedDecisionVariables)).exists_

/-- The decision formula has exactly the intended meaning on the ground
domain. The assignment graph supplies the represented name code; no
injectivity of name codes is required. -/
theorem realize_assignedDecisionFormula
    (R : Representation L E params F Subtype.val nval)
    {D : M} {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    (p : GroundPoset.Condition S) {n : ℕ} (a : Formula (n + 1))
    (env : Fin n → Name) (x : Domain E D) :
    Realize E (assignedDecisionFormula L a dτ.graph)
      (extend x.val (extend p.val
        (Fin.addCases dτ.params (Fin.addCases params (fun i => nval (env i)))))) ↔
      Decision F a (extend (τ x) env) p := by
  simp only [assignedDecisionFormula, realize_exists, realize_and, realize_rename,
    assignment_valuation, assigned_decision_valuation]
  constructor
  · rintro ⟨y, hgraph, hdecision⟩
    have hy : y = nval (τ x) := (dτ.graph_iff x y).mp hgraph
    subst y
    exact (realize_nameDecisionFormula R p a env (τ x)).mp hdecision
  · intro hdecision
    exact ⟨nval (τ x), (dτ.graph_iff x _).mpr rfl,
      (realize_nameDecisionFormula R p a env (τ x)).mpr hdecision⟩

/-- On the actual internal partial-function poset, every condition has
an extension deciding all instances indexed by D. Both the uniform family
of requirements and its deciding sequence are constructed internally. -/
theorem exists_indexed_deciding_extension
    (hZF : ZFModel E) (hAC : Choice E)
    {A B κ I μ s D e : M} (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ f : M, IsInjection E f β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (he : IsInjection E e D I)
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (InternalForcing.Condition hZF A B κ) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name)
    (p0 : InternalForcing.Condition hZF A B κ) :
    ∃ q : InternalForcing.Condition hZF A B κ, q ≤ p0 ∧
      ∀ x : Domain E D, Decision F a (extend (τ x) env) q := by
  let η : Fin (dτ.arity + (k + n)) → M :=
    Fin.addCases dτ.params (Fin.addCases params (fun i => nval (env i)))
  have hdense : ∀ x : M, E x D → ∀ p : M,
      E p (InternalForcing.conditions hZF A B κ) →
        ∃ q : M, E q (InternalForcing.conditions hZF A B κ) ∧ Subset E p q ∧
          Realize E (assignedDecisionFormula L a dτ.graph) (extend x (extend q η)) := by
    intro x hx p hp
    obtain ⟨q, hqp, hdec⟩ := decision_dense F a (extend (τ ⟨x, hx⟩) env) ⟨p, hp⟩
    exact ⟨q.val, q.property, hqp,
      (realize_assignedDecisionFormula R dτ q a env ⟨x, hx⟩).mpr hdec⟩
  have hmono : ∀ x : M, E x D → ∀ p q : M,
      E p (InternalForcing.conditions hZF A B κ) →
      E q (InternalForcing.conditions hZF A B κ) → Subset E p q →
      Realize E (assignedDecisionFormula L a dτ.graph) (extend x (extend p η)) →
        Realize E (assignedDecisionFormula L a dτ.graph) (extend x (extend q η)) := by
    intro x hx p q hp hq hpq hφ
    apply (realize_assignedDecisionFormula R dτ ⟨q, hq⟩ a env ⟨x, hx⟩).mpr
    exact decision_mono F a (extend (τ ⟨x, hx⟩) env) hpq
      ((realize_assignedDecisionFormula R dτ ⟨p, hp⟩ a env ⟨x, hx⟩).mp hφ)
  obtain ⟨q, hqp, hall⟩ := exists_simultaneous_indexed_extension hZF hAC
    hκ hI hμ hcommon hsquare he p0 (assignedDecisionFormula L a dτ.graph) η hdense hmono
  exact ⟨q, hqp, fun x =>
    (realize_assignedDecisionFormula R dτ q a env x).mp (hall x.val x.property)⟩

/-- Simultaneous decision density is derived, rather than assumed.
The index bound is an actual injection of the original ground domain. -/
theorem indexed_decisions_dense
    (hZF : ZFModel E) (hAC : Choice E)
    {A B κ I μ s D e : M} (hκ : IsOrdinal E κ) (hI : E I κ) (hμ : E μ κ)
    (hcommon : ∀ β : M, E β κ → ∃ f : M, IsInjection E f β μ)
    (hsquare : IsInjection E s (product hZF μ μ) μ)
    (he : IsInjection E e D I)
    {k : ℕ} {L : Language k} {params : Fin k → M}
    {F : AtomicForcing (InternalForcing.Condition hZF A B κ) Name} {nval : Name → M}
    (R : Representation L E params F Subtype.val nval)
    {τ : Domain E D → Name} (dτ : DefinableNames nval τ)
    {n : ℕ} (a : Formula (n + 1)) (env : Fin n → Name) :
    ForcingSemantics.Dense (fun p : InternalForcing.Condition hZF A B κ =>
      ∀ x : Domain E D, Decision F a (extend (τ x) env) p) := by
  intro p
  exact exists_indexed_deciding_extension hZF hAC hκ hI hμ hcommon hsquare he R dτ a env p

end Boffa.InternalForcingDecisions
