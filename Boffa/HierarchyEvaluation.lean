import Boffa.ConcreteHierarchy
import Boffa.FiniteEvaluation

/-!
# Finite expressions for the actual definability hierarchy

Every element of every concrete level has a finite expression built from
seed elements and the actual ordinal/formula-labelled definable-subset
operations. This is proved by ordinal recursion through the constructed
hierarchy, not assumed as an abstract generated-closure premise.

A second theorem lifts any proved finite-expression representation of the
seed through all levels, retaining its old leaves and parameter leaves and
adding the concrete definability operations. This is the connection needed
after the initial copied-graph transitive closure has been analyzed.

These expressions, their finiteness, and their ordinal labels remain external.
No preservation of their codes in a nonstandard ground model is asserted.
-/

namespace Boffa.HierarchyEvaluation

open MembershipLanguage SetDefinability ConcreteHierarchy FiniteEvaluation
open Ordinal Order

universe u v w z

/-- The actual data labelling one definability operation. -/
structure Definition where
  stage : Ordinal.{u}
  arity : ℕ
  formula : Formula (arity + 1)

/-- Each label acts by the concrete definable-subset operation at its level. -/
noncomputable def operation (seed : ZFSet.{u}) (op : Definition.{u})
    (params : Fin op.arity → ZFSet.{u}) : ZFSet.{u} :=
  definableSubset (level seed op.stage) op.formula params

abbrev Term (seed : ZFSet.{u}) :=
  Instruction seed.toSet Empty Definition.{u} Definition.arity

noncomputable def termValue (seed : ZFSet.{u}) : Term seed → ZFSet.{u} :=
  eval Subtype.val Empty.elim (operation seed)

/-- Every element of every actual level has a finite expression. -/
theorem exists_term_of_mem_level (seed : ZFSet.{u}) (a : Ordinal.{u})
    (x : ZFSet.{u}) (hx : x ∈ level seed a) :
    ∃ t : Term seed, termValue seed t = x := by
  classical
  rcases (mem_level seed a x).mp hx with hs | ⟨b, hb, hxb⟩
  · exact ⟨.old ⟨x, hs⟩, rfl⟩
  · obtain ⟨n, p, params, hparams, hvalue⟩ := (mem_Def (level seed b) x).mp hxb
    have hrep : ∀ i : Fin n, ∃ t : Term seed, termValue seed t = params i :=
      fun i => exists_term_of_mem_level seed b (params i) (hparams i)
    let args : Fin n → Term seed := fun i => Classical.choose (hrep i)
    refine ⟨.app ⟨b, n, p⟩ args, ?_⟩
    change definableSubset (level seed b) p (fun i => termValue seed (args i)) = x
    have hargs : (fun i => termValue seed (args i)) = params := by
      funext i
      exact Classical.choose_spec (hrep i)
    rw [hargs]
    exact hvalue
termination_by a
decreasing_by exact hb

/-- Every such expression has its value in some concrete level. The total
default for an invalid parameter tuple is itself a definable subset. -/
theorem termValue_mem_some_level (seed : ZFSet.{u}) (t : Term seed) :
    ∃ a : Ordinal.{u}, termValue seed t ∈ level seed a := by
  cases t with
  | old x => exact ⟨0, seed_subset_level seed 0 x.property⟩
  | param e => exact Empty.elim e
  | app op args =>
      refine ⟨succ op.stage, Def_subset_level seed (lt_succ op.stage) ?_⟩
      exact definableSubset_mem_Def (level seed op.stage) op.formula
        (fun i => termValue seed (args i))

theorem mem_some_level_iff_term (seed x : ZFSet.{u}) :
    (∃ a : Ordinal.{u}, x ∈ level seed a) ↔
      ∃ t : Term seed, termValue seed t = x := by
  constructor
  · rintro ⟨a, ha⟩
    exact exists_term_of_mem_level seed a x ha
  · rintro ⟨t, rfl⟩
    exact termValue_mem_some_level seed t

theorem inL_iff_term (A x : ZFSet.{u}) :
    InL A x ↔ ∃ t : Term (tc A), termValue (tc A) t = x :=
  mem_some_level_iff_term (tc A) x

section LiftSeedRepresentation

variable {Old : Type v} {Param : Type w} {BaseOp : Type z}
variable {baseArity : BaseOp → ℕ}

/-- Retain all seed operations and add actual definability operations. -/
abbrev ExtendedOp (BaseOp : Type z) := Sum BaseOp Definition.{u}

def extendedArity (baseArity : BaseOp → ℕ) : ExtendedOp.{u} BaseOp → ℕ
  | .inl op => baseArity op
  | .inr op => op.arity

noncomputable def extendedOperation (seed : ZFSet.{u})
    (baseOperation : (op : BaseOp) → (Fin (baseArity op) → ZFSet.{u}) → ZFSet.{u}) :
    (op : ExtendedOp.{u} BaseOp) → (Fin (extendedArity baseArity op) → ZFSet.{u}) → ZFSet.{u}
  | .inl op => baseOperation op
  | .inr op => operation seed op

/-- A base-generated value is still generated after adding Def operations. -/
theorem generated_base_lift (seed : ZFSet.{u})
    (oldValue : Old → ZFSet.{u}) (paramValue : Param → ZFSet.{u})
    (baseOperation : (op : BaseOp) → (Fin (baseArity op) → ZFSet.{u}) → ZFSet.{u})
    {x : ZFSet.{u}} (hx : Generated oldValue paramValue baseOperation x) :
    Generated oldValue paramValue (extendedOperation seed baseOperation) x := by
  induction hx with
  | old a => exact Generated.old a
  | param p => exact Generated.param p
  | app op values children ih =>
      exact Generated.app (oldValue := oldValue) (paramValue := paramValue)
        (operation := extendedOperation seed baseOperation) (Sum.inl op) values ih

/-- A proved representation of the seed lifts through all actual levels.
The successor operation and hierarchy are concrete; only the initial seed
representation remains a hypothesis in this general lifting statement. -/
theorem generated_of_mem_level (seed : ZFSet.{u})
    (oldValue : Old → ZFSet.{u}) (paramValue : Param → ZFSet.{u})
    (baseOperation : (op : BaseOp) → (Fin (baseArity op) → ZFSet.{u}) → ZFSet.{u})
    (hseed : ∀ x ∈ seed, Generated oldValue paramValue baseOperation x)
    (a : Ordinal.{u}) (x : ZFSet.{u}) (hx : x ∈ level seed a) :
    Generated oldValue paramValue (extendedOperation seed baseOperation) x := by
  rcases (mem_level seed a x).mp hx with hs | ⟨b, hb, hxb⟩
  · exact generated_base_lift seed oldValue paramValue baseOperation (hseed x hs)
  · obtain ⟨n, p, params, hparams, hvalue⟩ := (mem_Def (level seed b) x).mp hxb
    rw [← hvalue]
    exact Generated.app (oldValue := oldValue) (paramValue := paramValue)
      (operation := extendedOperation seed baseOperation) (Sum.inr ⟨b, n, p⟩) params
      (fun i => generated_of_mem_level seed oldValue paramValue baseOperation hseed
        b (params i) (hparams i))
termination_by a
decreasing_by exact hb

theorem exists_instruction_of_seed_generated (seed : ZFSet.{u})
    (oldValue : Old → ZFSet.{u}) (paramValue : Param → ZFSet.{u})
    (baseOperation : (op : BaseOp) → (Fin (baseArity op) → ZFSet.{u}) → ZFSet.{u})
    (hseed : ∀ x ∈ seed, Generated oldValue paramValue baseOperation x)
    (a : Ordinal.{u}) (x : ZFSet.{u}) (hx : x ∈ level seed a) :
    ∃ t : Instruction Old Param (ExtendedOp.{u} BaseOp) (extendedArity baseArity),
      eval oldValue paramValue (extendedOperation seed baseOperation) t = x :=
  (generated_of_mem_level seed oldValue paramValue baseOperation hseed a x hx).exists_instruction

theorem exists_instruction_of_seed_representable (seed : ZFSet.{u})
    (oldValue : Old → ZFSet.{u}) (paramValue : Param → ZFSet.{u})
    (baseOperation : (op : BaseOp) → (Fin (baseArity op) → ZFSet.{u}) → ZFSet.{u})
    (hseed : ∀ x ∈ seed, ∃ t : Instruction Old Param BaseOp baseArity,
      eval oldValue paramValue baseOperation t = x)
    (a : Ordinal.{u}) (x : ZFSet.{u}) (hx : x ∈ level seed a) :
    ∃ t : Instruction Old Param (ExtendedOp.{u} BaseOp) (extendedArity baseArity),
      eval oldValue paramValue (extendedOperation seed baseOperation) t = x := by
  apply exists_instruction_of_seed_generated seed oldValue paramValue baseOperation ?_ a x hx
  intro y hy
  obtain ⟨t, rfl⟩ := hseed y hy
  exact generated_eval oldValue paramValue baseOperation t

end LiftSeedRepresentation

end Boffa.HierarchyEvaluation
