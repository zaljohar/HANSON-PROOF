import Boffa.CopySeed
import Boffa.HierarchyEvaluation
import Boffa.CopyEvaluation

/-!
# Concrete finite representations throughout the copied-graph hierarchy

The actual copied-graph seed representation is combined with the concrete
ordinal hierarchy. Every element of every external L(A) level now has a
finite instruction with old leaves from a fixed constructed old-data set,
row leaves indexed by V × K, and actual primitive/Def operations.

The resulting operation interpretation depends only on the graph parameter A.
Its transport invariance therefore follows from the already proved equality
of graph parameters and of protected row values. No abstract seed-generation
or evaluator-equivariance premise is added.

The final support comparison is still conditional on one condition locally
determining the pullback throughout the comparison families. Proving that
local assertion from forcing truth and preserved internally finite codes is
the remaining boundary; this file does not assume or assert that bridge.
-/

namespace Boffa.ConstructibleCopy

open ConcreteHierarchy HierarchyEvaluation FiniteEvaluation

universe u c i
variable {V K Xi : Type u} {κ : Cardinal.{u}}

abbrev Operation := HierarchyEvaluation.ExtendedOp.{u} CopySeed.Primitive

abbrev arity : Operation.{u} → ℕ := HierarchyEvaluation.extendedArity CopySeed.arity

/-- The concrete interpretation depends only on the copied graph code. -/
noncomputable def operations (A : ZFSet.{u}) :
    (op : Operation.{u}) → (Fin (arity op) → ZFSet.{u}) → ZFSet.{u} :=
  HierarchyEvaluation.extendedOperation (tc A) (CopySeed.operation A)

/-- The old-data carrier depends on fixed index/color codes, not on G. -/
abbrev Term (K : Type u) (indexCode : Xi → ZFSet.{u})
    (colorLabel : V → ZFSet.{u}) :=
  Instruction (CopySeed.oldData indexCode colorLabel).toSet (V × K) Operation.{u} arity

noncomputable def value (indexCode : Xi → ZFSet.{u}) (colorLabel : V → ZFSet.{u})
    (adj : V → V → Prop) (G : Set (SmallBits κ ((V × K) × Xi)))
    (t : Term K indexCode colorLabel) : ZFSet.{u} :=
  CopyEvaluation.value indexCode colorLabel adj Subtype.val operations G t

/-- Every member of every actual level has a concrete finite instruction.
All initial-seed generation is discharged by the copying construction. -/
theorem exists_instruction_of_mem_LLevel [Nonempty K]
    (indexCode : Xi → ZFSet.{u}) (hcode : Function.Injective indexCode)
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (hmeets : GenericCopy.MeetsRowSeparation G)
    (colorLabel : V → ZFSet.{u}) (adj : V → V → Prop)
    (a : Ordinal.{u}) (z : ZFSet.{u})
    (hz : z ∈ LLevel (CopyNames.graphValue indexCode G colorLabel adj) a) :
    ∃ t : Term K indexCode colorLabel, value indexCode colorLabel adj G t = z := by
  exact HierarchyEvaluation.exists_instruction_of_seed_representable
    (tc (CopyNames.graphValue indexCode G colorLabel adj)) Subtype.val
    (CopyNames.rowValue indexCode G)
    (CopySeed.operation (CopyNames.graphValue indexCode G colorLabel adj))
    (fun x hx => CopySeed.tc_exists_instruction indexCode hcode G hG hmeets colorLabel adj hx)
    a z hz

theorem exists_instruction_of_inL [Nonempty K]
    (indexCode : Xi → ZFSet.{u}) (hcode : Function.Injective indexCode)
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (hmeets : GenericCopy.MeetsRowSeparation G)
    (colorLabel : V → ZFSet.{u}) (adj : V → V → Prop)
    (z : ZFSet.{u}) (hz : InL (CopyNames.graphValue indexCode G colorLabel adj) z) :
    ∃ t : Term K indexCode colorLabel, value indexCode colorLabel adj G t = z := by
  obtain ⟨a, ha⟩ := hz
  exact exists_instruction_of_mem_LLevel indexCode hcode G hG hmeets colorLabel adj a z ha

/-- The constructed representation has an actual finite set of row leaves
on which its value depends, while the graph parameter and old data are fixed. -/
theorem exists_finite_parameter_dependence [Nonempty K]
    (indexCode : Xi → ZFSet.{u}) (hcode : Function.Injective indexCode)
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (hmeets : GenericCopy.MeetsRowSeparation G)
    (colorLabel : V → ZFSet.{u}) (adj : V → V → Prop)
    (z : ZFSet.{u}) (hz : InL (CopyNames.graphValue indexCode G colorLabel adj) z) :
    ∃ (t : Term K indexCode colorLabel) (B : Finset (V × K)),
      value indexCode colorLabel adj G t = z ∧
      ∀ rows : (V × K) → ZFSet.{u},
        (∀ b ∈ B, rows b = CopyNames.rowValue indexCode G b) →
        eval Subtype.val rows (operations (CopyNames.graphValue indexCode G colorLabel adj)) t = z := by
  classical
  obtain ⟨t, ht⟩ := exists_instruction_of_inL indexCode hcode G hG hmeets colorLabel adj z hz
  refine ⟨t, support t, ht, ?_⟩
  intro rows hagree
  exact (eval_eq_of_agree_on_support Subtype.val
    (operations (CopyNames.graphValue indexCode G colorLabel adj)) rows
    (CopyNames.rowValue indexCode G) t hagree).trans ht

/-- The concrete evaluator is unchanged by a transported family whenever
the row coordinates actually appearing in the instruction are protected. -/
theorem value_transport_of_fixed [DecidableEq (V × K)]
    (indexCode : Xi → ZFSet.{u}) (colorLabel : V → ZFSet.{u})
    (adj : V → V → Prop)
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (g : ColoredGraph.Automorphism colorLabel adj) (σ : V → Equiv.Perm K)
    (t : Term K indexCode colorLabel)
    (hfix : ∀ b : (V × K) × Xi, b.1 ∈ support t →
      FiberPermutations.bitPerm g.toEquiv σ b = b) :
    value indexCode colorLabel adj
        (GenericCopy.transport (FiberPermutations.bitPerm g.toEquiv σ) G) t =
      value indexCode colorLabel adj G t :=
  CopyEvaluation.value_transport_of_fixed indexCode colorLabel adj Subtype.val operations
    G hG g σ t hfix

/-- Concrete finite graph support from the local pullback determination
assertion. The operation interpretation, copied values, and their transport
properties are all supplied by actual constructions in this development. -/
theorem list_supported_of_local_determination
    {Color : Type c} {Index : Type i} [Countable Index] [DecidableEq (V × K)]
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hcarrier : κ ≤ Cardinal.mk K)
    (indexCode : Xi → ZFSet.{u}) (color : V → Color) (label : Color → ZFSet.{u})
    (adj : V → V → Prop)
    (p : SmallBits κ ((V × K) × Xi))
    (D : Index → SmallBits κ ((V × K) × Xi) → Prop)
    (hdense : ∀ j, SmallBits.Dense (D j))
    (t : Term K indexCode (fun x => label (color x))) (Y : Set (List V))
    (determines : ∀ G, CountableGeneric.IsFilterFamily G → SupportComparison.Meets D G →
      p ∈ G → ∀ xs, CopyNames.tupleValue indexCode G xs ∈
        value indexCode (fun x => label (color x)) adj G t ↔ xs ∈ Y) :
    TupleRecords.ListSupported color adj ((support t).toList.map Prod.fst) Y :=
  CopyEvaluation.list_supported_of_local_evaluation κ hκ hcarrier
    indexCode color label adj Subtype.val operations p D hdense t Y determines

end Boffa.ConstructibleCopy
