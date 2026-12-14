import Boffa.CopyNames
import Boffa.ConcreteHierarchy
import Boffa.FiniteEvaluation

/-!
# Concrete finite representations of the copied graph's transitive closure

The primitive operations depend only on the actual graph code A. Pair
projections and recovery of a copied vertex from a row are total operations
with empty defaults. A membership-closed cover exhausts TC({A}); every member
of the cover has an actual finite instruction using old-set leaves and rows.
The final old-data set is constructed from the fixed index/color codes.

All finiteness and set membership remain ambient Lean/ZFSet notions. No
internally nonstandard syntax or arbitrary-ground-model interpretation is
asserted by this external seed representation.
-/

namespace Boffa.CopySeed

open CopyNames

universe u
variable {V K Xi : Type u} {κ : Cardinal.{u}}

/-- Total decoding of an actual ordered pair. -/
noncomputable def unpair (z : ZFSet.{u}) : ZFSet.{u} × ZFSet.{u} := by
  classical
  exact if h : ∃ p : ZFSet.{u} × ZFSet.{u}, ZFSet.pair p.1 p.2 = z
    then Classical.choose h else (∅, ∅)

theorem unpair_pair (x y : ZFSet.{u}) : unpair (ZFSet.pair x y) = (x, y) := by
  classical
  have h : ∃ p : ZFSet.{u} × ZFSet.{u}, ZFSet.pair p.1 p.2 = ZFSet.pair x y :=
    ⟨(x, y), rfl⟩
  unfold unpair
  rw [dif_pos h]
  have hp := ZFSet.pair_inj.mp (Classical.choose_spec h)
  exact Prod.ext hp.1 hp.2

noncomputable def first (z : ZFSet.{u}) : ZFSet.{u} := (unpair z).1
noncomputable def second (z : ZFSet.{u}) : ZFSet.{u} := (unpair z).2

@[simp] theorem first_pair (x y : ZFSet.{u}) : first (ZFSet.pair x y) = x := by
  simp [first, unpair_pair]

@[simp] theorem second_pair (x y : ZFSet.{u}) : second (ZFSet.pair x y) = y := by
  simp [second, unpair_pair]

/-- The unique copied vertex containing a row, if there is exactly one. -/
noncomputable def recoverVertex (A r : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃! v : ZFSet.{u}, v ∈ first A ∧ r ∈ v
    then Classical.choose h else ∅

theorem recoverVertex_eq (A r v : ZFSet.{u})
    (hv : v ∈ first A ∧ r ∈ v)
    (hunique : ∀ w : ZFSet.{u}, w ∈ first A ∧ r ∈ w → w = v) :
    recoverVertex A r = v := by
  classical
  have h : ∃! w : ZFSet.{u}, w ∈ first A ∧ r ∈ w := ⟨v, hv, hunique⟩
  unfold recoverVertex
  rw [dif_pos h]
  exact hunique _ (Classical.choose_spec h).1

theorem recoverVertex_graph_row (indexCode : Xi → ZFSet.{u})
    (hcode : Function.Injective indexCode)
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (hmeets : GenericCopy.MeetsRowSeparation G)
    (colorLabel : V → ZFSet.{u}) (adj : V → V → Prop) (x : V) (i : K) :
    recoverVertex (graphValue indexCode G colorLabel adj) (rowValue indexCode G (x, i)) =
      vertexValue indexCode G x := by
  apply recoverVertex_eq
  · constructor
    · simp only [graphValue, first_pair, vertexCollection]
      exact ZFSet.mem_range.mpr ⟨x, rfl⟩
    · exact (mem_vertexValue indexCode G x _).mpr ⟨i, rfl⟩
  · intro w hw
    have hmem : w ∈ vertexCollection indexCode G := by
      simpa only [graphValue, first_pair] using hw.1
    obtain ⟨y, rfl⟩ := ZFSet.mem_range.mp hmem
    obtain ⟨j, hj⟩ := (mem_vertexValue indexCode G y _).mp hw.2
    exact congrArg (vertexValue indexCode G)
      (congrArg Prod.fst (rowValue_injective indexCode hcode G hG hmeets hj))

inductive Primitive where
  | graph | empty | singleton | unorderedPair | orderedPair | first | second | recover

abbrev arity : Primitive → ℕ
  | .graph | .empty => 0
  | .singleton | .first | .second | .recover => 1
  | .unorderedPair | .orderedPair => 2

/-- Every primitive is an actual function of A and its finite arguments. -/
noncomputable def operation (A : ZFSet.{u}) :
    (op : Primitive) → (Fin (arity op) → ZFSet.{u}) → ZFSet.{u}
  | .graph, _ => A
  | .empty, _ => ∅
  | .singleton, args => {args 0}
  | .unorderedPair, args => {args 0, args 1}
  | .orderedPair, args => ZFSet.pair (args 0) (args 1)
  | .first, args => first (args 0)
  | .second, args => second (args 0)
  | .recover, args => recoverVertex A (args 0)

/-- Finite generation by these concrete primitives and displayed leaves. -/
abbrev Generated (A C : ZFSet.{u}) (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (z : ZFSet.{u}) : Prop :=
  FiniteEvaluation.Generated (fun c : C.toSet => c.val)
    (rowValue indexCode G) (operation A) z

section GeneratedRules

variable {A C : ZFSet.{u}} {indexCode : Xi → ZFSet.{u}}
variable {G : Set (SmallBits κ ((V × K) × Xi))}

theorem generated_graph : Generated A C indexCode G A :=
  FiniteEvaluation.Generated.app Primitive.graph Fin.elim0 (fun i => Fin.elim0 i)

theorem generated_empty : Generated A C indexCode G ∅ :=
  FiniteEvaluation.Generated.app Primitive.empty Fin.elim0 (fun i => Fin.elim0 i)

theorem generated_singleton {x : ZFSet.{u}} (hx : Generated A C indexCode G x) :
    Generated A C indexCode G {x} :=
  FiniteEvaluation.Generated.app Primitive.singleton (fun _ => x) (fun _ => hx)

theorem generated_unorderedPair {x y : ZFSet.{u}}
    (hx : Generated A C indexCode G x) (hy : Generated A C indexCode G y) :
    Generated A C indexCode G {x, y} := by
  apply FiniteEvaluation.Generated.app
    (oldValue := fun c : C.toSet => c.val) (paramValue := rowValue indexCode G)
    (operation := operation A) Primitive.unorderedPair (Fin.cases x (fun _ => y))
  intro i
  refine Fin.cases hx ?_ i
  intro j
  exact hy

theorem generated_orderedPair {x y : ZFSet.{u}}
    (hx : Generated A C indexCode G x) (hy : Generated A C indexCode G y) :
    Generated A C indexCode G (ZFSet.pair x y) := by
  apply FiniteEvaluation.Generated.app
    (oldValue := fun c : C.toSet => c.val) (paramValue := rowValue indexCode G)
    (operation := operation A) Primitive.orderedPair (Fin.cases x (fun _ => y))
  intro i
  refine Fin.cases hx ?_ i
  intro j
  exact hy

theorem generated_first {x : ZFSet.{u}} (hx : Generated A C indexCode G x) :
    Generated A C indexCode G (first x) :=
  FiniteEvaluation.Generated.app Primitive.first (fun _ => x) (fun _ => hx)

theorem generated_second {x : ZFSet.{u}} (hx : Generated A C indexCode G x) :
    Generated A C indexCode G (second x) :=
  FiniteEvaluation.Generated.app Primitive.second (fun _ => x) (fun _ => hx)

theorem generated_recover {r : ZFSet.{u}} (hr : Generated A C indexCode G r) :
    Generated A C indexCode G (recoverVertex A r) :=
  FiniteEvaluation.Generated.app Primitive.recover (fun _ => r) (fun _ => hr)

end GeneratedRules

/-- A concrete cover sufficient for all descendants of the graph tuple. -/
inductive Cover (C : ZFSet.{u}) (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (colorLabel : V → ZFSet.{u})
    (adj : V → V → Prop) : ZFSet.{u} → Prop where
  | old (z : ZFSet.{u}) (hz : z ∈ C) : Cover C indexCode G colorLabel adj z
  | row (a : V × K) : Cover C indexCode G colorLabel adj (rowValue indexCode G a)
  | vertex (x : V) : Cover C indexCode G colorLabel adj (vertexValue indexCode G x)
  | vertices : Cover C indexCode G colorLabel adj (vertexCollection indexCode G)
  | edges : Cover C indexCode G colorLabel adj (edgeCollection indexCode G adj)
  | colors : Cover C indexCode G colorLabel adj (colorCollection indexCode G colorLabel)
  | empty : Cover C indexCode G colorLabel adj ∅
  | singleton {x : ZFSet.{u}} (hx : Cover C indexCode G colorLabel adj x) :
      Cover C indexCode G colorLabel adj {x}
  | unorderedPair {x y : ZFSet.{u}}
      (hx : Cover C indexCode G colorLabel adj x) (hy : Cover C indexCode G colorLabel adj y) :
      Cover C indexCode G colorLabel adj {x, y}
  | orderedPair {x y : ZFSet.{u}}
      (hx : Cover C indexCode G colorLabel adj x) (hy : Cover C indexCode G colorLabel adj y) :
      Cover C indexCode G colorLabel adj (ZFSet.pair x y)

theorem cover_graph (C : ZFSet.{u}) (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (colorLabel : V → ZFSet.{u})
    (adj : V → V → Prop) :
    Cover C indexCode G colorLabel adj (graphValue indexCode G colorLabel adj) :=
  .orderedPair .vertices (.orderedPair .edges .colors)

/-- Every membership descendant stays in the explicit cover. -/
theorem cover_mem (C : ZFSet.{u}) (hC : C.IsTransitive)
    (indexCode : Xi → ZFSet.{u}) (hindex : ∀ ξ, indexCode ξ ∈ C)
    (G : Set (SmallBits κ ((V × K) × Xi))) (colorLabel : V → ZFSet.{u})
    (hcolor : ∀ x, colorLabel x ∈ C) (adj : V → V → Prop)
    {x : ZFSet.{u}} (hx : Cover C indexCode G colorLabel adj x)
    {y : ZFSet.{u}} (hy : y ∈ x) : Cover C indexCode G colorLabel adj y := by
  cases hx with
  | old z hz => exact .old y (hC.mem_trans hy hz)
  | row a =>
      obtain ⟨ξ, _, rfl⟩ := (mem_setValue indexCode (GenericCopy.rowSet G a) y).mp hy
      exact .old _ (hindex ξ)
  | vertex x =>
      obtain ⟨i, rfl⟩ := (mem_vertexValue indexCode G x y).mp hy
      exact .row (x, i)
  | vertices =>
      obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hy
      exact .vertex x
  | edges =>
      obtain ⟨e, rfl⟩ := ZFSet.mem_range.mp hy
      exact .orderedPair (.vertex e.val.1) (.vertex e.val.2)
  | colors =>
      obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hy
      exact .orderedPair (.vertex x) (.old _ (hcolor x))
  | empty => exact (ZFSet.not_mem_empty y hy).elim
  | singleton hx =>
      have heq := ZFSet.mem_singleton.mp hy
      exact heq ▸ hx
  | unorderedPair hx hz =>
      rcases ZFSet.mem_pair.mp hy with heq | heq
      · exact heq ▸ hx
      · exact heq ▸ hz
  | orderedPair hx hz =>
      rcases (show y = {_} ∨ y = {_, _} from ZFSet.mem_pair.mp hy) with rfl | rfl
      · exact .singleton hx
      · exact .unorderedPair hx hz

/-- Every value in the cover has an actual finite expression. Vertex values
are recovered from row parameters; collections are projections of A. -/
theorem cover_generated [Nonempty K] (C : ZFSet.{u})
    (indexCode : Xi → ZFSet.{u}) (hcode : Function.Injective indexCode)
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (hmeets : GenericCopy.MeetsRowSeparation G)
    (colorLabel : V → ZFSet.{u}) (adj : V → V → Prop)
    {z : ZFSet.{u}} (hz : Cover C indexCode G colorLabel adj z) :
    Generated (graphValue indexCode G colorLabel adj) C indexCode G z := by
  induction hz with
  | old z hz => exact FiniteEvaluation.Generated.old (oldValue := fun c : C.toSet => c.val) ⟨z, hz⟩
  | row a => exact FiniteEvaluation.Generated.param a
  | vertex x =>
      obtain ⟨i⟩ := (inferInstance : Nonempty K)
      have hrow : Generated (graphValue indexCode G colorLabel adj) C indexCode G
          (rowValue indexCode G (x, i)) := FiniteEvaluation.Generated.param (x, i)
      have h := generated_recover hrow
      rwa [recoverVertex_graph_row indexCode hcode G hG hmeets colorLabel adj x i] at h
  | vertices =>
      have h : Generated (graphValue indexCode G colorLabel adj) C indexCode G
          (first (graphValue indexCode G colorLabel adj)) := generated_first generated_graph
      simpa only [graphValue, first_pair] using h
  | edges =>
      have h : Generated (graphValue indexCode G colorLabel adj) C indexCode G
          (first (second (graphValue indexCode G colorLabel adj))) :=
        generated_first (generated_second generated_graph)
      simpa only [graphValue, first_pair, second_pair] using h
  | colors =>
      have h : Generated (graphValue indexCode G colorLabel adj) C indexCode G
          (second (second (graphValue indexCode G colorLabel adj))) :=
        generated_second (generated_second generated_graph)
      simpa only [graphValue, first_pair, second_pair] using h
  | empty => exact generated_empty
  | singleton _ ih => exact generated_singleton ih
  | unorderedPair _ _ ihx ihy => exact generated_unorderedPair ihx ihy
  | orderedPair _ _ ihx ihy => exact generated_orderedPair ihx ihy

/-- Full initial-level representation, with an explicit old-data container. -/
theorem tc_generated [Nonempty K] (C : ZFSet.{u}) (hC : C.IsTransitive)
    (indexCode : Xi → ZFSet.{u}) (hcode : Function.Injective indexCode)
    (hindex : ∀ ξ, indexCode ξ ∈ C)
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (hmeets : GenericCopy.MeetsRowSeparation G)
    (colorLabel : V → ZFSet.{u}) (hcolor : ∀ x, colorLabel x ∈ C)
    (adj : V → V → Prop) {z : ZFSet.{u}}
    (hz : z ∈ ConcreteHierarchy.tc (graphValue indexCode G colorLabel adj)) :
    Generated (graphValue indexCode G colorLabel adj) C indexCode G z := by
  apply cover_generated C indexCode hcode G hG hmeets colorLabel adj
  exact ConcreteHierarchy.tc_induction (cover_graph C indexCode G colorLabel adj)
    (fun x hx y hy => cover_mem C hC indexCode hindex G colorLabel hcolor adj hx hy) hz

/-- The old-data container is fixed independently of the condition family. -/
noncomputable def oldData (indexCode : Xi → ZFSet.{u}) (colorLabel : V → ZFSet.{u}) : ZFSet.{u} :=
  ConcreteHierarchy.tc (ZFSet.range indexCode ∪ ZFSet.range colorLabel)

theorem oldData_transitive (indexCode : Xi → ZFSet.{u}) (colorLabel : V → ZFSet.{u}) :
    (oldData indexCode colorLabel).IsTransitive := ConcreteHierarchy.transitive_tc _

theorem index_mem_oldData (indexCode : Xi → ZFSet.{u}) (colorLabel : V → ZFSet.{u}) (ξ : Xi) :
    indexCode ξ ∈ oldData indexCode colorLabel :=
  (oldData_transitive indexCode colorLabel).mem_trans
    (ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_range.mpr ⟨ξ, rfl⟩)))
    (ConcreteHierarchy.self_mem_tc _)

theorem color_mem_oldData (indexCode : Xi → ZFSet.{u}) (colorLabel : V → ZFSet.{u}) (x : V) :
    colorLabel x ∈ oldData indexCode colorLabel :=
  (oldData_transitive indexCode colorLabel).mem_trans
    (ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_range.mpr ⟨x, rfl⟩)))
    (ConcreteHierarchy.self_mem_tc _)

/-- Every element of the actual TC seed has a concrete finite instruction;
neither the old-data set nor seed representability is a hypothesis. -/
theorem tc_exists_instruction [Nonempty K]
    (indexCode : Xi → ZFSet.{u}) (hcode : Function.Injective indexCode)
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (hmeets : GenericCopy.MeetsRowSeparation G)
    (colorLabel : V → ZFSet.{u}) (adj : V → V → Prop)
    {z : ZFSet.{u}} (hz : z ∈ ConcreteHierarchy.tc (graphValue indexCode G colorLabel adj)) :
    ∃ t : FiniteEvaluation.Instruction (oldData indexCode colorLabel).toSet (V × K) Primitive arity,
      FiniteEvaluation.eval (fun c => c.val) (rowValue indexCode G)
        (operation (graphValue indexCode G colorLabel adj)) t = z := by
  exact (tc_generated (oldData indexCode colorLabel) (oldData_transitive indexCode colorLabel)
    indexCode hcode (index_mem_oldData indexCode colorLabel) G hG hmeets colorLabel
    (color_mem_oldData indexCode colorLabel) adj hz).exists_instruction

end Boffa.CopySeed
