import Boffa.CopyNames
import Boffa.FiniteEvaluation
import Boffa.SupportComparison

/-!
# Evaluation agrees between transported copying families

An instruction is interpreted using the actual copied graph as its distinguished
set parameter, actual row sets as variable leaves, and a fixed interpretation
of old leaves. Primitive operations may be any specified functions of that
graph parameter. The concrete definability/hierarchy operations are one such
instance; no commutation axiom for operations or automorphism of a fixed
membership universe is assumed.

When transport fixes the finitely many used row coordinates, both evaluations
are equal: the complete graph parameter is equal by the concrete transport
theorem, and each used row value is equal. These are still external finite
instructions and set values, not nonstandard internal codes or forcing truth.
-/

namespace Boffa.CopyEvaluation

universe u v w c i
variable {V K Xi : Type u} {κ : Cardinal.{u}}
variable {Old : Type v} {Op : Type w} {arity : Op → ℕ}

/-- Evaluate using actual set-valued copied data in the family `G`. -/
noncomputable def value
    (indexCode : Xi → ZFSet.{u}) (colorLabel : V → ZFSet.{u})
    (adj : V → V → Prop) (oldValue : Old → ZFSet.{u})
    (operations : ZFSet.{u} → (op : Op) → (Fin (arity op) → ZFSet.{u}) → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi)))
    (t : FiniteEvaluation.Instruction Old (V × K) Op arity) : ZFSet.{u} :=
  FiniteEvaluation.eval oldValue (CopyNames.rowValue indexCode G)
    (operations (CopyNames.graphValue indexCode G colorLabel adj)) t

/-- Actual evaluation is identical between `G` and its transported family
when the used row coordinates are protected. Only equality of the graph
parameter and of the used leaves is needed; the operation interpretation
is held fixed as a function of the graph parameter. -/
theorem value_transport_of_fixed [DecidableEq (V × K)]
    (indexCode : Xi → ZFSet.{u}) (colorLabel : V → ZFSet.{u})
    (adj : V → V → Prop) (oldValue : Old → ZFSet.{u})
    (operations : ZFSet.{u} → (op : Op) → (Fin (arity op) → ZFSet.{u}) → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (g : ColoredGraph.Automorphism colorLabel adj) (σ : V → Equiv.Perm K)
    (t : FiniteEvaluation.Instruction Old (V × K) Op arity)
    (hfix : ∀ c : (V × K) × Xi, c.1 ∈ FiniteEvaluation.support t →
      FiberPermutations.bitPerm g.toEquiv σ c = c) :
    value indexCode colorLabel adj oldValue operations
        (GenericCopy.transport (FiberPermutations.bitPerm g.toEquiv σ) G) t =
      value indexCode colorLabel adj oldValue operations G t := by
  unfold value
  rw [CopyNames.graphValue_transport indexCode G hG colorLabel adj g σ]
  apply FiniteEvaluation.eval_eq_of_agree_on_support
  intro a ha
  exact CopyNames.rowValue_transport_of_fixed indexCode G hG _ a
    (fun ξ => hfix (a, ξ) ha)

/-- The inverse-transport form required by the common-filter comparison. -/
theorem value_inverse_transport_of_fixed [DecidableEq (V × K)]
    (indexCode : Xi → ZFSet.{u}) (colorLabel : V → ZFSet.{u})
    (adj : V → V → Prop) (oldValue : Old → ZFSet.{u})
    (operations : ZFSet.{u} → (op : Op) → (Fin (arity op) → ZFSet.{u}) → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (g : ColoredGraph.Automorphism colorLabel adj) (σ : V → Equiv.Perm K)
    (t : FiniteEvaluation.Instruction Old (V × K) Op arity)
    (hfix : ∀ c : (V × K) × Xi, c.1 ∈ FiniteEvaluation.support t →
      FiberPermutations.bitPerm g.toEquiv σ c = c) :
    value indexCode colorLabel adj oldValue operations
        (GenericCopy.transport (FiberPermutations.bitPerm g.toEquiv σ).symm G) t =
      value indexCode colorLabel adj oldValue operations G t := by
  let π := FiberPermutations.bitPerm (Xi := Xi) g.toEquiv σ
  have hreturn : GenericCopy.transport π (GenericCopy.transport π.symm G) = G := by
    simpa only [Equiv.symm_symm] using GenericCopy.transport_symm π.symm G
  have h := value_transport_of_fixed indexCode colorLabel adj oldValue operations
    (GenericCopy.transport π.symm G) (GenericCopy.directed_transport π.symm G hG) g σ t hfix
  change value indexCode colorLabel adj oldValue operations
    (GenericCopy.transport π (GenericCopy.transport π.symm G)) t = _ at h
  rw [hreturn] at h
  exact h.symm

/-- Copied tuples transform in the inverse-transport direction. -/
theorem tuple_inverse_transport
    (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (g : Equiv.Perm V) (σ : V → Equiv.Perm K) (xs : List V) :
    CopyNames.tupleValue indexCode
        (GenericCopy.transport (FiberPermutations.bitPerm g σ).symm G) xs =
      CopyNames.tupleValue indexCode G (xs.map g) := by
  let π := FiberPermutations.bitPerm (Xi := Xi) g σ
  have hreturn : GenericCopy.transport π (GenericCopy.transport π.symm G) = G := by
    simpa only [Equiv.symm_symm] using GenericCopy.transport_symm π.symm G
  have h := CopyNames.tupleValue_transport indexCode (GenericCopy.transport π.symm G)
    (GenericCopy.directed_transport π.symm G hG) g σ xs
  change CopyNames.tupleValue indexCode
    (GenericCopy.transport π (GenericCopy.transport π.symm G)) (xs.map g) = _ at h
  rw [hreturn] at h
  exact h.symm

/-- Relabel a graph's colors by a fixed coding function. Its actual
automorphisms still preserve the resulting set-valued labels. -/
def labelAutomorphism {Color : Type c}
    (color : V → Color) (label : Color → ZFSet.{u}) (adj : V → V → Prop)
    (g : ColoredGraph.Automorphism color adj) :
    ColoredGraph.Automorphism (fun x => label (color x)) adj where
  toEquiv := g.toEquiv
  color_eq := fun x => congrArg label (g.color_eq x)
  adj_iff := g.adj_iff

/-- A concrete evaluator's local determination gives finite graph support.

The copy and value transport premises of `SupportComparison` are discharged
here by actual tuple copying and finite evaluation. The remaining local
determination premise explicitly records the forcing-truth boundary: one
condition must determine the ground pullback in every comparison family.
Neither support nor equivariance of the whole evaluator is assumed. -/
theorem list_supported_of_local_evaluation
    {Color : Type c} {Index : Type i} [Countable Index] [DecidableEq (V × K)]
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hcarrier : κ ≤ Cardinal.mk K)
    (indexCode : Xi → ZFSet.{u}) (color : V → Color) (label : Color → ZFSet.{u})
    (adj : V → V → Prop) (oldValue : Old → ZFSet.{u})
    (operations : ZFSet.{u} → (op : Op) → (Fin (arity op) → ZFSet.{u}) → ZFSet.{u})
    (p : SmallBits κ ((V × K) × Xi))
    (D : Index → SmallBits κ ((V × K) × Xi) → Prop)
    (hdense : ∀ i, SmallBits.Dense (D i))
    (t : FiniteEvaluation.Instruction Old (V × K) Op arity) (Y : Set (List V))
    (determines : ∀ G, CountableGeneric.IsFilterFamily G → SupportComparison.Meets D G →
      p ∈ G → ∀ xs, CopyNames.tupleValue indexCode G xs ∈
        value indexCode (fun x => label (color x)) adj oldValue operations G t ↔ xs ∈ Y) :
    TupleRecords.ListSupported color adj
      ((FiniteEvaluation.support t).toList.map Prod.fst) Y := by
  apply SupportComparison.list_supported_of_local_determination (Index := Index) κ hκ hcarrier p
    (FiniteEvaluation.support t) color adj D hdense (CopyNames.tupleValue indexCode)
    (fun G => value indexCode (fun x => label (color x)) adj oldValue operations G t)
    (fun x y : ZFSet.{u} => x ∈ y) Y
  · intro g σ G hG xs
    exact tuple_inverse_transport indexCode G hG.2.1 g.toEquiv σ xs
  · intro g σ hfix G hG
    exact value_inverse_transport_of_fixed indexCode (fun x => label (color x)) adj
      oldValue operations G hG.2.1 (labelAutomorphism color label adj g) σ t hfix
  · exact determines

end Boffa.CopyEvaluation
