import Boffa.GenericTransport
import Boffa.RecordRanks
import Mathlib.SetTheory.ZFC.Basic

/-!
# Actual set values for the copied rows and graph

The previous typed copying construction is now represented by concrete
`ZFSet` values. A supplied map codes the bit indices; ordinary ranges and
Kuratowski pairs code rows, copied vertices, edges, colors, and the full graph.
Transport invariance is derived from the actual coordinate/family action.

`indexCode` is an explicit coding map, not assumed injective for any transport
theorem. Injectivity is required only for the separate faithful-copy results.
These are ambient set values, not yet names interpreted inside arbitrary W.
-/

namespace Boffa.CopyNames

universe u
variable {Row V K Xi : Type u} {κ : Cardinal.{u}}

/-- Represent an arbitrary subset of the index type by its actual set of codes. -/
noncomputable def setValue (indexCode : Xi → ZFSet.{u}) (S : Set Xi) : ZFSet.{u} :=
  ZFSet.range (fun ξ : S => indexCode ξ.val)

theorem mem_setValue (indexCode : Xi → ZFSet.{u}) (S : Set Xi) (z : ZFSet.{u}) :
    z ∈ setValue indexCode S ↔ ∃ ξ ∈ S, indexCode ξ = z := by
  simp only [setValue, ZFSet.mem_range, Set.mem_range]
  constructor
  · rintro ⟨ξ, hξ⟩
    exact ⟨ξ.val, ξ.property, hξ⟩
  · rintro ⟨ξ, hξ, hz⟩
    exact ⟨⟨ξ, hξ⟩, hz⟩

theorem setValue_injective (indexCode : Xi → ZFSet.{u})
    (hcode : Function.Injective indexCode) : Function.Injective (setValue indexCode) := by
  intro S T heq
  ext ξ
  have hiff : indexCode ξ ∈ setValue indexCode S ↔ indexCode ξ ∈ setValue indexCode T := by
    rw [heq]
  simpa only [mem_setValue, hcode.eq_iff, exists_eq_right] using hiff

/-- The concrete set represented by a generic row. -/
noncomputable def rowValue (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ (Row × Xi))) (x : Row) : ZFSet.{u} :=
  setValue indexCode (GenericCopy.rowSet G x)

theorem rowValue_transport (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ (Row × Xi))) (hG : GenericCopy.DirectedFamily G)
    (ρ : Equiv.Perm Row) (x : Row) :
    rowValue indexCode (GenericCopy.transport (Equiv.prodCongr ρ (Equiv.refl Xi)) G) (ρ x) =
      rowValue indexCode G x := by
  exact congrArg (setValue indexCode) (GenericCopy.rowSet_transport G hG ρ x)

theorem rowValue_transport_of_fixed (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ (Row × Xi))) (hG : GenericCopy.DirectedFamily G)
    (π : Equiv.Perm (Row × Xi)) (x : Row) (hfix : ∀ ξ, π (x, ξ) = (x, ξ)) :
    rowValue indexCode (GenericCopy.transport π G) x = rowValue indexCode G x := by
  exact congrArg (setValue indexCode) (GenericCopy.rowSet_transport_of_fixed G hG π x hfix)

theorem rowValue_injective (indexCode : Xi → ZFSet.{u})
    (hcode : Function.Injective indexCode) (G : Set (SmallBits κ (Row × Xi)))
    (hG : GenericCopy.DirectedFamily G) (hmeets : GenericCopy.MeetsRowSeparation G) :
    Function.Injective (rowValue indexCode G) := by
  intro x y hxy
  exact GenericCopy.rowSet_injective G hG hmeets (setValue_injective indexCode hcode hxy)

/-- A copied vertex is the actual set of its row values. -/
noncomputable def vertexValue (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (x : V) : ZFSet.{u} :=
  ZFSet.range (fun i : K => rowValue indexCode G (x, i))

theorem mem_vertexValue (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (x : V) (z : ZFSet.{u}) :
    z ∈ vertexValue indexCode G x ↔ ∃ i : K, rowValue indexCode G (x, i) = z := by
  exact ZFSet.mem_range

theorem vertexValue_transport (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (g : Equiv.Perm V) (σ : V → Equiv.Perm K) (x : V) :
    vertexValue indexCode (GenericCopy.transport (FiberPermutations.bitPerm g σ) G) (g x) =
      vertexValue indexCode G x := by
  have hrow (i : K) := rowValue_transport indexCode G hG
    (FiberPermutations.fiberPerm g σ) (x, i)
  ext z
  simp only [mem_vertexValue]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(σ x).symm i, ?_⟩
    have heq := hrow ((σ x).symm i)
    simp only [FiberPermutations.fiberPerm_apply, Equiv.apply_symm_apply] at heq
    exact heq.symm.trans hi
  · rintro ⟨i, hi⟩
    exact ⟨σ x i, (hrow i).trans hi⟩

/-- A concrete row member determines its copied vertex coordinate uniquely. -/
theorem unique_vertex_of_member (indexCode : Xi → ZFSet.{u})
    (hcode : Function.Injective indexCode)
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (hmeets : GenericCopy.MeetsRowSeparation G)
    (x : V) (r : ZFSet.{u}) (hr : r ∈ vertexValue indexCode G x) :
    ∃! y : V, r ∈ vertexValue indexCode G y := by
  refine ⟨x, hr, ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := (mem_vertexValue indexCode G x r).mp hr
  obtain ⟨j, hj⟩ := (mem_vertexValue indexCode G y r).mp hy
  exact congrArg Prod.fst (rowValue_injective indexCode hcode G hG hmeets (hj.trans hi.symm))

theorem vertexValue_injective [Nonempty K] (indexCode : Xi → ZFSet.{u})
    (hcode : Function.Injective indexCode)
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (hmeets : GenericCopy.MeetsRowSeparation G) :
    Function.Injective (vertexValue indexCode G) := by
  intro x y hxy
  obtain ⟨i⟩ := (inferInstance : Nonempty K)
  have hm : rowValue indexCode G (x, i) ∈ vertexValue indexCode G x :=
    (mem_vertexValue indexCode G x _).mpr ⟨i, rfl⟩
  rw [hxy] at hm
  obtain ⟨j, hj⟩ := (mem_vertexValue indexCode G y _).mp hm
  exact (congrArg Prod.fst (rowValue_injective indexCode hcode G hG hmeets hj)).symm

/-- The actual copied finite tuple, using the already proved injective
Kuratowski-list code. -/
noncomputable def tupleValue (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (xs : List V) : ZFSet.{u} :=
  RecordRanks.listCode (xs.map (vertexValue indexCode G))

theorem tupleValue_transport (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (g : Equiv.Perm V) (σ : V → Equiv.Perm K) (xs : List V) :
    tupleValue indexCode (GenericCopy.transport (FiberPermutations.bitPerm g σ) G)
        (xs.map g) = tupleValue indexCode G xs := by
  unfold tupleValue
  simp only [List.map_map, Function.comp_def, vertexValue_transport indexCode G hG g σ]

theorem tupleValue_injective [Nonempty K] (indexCode : Xi → ZFSet.{u})
    (hcode : Function.Injective indexCode)
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (hmeets : GenericCopy.MeetsRowSeparation G) :
    Function.Injective (tupleValue indexCode G) := by
  exact RecordRanks.listCode_injective.comp
    (List.map_injective_iff.mpr (vertexValue_injective indexCode hcode G hG hmeets))

/-- The actual set of all copied vertices. -/
noncomputable def vertexCollection (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) : ZFSet.{u} :=
  ZFSet.range (vertexValue indexCode G)

/-- The actual set of ordered pairs representing the copied edge relation. -/
noncomputable def edgeCollection (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (adj : V → V → Prop) : ZFSet.{u} :=
  ZFSet.range (fun e : {xy : V × V // adj xy.1 xy.2} =>
    ZFSet.pair (vertexValue indexCode G e.val.1) (vertexValue indexCode G e.val.2))

/-- The actual set of ordered pairs representing the copied color relation. -/
noncomputable def colorCollection (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (colorLabel : V → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun x : V => ZFSet.pair (vertexValue indexCode G x) (colorLabel x))

/-- A concrete nested Kuratowski-pair code for the entire copied graph. -/
noncomputable def graphValue (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (colorLabel : V → ZFSet.{u})
    (adj : V → V → Prop) : ZFSet.{u} :=
  ZFSet.pair (vertexCollection indexCode G)
    (ZFSet.pair (edgeCollection indexCode G adj) (colorCollection indexCode G colorLabel))

theorem vertexCollection_transport (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (g : Equiv.Perm V) (σ : V → Equiv.Perm K) :
    vertexCollection indexCode (GenericCopy.transport (FiberPermutations.bitPerm g σ) G) =
      vertexCollection indexCode G := by
  ext z
  simp only [vertexCollection, ZFSet.mem_range, Set.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := g.surjective x
    exact ⟨y, (vertexValue_transport indexCode G hG g σ y).symm.trans hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨g x, (vertexValue_transport indexCode G hG g σ x).trans hx⟩

theorem edgeCollection_transport (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (g : Equiv.Perm V) (σ : V → Equiv.Perm K)
    (adj : V → V → Prop) (hadj : ∀ x y, adj (g x) (g y) ↔ adj x y) :
    edgeCollection indexCode (GenericCopy.transport (FiberPermutations.bitPerm g σ) G) adj =
      edgeCollection indexCode G adj := by
  ext z
  simp only [edgeCollection, ZFSet.mem_range, Set.mem_range]
  constructor
  · rintro ⟨⟨⟨x, y⟩, hxy⟩, hz⟩
    obtain ⟨a, rfl⟩ := g.surjective x
    obtain ⟨b, rfl⟩ := g.surjective y
    refine ⟨⟨(a, b), (hadj a b).mp hxy⟩, ?_⟩
    simpa only [vertexValue_transport indexCode G hG g σ] using hz
  · rintro ⟨⟨⟨x, y⟩, hxy⟩, hz⟩
    refine ⟨⟨(g x, g y), (hadj x y).mpr hxy⟩, ?_⟩
    simpa only [vertexValue_transport indexCode G hG g σ] using hz

theorem colorCollection_transport (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (g : Equiv.Perm V) (σ : V → Equiv.Perm K)
    (colorLabel : V → ZFSet.{u}) (hcolor : ∀ x, colorLabel (g x) = colorLabel x) :
    colorCollection indexCode (GenericCopy.transport (FiberPermutations.bitPerm g σ) G) colorLabel =
      colorCollection indexCode G colorLabel := by
  ext z
  simp only [colorCollection, ZFSet.mem_range, Set.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := g.surjective x
    exact ⟨a, by simpa only [vertexValue_transport indexCode G hG g σ, hcolor] using hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨g x, by simpa only [vertexValue_transport indexCode G hG g σ, hcolor] using hx⟩

/-- The complete concrete set-valued graph parameter is unchanged between
the two transported family worlds. No injectivity of indexCode is needed. -/
theorem graphValue_transport (indexCode : Xi → ZFSet.{u})
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : GenericCopy.DirectedFamily G)
    (colorLabel : V → ZFSet.{u}) (adj : V → V → Prop)
    (g : ColoredGraph.Automorphism colorLabel adj) (σ : V → Equiv.Perm K) :
    graphValue indexCode (GenericCopy.transport (FiberPermutations.bitPerm g.toEquiv σ) G)
        colorLabel adj = graphValue indexCode G colorLabel adj := by
  unfold graphValue
  rw [vertexCollection_transport indexCode G hG g.toEquiv σ,
    edgeCollection_transport indexCode G hG g.toEquiv σ adj g.adj_iff,
    colorCollection_transport indexCode G hG g.toEquiv σ colorLabel g.color_eq]

end Boffa.CopyNames
