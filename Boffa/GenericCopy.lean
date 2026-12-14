import Boffa.FreshBits

/-!
# The pure copying sets from a directed family of conditions

The union of a directed family is used to define each generic row and each
copied vertex. Meeting the row-separation dense sets proved in `FreshBits`
implies distinct rows, disjoint copied vertices, and recovery of a unique
vertex from one of its members. No generic family is asserted to exist here;
the later ground-model forcing interpretation must supply it and its density
meeting property.
-/

namespace Boffa.GenericCopy

universe u
variable {Coord Row V K Xi : Type u} {κ : Cardinal.{u}}

def DirectedFamily (G : Set (SmallBits κ Coord)) : Prop :=
  ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, Extends r.bits p.bits ∧ Extends r.bits q.bits

noncomputable def union (G : Set (SmallBits κ Coord)) : PartialBits Coord :=
  unionBits (fun p : G => p.val.bits)

theorem family_agrees (G : Set (SmallBits κ Coord)) (hG : DirectedFamily G)
    (p q : G) : AgreeOnOverlap p.val.bits q.val.bits := by
  obtain ⟨r, _, hrp, hrq⟩ := hG p.val p.property q.val q.property
  exact agreeOnOverlap_of_common_extension hrp hrq

theorem union_extends (G : Set (SmallBits κ Coord)) (hG : DirectedFamily G)
    (p : SmallBits κ Coord) (hp : p ∈ G) : Extends (union G) p.bits :=
  unionBits_extends _ (family_agrees G hG) ⟨p, hp⟩

theorem union_total (G : Set (SmallBits κ Coord)) (hG : DirectedFamily G)
    (hmeets : ∀ c, ∃ p ∈ G, ∃ b, p.bits c = some b) :
    ∀ c, ∃ b, union G c = some b := by
  intro c
  obtain ⟨p, hp, b, hb⟩ := hmeets c
  exact ⟨b, union_extends G hG p hp c b hb⟩

/-- The subset of bit indices whose generic row has value true. -/
noncomputable def rowSet (G : Set (SmallBits κ (Row × Xi))) (x : Row) : Set Xi :=
  {ξ | union G (x, ξ) = some true}

/-- This is the usual meeting property for the actual dense sets constructed
by `SmallBits.row_separation_dense`; it is not row injectivity as an input. -/
def MeetsRowSeparation (G : Set (SmallBits κ (Row × Xi))) : Prop :=
  ∀ a b, a ≠ b → ∃ p ∈ G, ∃ ξ,
    p.bits (a, ξ) = some false ∧ p.bits (b, ξ) = some true

theorem rowSet_injective (G : Set (SmallBits κ (Row × Xi)))
    (hG : DirectedFamily G) (hmeets : MeetsRowSeparation G) :
    Function.Injective (rowSet G) := by
  intro a b heq
  by_contra hne
  obtain ⟨p, hp, ξ, ha, hb⟩ := hmeets a b hne
  have hfalse : union G (a, ξ) = some false := union_extends G hG p hp _ _ ha
  have htrue : ξ ∈ rowSet G b := union_extends G hG p hp _ _ hb
  have htrue' : ξ ∈ rowSet G a := by rw [heq]; exact htrue
  change union G (a, ξ) = some true at htrue'
  rw [hfalse] at htrue'
  cases htrue'

/-- The pure copied vertex is the set of all rows in its coordinate fiber. -/
noncomputable def vertexSet (G : Set (SmallBits κ ((V × K) × Xi)))
    (x : V) : Set (Set Xi) := {r | ∃ i : K, rowSet G (x, i) = r}

theorem row_mem_vertexSet (G : Set (SmallBits κ ((V × K) × Xi))) (x : V) (i : K) :
    rowSet G (x, i) ∈ vertexSet G x := ⟨i, rfl⟩

theorem vertexSets_disjoint (G : Set (SmallBits κ ((V × K) × Xi)))
    (hG : DirectedFamily G) (hmeets : MeetsRowSeparation G)
    {x y : V} (hxy : x ≠ y) : Disjoint (vertexSet G x) (vertexSet G y) := by
  apply Set.disjoint_left.mpr
  rintro r ⟨i, hi⟩ ⟨j, hj⟩
  have hp := rowSet_injective G hG hmeets (hi.trans hj.symm)
  exact hxy (congrArg Prod.fst hp)

theorem vertexSet_injective [Nonempty K]
    (G : Set (SmallBits κ ((V × K) × Xi)))
    (hG : DirectedFamily G) (hmeets : MeetsRowSeparation G) :
    Function.Injective (vertexSet G) := by
  classical
  intro x y hxy
  obtain ⟨i⟩ := (inferInstance : Nonempty K)
  have hm : rowSet G (x, i) ∈ vertexSet G y := by
    rw [← hxy]
    exact row_mem_vertexSet G x i
  obtain ⟨j, hj⟩ := hm
  exact (congrArg Prod.fst (rowSet_injective G hG hmeets hj)).symm

/-- A member of one copied vertex identifies that vertex uniquely. -/
theorem unique_vertex_of_member (G : Set (SmallBits κ ((V × K) × Xi)))
    (hG : DirectedFamily G) (hmeets : MeetsRowSeparation G)
    (x : V) (r : Set Xi) (hr : r ∈ vertexSet G x) :
    ∃! y : V, r ∈ vertexSet G y := by
  refine ⟨x, hr, ?_⟩
  intro y hy
  by_contra hne
  exact (Set.disjoint_left.mp (vertexSets_disjoint G hG hmeets hne)) hy hr

end Boffa.GenericCopy
