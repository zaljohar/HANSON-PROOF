import Boffa.GenericCopy
import Boffa.FiberPermutations
import Boffa.GraphMaps

/-!
# Concrete transport of the copied graph between condition families

Coordinate permutations act on actual small conditions and on their directed
families. Their unions, row sets, and copied vertices satisfy the expected
transport identities. The copied graph code is unchanged when its graph
coordinates are moved by a color-preserving graph automorphism.

These identities compare the constructions from `G` and its transported
family. They do not assert that a permutation of conditions induces an
automorphism of the membership structure of one fixed forcing extension.
No genericity or forcing relation is postulated here.
-/

namespace Boffa

universe u v
variable {Coord Row V K Xi : Type u} {κ : Cardinal.{u}}

namespace SmallBits

theorem ext_bits {p q : SmallBits κ Coord} (h : p.bits = q.bits) : p = q := by
  cases p
  cases q
  cases h
  rfl

@[simp] theorem permute_refl (p : SmallBits κ Coord) :
    permute (Equiv.refl Coord) p = p := by
  apply ext_bits
  rfl

theorem permute_trans (π ρ : Equiv.Perm Coord) (p : SmallBits κ Coord) :
    permute ρ (permute π p) = permute (π.trans ρ) p := by
  apply ext_bits
  rfl

@[simp] theorem permute_symm (π : Equiv.Perm Coord) (p : SmallBits κ Coord) :
    permute π.symm (permute π p) = p := by
  apply ext_bits
  funext c
  simp [permute, permuteBits]

@[simp] theorem permute_symm' (π : Equiv.Perm Coord) (p : SmallBits κ Coord) :
    permute π (permute π.symm p) = p := by
  apply ext_bits
  funext c
  simp [permute, permuteBits]

/-- Coordinate transport is an actual equivalence of conditions. -/
def permuteEquiv (π : Equiv.Perm Coord) : Equiv.Perm (SmallBits κ Coord) where
  toFun := permute π
  invFun := permute π.symm
  left_inv := permute_symm π
  right_inv := permute_symm' π

theorem extends_permute_iff (π : Equiv.Perm Coord) (p q : SmallBits κ Coord) :
    Extends (permute π q).bits (permute π p).bits ↔ Extends q.bits p.bits := by
  constructor
  · intro h c b hp
    simpa [permute, permuteBits] using h (π c) b (by simpa [permute, permuteBits] using hp)
  · intro h c b hp
    exact h (π.symm c) b hp

end SmallBits

namespace GenericCopy

/-- Move the actual conditions, retaining exactly their image family. -/
def transport (π : Equiv.Perm Coord) (G : Set (SmallBits κ Coord)) :
    Set (SmallBits κ Coord) := SmallBits.permute π '' G

@[simp] theorem transport_symm (π : Equiv.Perm Coord)
    (G : Set (SmallBits κ Coord)) : transport π.symm (transport π G) = G := by
  ext p
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    simpa using hr
  · intro hp
    exact ⟨SmallBits.permute π p, ⟨p, hp, rfl⟩, SmallBits.permute_symm π p⟩

theorem directed_transport (π : Equiv.Perm Coord)
    (G : Set (SmallBits κ Coord)) (hG : DirectedFamily G) :
    DirectedFamily (transport π G) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr, hrp, hrq⟩ := hG p hp q hq
  exact ⟨SmallBits.permute π r, ⟨r, hr, rfl⟩,
    (SmallBits.extends_permute_iff π p r).mpr hrp,
    (SmallBits.extends_permute_iff π q r).mpr hrq⟩

theorem union_some_iff (G : Set (SmallBits κ Coord)) (hG : DirectedFamily G)
    (c : Coord) (b : Bool) :
    union G c = some b ↔ ∃ p ∈ G, p.bits c = some b := by
  change unionBits (fun p : G => p.val.bits) c = some b ↔ _
  rw [unionBits_some_iff _ (family_agrees G hG)]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.val, p.property, hp⟩
  · rintro ⟨p, hp, hb⟩
    exact ⟨⟨p, hp⟩, hb⟩

/-- Transport and directed union commute, including undecided coordinates. -/
theorem union_transport_apply (G : Set (SmallBits κ Coord)) (hG : DirectedFamily G)
    (π : Equiv.Perm Coord) (c : Coord) :
    union (transport π G) (π c) = union G c := by
  have hiff (b : Bool) :
      union (transport π G) (π c) = some b ↔ union G c = some b := by
    rw [union_some_iff _ (directed_transport π G hG), union_some_iff _ hG]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hb⟩
      exact ⟨p, hp, by simpa [SmallBits.permute] using hb⟩
    · rintro ⟨p, hp, hb⟩
      exact ⟨SmallBits.permute π p, ⟨p, hp, rfl⟩,
        by simpa [SmallBits.permute] using hb⟩
  cases h : union G c with
  | none =>
    cases h' : union (transport π G) (π c) with
    | none => rfl
    | some b =>
      have hf := (hiff b).mp h'
      rw [h] at hf
      cases hf
  | some b => exact (hiff b).mpr h

theorem union_transport (G : Set (SmallBits κ Coord)) (hG : DirectedFamily G)
    (π : Equiv.Perm Coord) :
    union (transport π G) = permuteBits π (union G) := by
  funext c
  simpa [permuteBits] using union_transport_apply G hG π (π.symm c)

/-- Every row moves to the row with its permuted label. -/
theorem rowSet_transport (G : Set (SmallBits κ (Row × Xi)))
    (hG : DirectedFamily G) (ρ : Equiv.Perm Row) (x : Row) :
    rowSet (transport (Equiv.prodCongr ρ (Equiv.refl Xi)) G) (ρ x) = rowSet G x := by
  ext ξ
  change union (transport (Equiv.prodCongr ρ (Equiv.refl Xi)) G) (ρ x, ξ) = some true ↔ _
  rw [show (ρ x, ξ) = (Equiv.prodCongr ρ (Equiv.refl Xi)) (x, ξ) from rfl,
    union_transport_apply G hG]
  rfl

/-- Fixing every coordinate of one row fixes its value between the families.
This form also handles an empty bit-index type without choosing an index. -/
theorem rowSet_transport_of_fixed (G : Set (SmallBits κ (Row × Xi)))
    (hG : DirectedFamily G) (π : Equiv.Perm (Row × Xi)) (x : Row)
    (hfix : ∀ ξ, π (x, ξ) = (x, ξ)) :
    rowSet (transport π G) x = rowSet G x := by
  ext ξ
  change union (transport π G) (x, ξ) = some true ↔ _
  rw [← hfix ξ, union_transport_apply G hG]
  rfl

/-- Fiber reindexing leaves the whole copied vertex unchanged after moving
its vertex coordinate. No nonempty-fiber assumption is needed. -/
theorem vertexSet_transport (G : Set (SmallBits κ ((V × K) × Xi)))
    (hG : DirectedFamily G) (g : Equiv.Perm V) (σ : V → Equiv.Perm K) (x : V) :
    vertexSet (transport (FiberPermutations.bitPerm g σ) G) (g x) = vertexSet G x := by
  have hrow (i : K) := rowSet_transport G hG (FiberPermutations.fiberPerm g σ) (x, i)
  ext r
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(σ x).symm i, ?_⟩
    have heq := hrow ((σ x).symm i)
    simp only [FiberPermutations.fiberPerm_apply, Equiv.apply_symm_apply] at heq
    exact heq.symm.trans hi
  · rintro ⟨i, hi⟩
    exact ⟨σ x i, (hrow i).trans hi⟩

/-- Actual copied vertex set. -/
noncomputable def copiedVertices (G : Set (SmallBits κ ((V × K) × Xi))) :
    Set (Set (Set Xi)) := Set.range (vertexSet G)

/-- Actual copied edge relation, represented by ordered pairs of buckets. -/
noncomputable def copiedEdges (G : Set (SmallBits κ ((V × K) × Xi)))
    (adj : V → V → Prop) : Set (Set (Set Xi) × Set (Set Xi)) :=
  {e | ∃ x y, adj x y ∧ vertexSet G x = e.1 ∧ vertexSet G y = e.2}

/-- Actual copied color relation, with the original colors retained. -/
noncomputable def copiedColors {Color : Type v}
    (G : Set (SmallBits κ ((V × K) × Xi))) (color : V → Color) :
    Set (Set (Set Xi) × Color) :=
  {e | ∃ x, vertexSet G x = e.1 ∧ color x = e.2}

theorem copiedVertices_transport (G : Set (SmallBits κ ((V × K) × Xi)))
    (hG : DirectedFamily G) (g : Equiv.Perm V) (σ : V → Equiv.Perm K) :
    copiedVertices (transport (FiberPermutations.bitPerm g σ) G) = copiedVertices G := by
  ext r
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := g.surjective x
    exact ⟨y, (vertexSet_transport G hG g σ y).symm.trans hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨g x, (vertexSet_transport G hG g σ x).trans hx⟩

theorem copiedEdges_transport (G : Set (SmallBits κ ((V × K) × Xi)))
    (hG : DirectedFamily G) (g : Equiv.Perm V) (σ : V → Equiv.Perm K)
    (adj : V → V → Prop) (hadj : ∀ x y, adj (g x) (g y) ↔ adj x y) :
    copiedEdges (transport (FiberPermutations.bitPerm g σ) G) adj = copiedEdges G adj := by
  ext e
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    obtain ⟨a, rfl⟩ := g.surjective x
    obtain ⟨b, rfl⟩ := g.surjective y
    exact ⟨a, b, (hadj a b).mp hxy,
      (vertexSet_transport G hG g σ a).symm.trans hx,
      (vertexSet_transport G hG g σ b).symm.trans hy⟩
  · rintro ⟨x, y, hxy, hx, hy⟩
    exact ⟨g x, g y, (hadj x y).mpr hxy,
      (vertexSet_transport G hG g σ x).trans hx,
      (vertexSet_transport G hG g σ y).trans hy⟩

theorem copiedColors_transport {Color : Type v}
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : DirectedFamily G)
    (g : Equiv.Perm V) (σ : V → Equiv.Perm K) (color : V → Color)
    (hcolor : ∀ x, color (g x) = color x) :
    copiedColors (transport (FiberPermutations.bitPerm g σ) G) color = copiedColors G color := by
  ext e
  constructor
  · rintro ⟨x, hx, hc⟩
    obtain ⟨a, rfl⟩ := g.surjective x
    exact ⟨a, (vertexSet_transport G hG g σ a).symm.trans hx, (hcolor a).symm.trans hc⟩
  · rintro ⟨x, hx, hc⟩
    exact ⟨g x, (vertexSet_transport G hG g σ x).trans hx, (hcolor x).trans hc⟩

/-- The copied graph's actual typed triple code. Its conversion to an
internal set-model tuple code remains a separate interpretation step. -/
noncomputable def graphCode {Color : Type v}
    (G : Set (SmallBits κ ((V × K) × Xi))) (color : V → Color) (adj : V → V → Prop) :=
  (copiedVertices G, copiedEdges G adj, copiedColors G color)

/-- The complete copied graph code is fixed between the two family worlds.
The graph automorphism and fiber permutations are actual maps. -/
theorem graphCode_transport {Color : Type v}
    (G : Set (SmallBits κ ((V × K) × Xi))) (hG : DirectedFamily G)
    (color : V → Color) (adj : V → V → Prop)
    (g : ColoredGraph.Automorphism color adj) (σ : V → Equiv.Perm K) :
    graphCode (transport (FiberPermutations.bitPerm g.toEquiv σ) G) color adj =
      graphCode G color adj := by
  unfold graphCode
  rw [copiedVertices_transport G hG g.toEquiv σ,
    copiedEdges_transport G hG g.toEquiv σ adj g.adj_iff,
    copiedColors_transport G hG g.toEquiv σ color g.color_eq]

end GenericCopy
end Boffa
