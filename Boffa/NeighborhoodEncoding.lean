import Boffa.FiniteSupport

/-!
# Graph neighborhood encoding (manuscript §2)

The paper encodes a finite tuple of vertices by tagged copies of its
neighborhoods in `U_u`.  This file proves the injectivity argument for every
fixed tuple length, assuming that distinct vertices have different
neighborhoods in the allowed input set.

The existence and homogeneity of the particular graph are NOT proved here.
The ambient abstract vertex/input types should later be instantiated by
vertices in `U_(tail u)` and `U_u`, respectively.
-/

namespace Boffa

universe u v
variable {X : Type u} {V : Type v}

/-- The neighborhood of `v` among the eligible input vertices. -/
def neighborhood (adj : X → V → Prop) (v : V) : Set X :=
  {x | adj x v}

/-- Fixed-length version of the manuscript's neighborhood-tuple code:
index `i` serves the same purpose as its repeated-tuple length `i+1`. -/
def encodeNeighborhoodTuple (adj : X → V → Prop) {n : ℕ}
    (tuple : Fin n → V) : Set (Fin n × X) :=
  {ix | adj ix.2 (tuple ix.1)}

/-- The entire neighborhood at a fixed coordinate can be recovered by
membership in the tuple encoding. -/
theorem neighborhood_mem_encode_iff (adj : X → V → Prop)
    {n : ℕ} (tuple : Fin n → V) (i : Fin n) (x : X) :
    (i, x) ∈ encodeNeighborhoodTuple adj tuple ↔
      x ∈ neighborhood adj (tuple i) := by
  rfl

/-- Distinct neighborhoods imply that each fixed-arity code is injective.
This is the actual proof step behind injectivity of `E` in §2. -/
theorem encodeNeighborhoodTuple_injective
    (adj : X → V → Prop)
    (hseparate : Function.Injective (neighborhood adj))
    (n : ℕ) :
    Function.Injective (encodeNeighborhoodTuple adj (n := n)) := by
  intro a b hab
  funext i
  apply hseparate
  apply Set.ext
  intro x
  have hax : (i, x) ∈ encodeNeighborhoodTuple adj a ↔
      (i, x) ∈ encodeNeighborhoodTuple adj b := by
    rw [hab]
  exact (neighborhood_mem_encode_iff adj a i x).symm.trans
    (hax.trans (neighborhood_mem_encode_iff adj b i x))

/-- A separation property stated pointwise, without using set equality. -/
def NeighborhoodSeparating (adj : X → V → Prop) : Prop :=
  ∀ v w : V, v ≠ w → ∃ x : X, adj x v ≠ adj x w

/-- Pointwise separation implies neighborhood-map injectivity. -/
theorem neighborhood_injective_of_separating
    (adj : X → V → Prop)
    (hsep : NeighborhoodSeparating adj) :
    Function.Injective (neighborhood adj) := by
  intro v w heq
  by_contra hne
  obtain ⟨x, hx⟩ := hsep v w hne
  have hmem : x ∈ neighborhood adj v ↔ x ∈ neighborhood adj w := by
    rw [heq]
  exact hx (propext hmem)

/-- A graph with the manuscript's distinguishing-neighbor property
has injective fixed-arity neighborhood codes. -/
theorem encodeNeighborhoodTuple_injective_of_separating
    (adj : X → V → Prop) (hsep : NeighborhoodSeparating adj) (n : ℕ) :
    Function.Injective (encodeNeighborhoodTuple adj (n := n)) := by
  exact encodeNeighborhoodTuple_injective adj
    (neighborhood_injective_of_separating adj hsep) n

end Boffa
