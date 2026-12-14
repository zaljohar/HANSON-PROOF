import Boffa.NeighborhoodEncoding
import Mathlib.Data.List.Basic

/-!
# The variable-length neighborhood code from manuscript Section 2

For an input list `b`, the code contains `List.replicate (i + 1) x` precisely
when `x` neighbors the vertex in position `i` of `b`. Thus the codomain is the
single type `Set (List X)`, for lists of every length, including the empty list.

We prove the original encoding is injective under two explicit graph properties:
every encoded vertex has a neighbor among `X`, and distinct encoded vertices
have different neighborhoods among `X`. These graph properties are hypotheses;
the existence and homogeneity of the manuscript's staged graph remain separate.

These are combinatorial theorems in Lean's metatheory. They do not identify
Lean lists with internally finite tuples in an arbitrary nonstandard ZF model.
-/

namespace Boffa

universe u v
variable {X : Type u} {V : Type v}

/-- Neighborhoods with an explicit natural-number position tag. -/
def taggedNeighborhoods (adj : X → V → Prop) (b : List V) : Set (ℕ × X) :=
  {ix | ∃ vertex, b[ix.1]? = some vertex ∧ adj ix.2 vertex}

/-- Turn a position tag into the nonempty constant tuple used in the paper. -/
def repeatedTupleTag (ix : ℕ × X) : List X :=
  List.replicate (ix.1 + 1) ix.2

/-- Length recovers the position and the head recovers the input vertex. -/
theorem repeatedTupleTag_injective :
    Function.Injective (repeatedTupleTag : ℕ × X → List X) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hlen : i + 1 = j + 1 := by
    simpa [repeatedTupleTag] using congrArg List.length h
  have hij : i = j := Nat.add_right_cancel hlen
  have hxy : x = y := by
    have hhead := congrArg List.head? h
    simpa [repeatedTupleTag, List.replicate_succ] using hhead
  exact Prod.ext hij hxy

/-- The literal variable-arity code `E` in the manuscript. -/
def encodeNeighborhoodList (adj : X → V → Prop) (b : List V) : Set (List X) :=
  directImage repeatedTupleTag (taggedNeighborhoods adj b)

/-- Membership in a repeated tuple reads the corresponding neighborhood. -/
theorem mem_encodeNeighborhoodList_replicate_iff
    (adj : X → V → Prop) (b : List V) (i : ℕ) (x : X) :
    List.replicate (i + 1) x ∈ encodeNeighborhoodList adj b ↔
      ∃ vertex, b[i]? = some vertex ∧ adj x vertex := by
  constructor
  · rintro ⟨ix, hix, heq⟩
    have htag : ix = (i, x) := repeatedTupleTag_injective heq
    subst ix
    exact hix
  · intro hx
    exact ⟨(i, x), hx, rfl⟩

/-- Explicit form matching the paper's set-builder description. -/
theorem mem_encodeNeighborhoodList_iff
    (adj : X → V → Prop) (b : List V) (xs : List X) :
    xs ∈ encodeNeighborhoodList adj b ↔
      ∃ i vertex x, b[i]? = some vertex ∧ adj x vertex ∧
        List.replicate (i + 1) x = xs := by
  constructor
  · rintro ⟨⟨i, x⟩, ⟨vertex, hi, hx⟩, heq⟩
    exact ⟨i, vertex, x, hi, hx, heq⟩
  · rintro ⟨i, vertex, x, hi, hx, heq⟩
    exact ⟨(i, x), ⟨vertex, hi, hx⟩, heq⟩

/-- The empty tuple has empty code. -/
@[simp] theorem encodeNeighborhoodList_nil (adj : X → V → Prop) :
    encodeNeighborhoodList adj ([] : List V) = ∅ := by
  apply Set.ext
  intro xs
  simp [encodeNeighborhoodList, directImage, taggedNeighborhoods]

/-- Every position below the list length is present in the tagged code.
Nonempty neighborhoods are necessary here: an invisible final position would
otherwise make the length unrecoverable. -/
theorem exists_taggedNeighborhood_iff
    (adj : X → V → Prop) (hne : ∀ vertex, ∃ x, adj x vertex)
    (b : List V) (i : ℕ) :
    (∃ x, (i, x) ∈ taggedNeighborhoods adj b) ↔ i < b.length := by
  induction b generalizing i with
  | nil => simp [taggedNeighborhoods]
  | cons vertex b ih =>
      cases i with
      | zero =>
          simpa [taggedNeighborhoods] using hne vertex
      | succ i =>
          simpa [taggedNeighborhoods] using ih i

/-- Equal tagged codes recover the lengths even before using separation. -/
theorem length_eq_of_taggedNeighborhoods_eq
    (adj : X → V → Prop) (hne : ∀ vertex, ∃ x, adj x vertex)
    {a b : List V} (hab : taggedNeighborhoods adj a = taggedNeighborhoods adj b) :
    a.length = b.length := by
  have hbounds : ∀ i, i < a.length ↔ i < b.length := by
    intro i
    have hslice : (∃ x, (i, x) ∈ taggedNeighborhoods adj a) ↔
        (∃ x, (i, x) ∈ taggedNeighborhoods adj b) := by
      rw [hab]
    exact (exists_taggedNeighborhood_iff adj hne a i).symm.trans
      (hslice.trans (exists_taggedNeighborhood_iff adj hne b i))
  have ha := hbounds a.length
  have hb := hbounds b.length
  omega

/-- The natural-number tags distinguish lists of different lengths, and the
neighborhoods distinguish their vertex entries. -/
theorem taggedNeighborhoods_injective
    (adj : X → V → Prop) (hne : ∀ vertex, ∃ x, adj x vertex)
    (hsep : Function.Injective (neighborhood adj)) :
    Function.Injective (taggedNeighborhoods adj) := by
  intro a
  induction a with
  | nil =>
      intro b hab
      cases b with
      | nil => rfl
      | cons vertex b =>
          have hlen := length_eq_of_taggedNeighborhoods_eq adj hne hab
          simp at hlen
  | cons vertex a ih =>
      intro b hab
      cases b with
      | nil =>
          have hlen := length_eq_of_taggedNeighborhoods_eq adj hne hab
          simp at hlen
      | cons other b =>
          have hhead : vertex = other := by
            apply hsep
            apply Set.ext
            intro x
            have hm : (0, x) ∈ taggedNeighborhoods adj (vertex :: a) ↔
                (0, x) ∈ taggedNeighborhoods adj (other :: b) := by
              rw [hab]
            simpa [taggedNeighborhoods, neighborhood] using hm
          have htail : taggedNeighborhoods adj a = taggedNeighborhoods adj b := by
            apply Set.ext
            rintro ⟨i, x⟩
            have hm : (i + 1, x) ∈ taggedNeighborhoods adj (vertex :: a) ↔
                (i + 1, x) ∈ taggedNeighborhoods adj (other :: b) := by
              rw [hab]
            simpa [taggedNeighborhoods] using hm
          exact congrArg₂ List.cons hhead (ih htail)

/-- Literal repeated-tuple encoding is injective on all finite list lengths. -/
theorem encodeNeighborhoodList_injective
    (adj : X → V → Prop) (hne : ∀ vertex, ∃ x, adj x vertex)
    (hsep : Function.Injective (neighborhood adj)) :
    Function.Injective (encodeNeighborhoodList adj) := by
  intro a b hab
  apply taggedNeighborhoods_injective adj hne hsep
  exact directImage_injective repeatedTupleTag_injective hab

/-- Recover the list length from equality of literal repeated-tuple codes. -/
theorem length_eq_of_encodeNeighborhoodList_eq
    (adj : X → V → Prop) (hne : ∀ vertex, ∃ x, adj x vertex)
    {a b : List V} (hab : encodeNeighborhoodList adj a = encodeNeighborhoodList adj b) :
    a.length = b.length := by
  apply length_eq_of_taggedNeighborhoods_eq adj hne
  exact directImage_injective repeatedTupleTag_injective hab

/-- Version using the pointwise distinguishing-neighbor property. -/
theorem encodeNeighborhoodList_injective_of_separating
    (adj : X → V → Prop) (hne : ∀ vertex, ∃ x, adj x vertex)
    (hsep : NeighborhoodSeparating adj) :
    Function.Injective (encodeNeighborhoodList adj) := by
  exact encodeNeighborhoodList_injective adj hne
    (neighborhood_injective_of_separating adj hsep)

end Boffa
