import Boffa.Elementary

/-!
# Unproved obligations from `boffa-zfc.pdf`

These are specification *definitions*, not axioms and not theorems.  They expose
exactly which mathematics would have to be supplied by a first-order ZF
formalization.  No proof of the paper's main equiconsistency result is claimed.
-/

namespace Boffa

/-- The graph-theoretic compatibility relation on increasing sequences. -/
def Compatible (u v : ℕ → ℕ) : Prop :=
  pointwiseLE u (tail v) ∧ pointwiseLE v (tail u)

/-- A convenient description of color indices below `u`. -/
def Below (u : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {v | StrictSequence v ∧ pointwiseLE v u}

/-- The inclusion of color-index sets required in Section 2. -/
theorem below_subset_tail (u : ℕ → ℕ) (hu : StrictSequence u) :
    Below u ⊆ Below (tail u) := by
  intro v hv
  refine ⟨hv.1, ?_⟩
  intro n
  exact (hv.2 n).trans (le_tail u hu n)

/-- Mathematical data of an injection into a powerset and a surjection onto it.
In the manuscript these maps arise from graph coding and Lemma 2.
Their existence is NOT established here. -/
structure CodingMaps (α β : Type*) where
  encode : α → Set β
  encode_injective : Function.Injective encode
  decode : α → Set β
  decode_surjective : Function.Surjective decode

/-- From the two maps, obtain injections between the *powersets*.
This is the exact elementary premise for Cantor--Bernstein on page 4. -/
theorem codingMaps_powerset_injections (c : CodingMaps α β) :
    (∃ f : Set α → Set (Set β), Function.Injective f) ∧
    (∃ g : Set (Set β) → Set α, Function.Injective g) := by
  exact ⟨forward_powerset_injection c.encode c.encode_injective,
    backward_powerset_injection c.decode c.decode_surjective⟩

/-- Abstract finite-support predicate for graph automorphisms.
Proving this for the forcing/L(A) construction is the paper's Lemma 2. -/
def HasFiniteSupport {V : Type*} (G : Set (V → V))
    (action : (V → V) → Set V → Set V) (Y : Set V) : Prop :=
  ∃ support : Finset V, ∀ g, g ∈ G →
    (∀ x ∈ support, g x = x) → action g Y = Y

end Boffa
