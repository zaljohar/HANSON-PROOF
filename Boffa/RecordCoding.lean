import Boffa.GraphCombinatorics

/-!
# Abstract record-coding argument (§2 of boffa-zfc.pdf)

This isolates the purely logical part of the coding of finitely-supported
subsets. The full graph orbit-extension lemma, rank bound on records,
existence of vertices of color `(tail u, H)`, and Lemma 2 are NOT proved here.
No axioms are declared; every hypothesis appears in the theorem statement.
-/

namespace Boffa

universe u v w
variable {X : Type u} {B : Type v} {R : Type w}

/-- Given a record map and a subset, collect all records realized in the subset. -/
def recordSet (record : X → B → R) (b : B) (Y : Set X) : Set R :=
  {r | ∃ x : X, x ∈ Y ∧ record x b = r}

/-- Constancy on record classes is sufficient to code a subset by a set of
records. This is the formal core of the `H`-construction in the manuscript. -/
theorem mem_recordSet_iff
    (record : X → B → R) (b : B) (Y : Set X)
    (hconstant : ∀ x y : X, record x b = record y b →
      (x ∈ Y ↔ y ∈ Y)) (x : X) :
    record x b ∈ recordSet record b Y ↔ x ∈ Y := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact (hconstant y x hyx).mp hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- An exact set-of-records representation of a record-invariant subset. -/
theorem exists_record_code
    (record : X → B → R) (b : B) (Y : Set X)
    (hconstant : ∀ x y : X, record x b = record y b →
      (x ∈ Y ↔ y ∈ Y)) :
    ∃ H : Set R, ∀ x : X, (x ∈ Y ↔ record x b ∈ H) := by
  refine ⟨recordSet record b Y, ?_⟩
  intro x
  exact (mem_recordSet_iff record b Y hconstant x).symm

/-- A general orbit-to-record reduction. `extend` is the missing graph
back-and-forth result: matching records supplies an automorphism fixing the
support and taking one input to the other. -/
theorem record_constancy_of_orbit_extension
    {Aut : Type*} (act : Aut → X → X) (fixes : Aut → B → Prop)
    (record : X → B → R) (b : B) (Y : Set X)
    (hinvariant : ∀ g : Aut, fixes g b → ∀ x : X,
      (x ∈ Y ↔ act g x ∈ Y))
    (extend : ∀ x y : X, record x b = record y b →
      ∃ g : Aut, fixes g b ∧ act g x = y) :
    ∀ x y : X, record x b = record y b →
      (x ∈ Y ↔ y ∈ Y) := by
  intro x y hxy
  obtain ⟨g, hfix, hact⟩ := extend x y hxy
  simpa [hact] using hinvariant g hfix x

/-- Combining graph orbit-extension and support invariance yields a code set. -/
theorem record_code_of_orbit_extension
    {Aut : Type*} (act : Aut → X → X) (fixes : Aut → B → Prop)
    (record : X → B → R) (b : B) (Y : Set X)
    (hinvariant : ∀ g : Aut, fixes g b → ∀ x : X,
      (x ∈ Y ↔ act g x ∈ Y))
    (extend : ∀ x y : X, record x b = record y b →
      ∃ g : Aut, fixes g b ∧ act g x = y) :
    ∃ H : Set R, ∀ x : X, (x ∈ Y ↔ record x b ∈ H) := by
  exact exists_record_code record b Y
    (record_constancy_of_orbit_extension act fixes record b Y hinvariant extend)

/-- The conditional representation theorem needed to turn abstract record
codes into an actual surjective decoder. No graph existence is asserted. -/
theorem surjective_decoder_of_codes
    {Code : Type*} (decode : Code → Set X)
    (hcodes : ∀ Y : Set X, ∃ c : Code, decode c = Y) :
    Function.Surjective decode := by
  intro Y
  exact hcodes Y

end Boffa
