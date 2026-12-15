import Boffa.InternalFiniteSequences
import Boffa.InternalGraphReadout
import Boffa.InternalRelationOperations

/-!
# Actual finite first-coordinate tuples for row-index tables

A fixed formula applies the total first projection to each value of an
actual function graph into I × K. Separation in the actual product of its
domain with I constructs one actual function on that same domain. Exact
edge and range equations recover every first coordinate, including all
positions of a nonstandard internally finite input tuple.

The fixing equivalence concerns only these first coordinates. It does not
claim that they stabilize a represented set or supply an automorphism.
No internal Choice or external enumeration of the tuple is used.
-/

namespace Boffa.InternalRowIndexFootprint

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOmega InternalFiniteSequences InternalGraphReadout

universe u
variable {M : Type u} {E : M → M → Prop}

def FirstCoordinate (E : M → M → Prop) (b a x : M) : Prop :=
  ∃ key : M, Rel E b a key ∧ Projection E false key x

/-- Slots `[position,coordinate,table]`; binding the key gives
`[key,position,coordinate,table]`. -/
def firstCoordinateFormula : Formula 3 :=
  ((relAt 3 1 0).and (projectionAt false 0 2)).exists_

@[simp] theorem realize_firstCoordinateFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E firstCoordinateFormula env ↔
      FirstCoordinate E (env 2) (env 0) (env 1) := by
  simp only [firstCoordinateFormula, realize_exists, realize_and,
    realize_relAt, realize_projectionAt, FirstCoordinate]
  rfl

theorem firstCoordinate_unique (hZF : ZFModel E) {b a x y : M}
    (hb : IsFunctional E b) (hx : FirstCoordinate E b a x)
    (hy : FirstCoordinate E b a y) : x = y := by
  obtain ⟨key, hakey, hx⟩ := hx
  obtain ⟨key', hakey', hy⟩ := hy
  have heq := hb a key' key hakey' hakey
  subst key'
  exact projection_unique hZF hx hy

/-- Typed input values are actual ordered pairs, so the total projection's
invalid-input fallback is never used on an input edge. -/
theorem firstCoordinate_iff (hZF : ZFModel E) {b n I K : M}
    (hb : IsRelation E b n (product hZF I K)) (a x : M) :
    FirstCoordinate E b a x ↔ ∃ i : M, Rel E b a (orderedPair hZF x i) := by
  constructor
  · rintro ⟨key, hakey, hproj⟩
    have hkey := (rel_typed hZF hb hakey).2
    obtain ⟨y, _, i, _, hkeyEq⟩ := (mem_product hZF key I K).mp hkey
    have hxy : x = y := projection_unique hZF hproj
      (Or.inl ⟨y, i, (isOrderedPair_iff hZF key y i).mpr hkeyEq, rfl⟩)
    exact ⟨i, hxy.symm ▸ hkeyEq ▸ hakey⟩
  · rintro ⟨i, haxi⟩
    exact ⟨orderedPair hZF x i, haxi,
      Or.inl ⟨x, i, (isOrderedPair_iff hZF _ x i).mpr rfl, rfl⟩⟩

theorem firstCoordinate_typed (hZF : ZFModel E) {b n I K a x : M}
    (hb : IsRelation E b n (product hZF I K)) (hx : FirstCoordinate E b a x) :
    E a n ∧ E x I := by
  obtain ⟨key, hakey, hproj⟩ := hx
  have htyped := rel_typed hZF hb hakey
  obtain ⟨y, hy, i, _, hkeyEq⟩ := (mem_product hZF key I K).mp htyped.2
  have hxy : x = y := projection_unique hZF hproj
    (Or.inl ⟨y, i, (isOrderedPair_iff hZF key y i).mpr hkeyEq, rfl⟩)
  exact ⟨htyped.1, hxy.symm ▸ hy⟩

/-- An actual graph, constructed by fixed-formula Separation in n × I. -/
noncomputable def footprint (hZF : ZFModel E) (b n I : M) : M :=
  graph hZF firstCoordinateFormula (fun _ : Fin 1 => b) n I

theorem footprint_function (hZF : ZFModel E) {b n I K : M}
    (hb : IsFunction E b n (product hZF I K)) :
    IsFunction E (footprint hZF b n I) n I := by
  apply graph_function hZF firstCoordinateFormula (fun _ : Fin 1 => b) n I
  · intro a x y _ _ _ hx hy
    exact firstCoordinate_unique hZF hb.1.2
      ((realize_firstCoordinateFormula E _).mp hx)
      ((realize_firstCoordinateFormula E _).mp hy)
  · intro a ha
    obtain ⟨key, hakey⟩ := hb.2 a ha
    have hx : FirstCoordinate E b a (project hZF false key) :=
      ⟨key, hakey, project_spec hZF false key⟩
    exact ⟨project hZF false key, (firstCoordinate_typed hZF hb.1.1 hx).2,
      (realize_firstCoordinateFormula E _).mpr hx⟩

/-- Every first coordinate occurs at its original actual input position. -/
theorem rel_footprint (hZF : ZFModel E) {b n I K : M}
    (hb : IsFunction E b n (product hZF I K)) (a x : M) :
    Rel E (footprint hZF b n I) a x ↔
      ∃ i : M, Rel E b a (orderedPair hZF x i) := by
  rw [footprint, rel_graph, realize_firstCoordinateFormula]
  change (E a n ∧ E x I ∧ FirstCoordinate E b a x) ↔ _
  constructor
  · exact fun h => (firstCoordinate_iff hZF hb.1.1 a x).mp h.2.2
  · intro h
    have hx := (firstCoordinate_iff hZF hb.1.1 a x).mpr h
    have ht := firstCoordinate_typed hZF hb.1.1 hx
    exact ⟨ht.1, ht.2, hx⟩

theorem footprint_finiteSequence (hZF : ZFModel E) {b n I K : M}
    (hn : IsNatural E n) (hb : IsFunction E b n (product hZF I K)) :
    IsFiniteSequence E (footprint hZF b n I) I :=
  ⟨n, hn, footprint_function hZF hb⟩

theorem footprint_range_iff (hZF : ZFModel E) {b n I K : M}
    (hb : IsFunction E b n (product hZF I K)) (x : M) :
    (∃ a : M, Rel E (footprint hZF b n I) a x) ↔
      ∃ a i : M, Rel E b a (orderedPair hZF x i) := by
  constructor
  · rintro ⟨a, hax⟩
    obtain ⟨i, haxi⟩ := (rel_footprint hZF hb a x).mp hax
    exact ⟨a, i, haxi⟩
  · rintro ⟨a, i, haxi⟩
    exact ⟨a, (rel_footprint hZF hb a x).mpr ⟨i, haxi⟩⟩

/-- A supplied internally finite row-index tuple has an actual finite
vertex tuple with the exact same-position and range equations. -/
theorem exists_footprint (hZF : ZFModel E) {b I K : M}
    (hb : IsFiniteSequence E b (product hZF I K)) :
    ∃ c : M, IsFiniteSequence E c I ∧
      (∀ a x : M, Rel E c a x ↔ ∃ i : M, Rel E b a (orderedPair hZF x i)) ∧
      ∀ x : M, (∃ a : M, Rel E c a x) ↔
        ∃ a i : M, Rel E b a (orderedPair hZF x i) := by
  obtain ⟨n, hn, hb⟩ := hb
  exact ⟨footprint hZF b n I, footprint_finiteSequence hZF hn hb,
    rel_footprint hZF hb, footprint_range_iff hZF hb⟩

/-- Fixing the extracted tuple is exactly fixing every first coordinate
appearing in the input table. No action on represented sets is asserted. -/
theorem fixes_firstCoordinates_iff (hZF : ZFModel E) {b c : M}
    (hrel : ∀ a x : M, Rel E c a x ↔ ∃ i : M, Rel E b a (orderedPair hZF x i))
    (g : M) :
    (∀ a x : M, Rel E c a x → Rel E g x x) ↔
      ∀ a x i : M, Rel E b a (orderedPair hZF x i) → Rel E g x x := by
  constructor
  · intro h a x i haxi
    exact h a x ((hrel a x).mpr ⟨i, haxi⟩)
  · intro h a x hax
    obtain ⟨i, haxi⟩ := (hrel a x).mp hax
    exact h a x i haxi

theorem fixes_footprint_iff (hZF : ZFModel E) {b n I K : M}
    (hb : IsFunction E b n (product hZF I K)) (g : M) :
    (∀ a x : M, Rel E (footprint hZF b n I) a x → Rel E g x x) ↔
      ∀ a x i : M, Rel E b a (orderedPair hZF x i) → Rel E g x x :=
  fixes_firstCoordinates_iff hZF (rel_footprint hZF hb) g

end Boffa.InternalRowIndexFootprint
