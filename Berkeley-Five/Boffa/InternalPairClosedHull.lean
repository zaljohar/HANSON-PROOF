import Boffa.InternalPairRunOrder

/-!
# Pair-closed supersets and actual square injections

The actual range of the finite inflation iteration is collected by
Replacement. Its union contains the initial set and is closed under
internal Kuratowski pairing. Starting with A union omega supplies an
infinite pair-closed hull of any given ground set, from ZF alone.
-/

namespace Boffa.InternalPairClosedHull

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalOmega InternalUnboundedFunctions InternalCardinals
  InternalCardinalProducts InternalPairHull InternalPairRunOrder

universe u
variable {M : Type u} {E : M → M → Prop}

def PairClosed (E : M → M → Prop) (T : M) : Prop :=
  ∀ x y : M, E x T → E y T → ∃ z : M, IsOrderedPair E z x y ∧ E z T

def pairClosedFormula : Formula 1 :=
  .all (.all ((Formula.member 1 2).implies ((Formula.member 0 2).implies
    (((orderedPairAt 0 2 1).and (Formula.member 0 3)).exists_))))

@[simp] theorem realize_pairClosedFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E pairClosedFormula env ↔ PairClosed E (env 0) := by
  simp only [pairClosedFormula, Realize, realize_exists, realize_and,
    realize_orderedPairAt, PairClosed]
  rfl

theorem pairClosed_iff (hZF : ZFModel E) (T : M) :
    PairClosed E T ↔ ∀ x y : M, E x T → E y T → E (orderedPair hZF x y) T := by
  constructor
  · intro h x y hx hy
    obtain ⟨z, hz, hzt⟩ := h x y hx hy
    exact (isOrderedPair_iff hZF z x y).mp hz ▸ hzt
  · intro h x y hx hy
    exact ⟨orderedPair hZF x y, (isOrderedPair_iff hZF _ x y).mpr rfl, h x y hx hy⟩

theorem pairClosed_square (hZF : ZFModel E) {T : M} (hT : PairClosed E T) :
    SquareInjects E T := by
  apply (squareInjects_iff hZF T).mpr
  apply injects_of_subset hZF
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := (mem_product hZF z T T).mp hz
  exact (pairClosed_iff hZF T).mp hT x y hx hy

theorem nth_monotone (hZF : ZFModel E) {A n m x y : M}
    (hn : E n (omega hZF)) (hm : E m (omega hZF))
    (hnm : E n m) (hx : Nth E n x A (empty hZF))
    (hy : Nth E m y A (empty hZF)) : Subset E x y := by
  obtain ⟨f, hf, hnx⟩ := hx
  obtain ⟨g, hg, hmy⟩ := hy
  have hg' := (run_iff hZF g m A).mp hg
  obtain ⟨a, hna⟩ := hg'.1.2.2 n ((mem_succ hZF n m).mpr (Or.inl hnm))
  have hxa := runs_agree hZF hn hm hf hg n hn x a hnx hna
  subst a
  exact run_monotone hZF hm hg hnm hna hmy

theorem iteration_union_pairClosed (hZF : ZFModel E) {A R : M}
    (hR : ∀ y : M, E y R ↔
      ∃ n : M, E n (omega hZF) ∧ Nth E n y A (empty hZF)) :
    PairClosed E (union hZF R) := by
  apply (pairClosed_iff hZF _).mpr
  intro x y hx hy
  obtain ⟨X, hXR, hxX⟩ := (mem_union hZF x R).mp hx
  obtain ⟨Y, hYR, hyY⟩ := (mem_union hZF y R).mp hy
  obtain ⟨n, hn, hX⟩ := (hR X).mp hXR
  obtain ⟨m, hm, hY⟩ := (hR Y).mp hYR
  have hsame : ∃ k Z : M, E k (omega hZF) ∧ Nth E k Z A (empty hZF) ∧
      E x Z ∧ E y Z := by
    rcases (omega_isOrdinal hZF).2.2 n hn m hm with hnm | hnm | hmn
    · exact ⟨m, Y, hm, hY, nth_monotone hZF hn hm hnm hX hY x hxX, hyY⟩
    · subst m
      have hXY := nth_unique hZF hn hX hY
      exact ⟨n, Y, hn, hY, hXY ▸ hxX, hyY⟩
    · exact ⟨n, X, hn, hX, hxX, nth_monotone hZF hm hn hmn hY hX y hyY⟩
  obtain ⟨k, Z, hk, hZ, hxZ, hyZ⟩ := hsame
  apply (mem_union hZF _ R).mpr
  exact ⟨inflate hZF Z, (hR _).mpr
    ⟨succ hZF k, succ_mem_omega hZF hk, nth_successor hZF hk hZ⟩,
    inflation_contains_pair hZF (isInflation_inflate hZF Z) hxZ hyZ⟩

/-- The hull exists from ZF alone, contains both the supplied set and
actual omega, and is closed under actual internal ordered pairs. -/
theorem exists_pairClosed_hull (hZF : ZFModel E) (A : M) :
    ∃ T : M, Subset E A T ∧ Subset E (omega hZF) T ∧ PairClosed E T := by
  let B := binaryUnion hZF A (omega hZF)
  obtain ⟨R, hR⟩ := exists_iteration_range hZF B
  have hBR : E B R := (hR B).mpr ⟨empty hZF, empty_mem_omega hZF, nth_zero hZF B⟩
  have hBT := subset_union_of_mem hZF hBR
  refine ⟨union hZF R, ?_, ?_, iteration_union_pairClosed hZF hR⟩
  · intro x hx
    exact hBT x ((mem_binaryUnion hZF x A (omega hZF)).mpr (Or.inl hx))
  · intro x hx
    exact hBT x ((mem_binaryUnion hZF x A (omega hZF)).mpr (Or.inr hx))

theorem exists_square_injective_bound (hZF : ZFModel E) (A : M) :
    ∃ T : M, Subset E A T ∧ Subset E (omega hZF) T ∧ SquareInjects E T := by
  obtain ⟨T, hAT, hωT, hT⟩ := exists_pairClosed_hull hZF A
  exact ⟨T, hAT, hωT, pairClosed_square hZF hT⟩

end Boffa.InternalPairClosedHull
