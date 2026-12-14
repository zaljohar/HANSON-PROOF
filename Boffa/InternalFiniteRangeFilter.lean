import Boffa.InternalFiniteRangeUnion

/-!
# Exact membership filtering of actual internally finite sequences

Filtering an actual finite graph c by membership in an actual set V gives
an actual finite sequence over V whose range is exactly range(c) ∩ V.
The construction uses a fixed-formula internal omega induction: retain the
current output when c(k) is outside V, and append c(k) at the current output
length when it belongs to V.

The theorem needs only ZF and the displayed actual finite input graph.
There is no arbitrary-predicate induction, internal Choice, assumption of
external standardness, or dependency on a conditional model interface.
-/

namespace Boffa.InternalFiniteRangeFilter

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalFunctionRestrictions InternalRelationOperations
  InternalUnboundedFunctions InternalOrdinals InternalOmega InternalFiniteSequences
  InternalFiniteRangeUnion

universe u
variable {M : Type u} {E : M → M → Prop}

/-- An actual finite sequence enumerating exactly the accepted first k values. -/
def FilteredPrefix (E : M → M → Prop) (V c k : M) : Prop :=
  ∃ h : M, IsFiniteSequence E h V ∧
    ∀ x : M, InRange E h x ↔ PrefixRange E c k x ∧ E x V

/-- Slots `[V,c,k]`; the range equation has context `[x,h,V,c,k]`. -/
def filteredPrefixFormula : Formula 3 :=
  ((finiteSequenceFormula.rename (binaryVars 0 1)).and
    (.all ((inRangeAt 1 0).iff
      ((prefixRangeAt 3 4 0).and (Formula.member 0 2))))).exists_

@[simp] theorem realize_filteredPrefixFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E filteredPrefixFormula env ↔
      FilteredPrefix E (env 0) (env 1) (env 2) := by
  simp only [filteredPrefixFormula, realize_exists, realize_and,
    realize_rename, realize_finiteSequenceFormula, Realize, realize_iff,
    realize_inRangeAt, realize_prefixRangeAt, FilteredPrefix]
  rfl

def filteredPrefixAt {n : ℕ} (V c k : Fin n) : Formula n :=
  filteredPrefixFormula.rename (ternaryVars V c k)

@[simp] theorem realize_filteredPrefixAt (E : M → M → Prop) {n : ℕ}
    (V c k : Fin n) (env : Fin n → M) :
    Realize E (filteredPrefixAt V c k) env ↔
      FilteredPrefix E (env V) (env c) (env k) := by
  simp only [filteredPrefixAt, realize_rename, realize_filteredPrefixFormula]
  rfl

/-- Fixed induction slots `[k,V,c,m]`. -/
def boundedFilteringFormula : Formula 4 :=
  (subsetFormula.rename (binaryVars 0 3)).implies (filteredPrefixAt 1 2 0)

@[simp] theorem realize_boundedFilteringFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E boundedFilteringFormula env ↔
      (Subset E (env 0) (env 3) → FilteredPrefix E (env 1) (env 2) (env 0)) := by
  simp only [boundedFilteringFormula, Realize, realize_rename,
    realize_subsetFormula, realize_filteredPrefixAt]
  rfl

theorem filteredPrefix_zero (hZF : ZFModel E) (V c : M) :
    FilteredPrefix E V c (empty hZF) := by
  refine ⟨empty hZF, finiteSequence_empty hZF V, ?_⟩
  intro x
  constructor
  · rintro ⟨i, hix⟩
    exact False.elim (not_rel_empty hZF i x hix)
  · rintro ⟨⟨i, hi, _⟩, _⟩
    exact False.elim (mem_empty hZF i hi)

theorem filteredPrefix_successor (hZF : ZFModel E) {V c k m : M}
    (hc : IsFunctionOn E c m) (hkm : E k m)
    (hk : FilteredPrefix E V c k) : FilteredPrefix E V c (succ hZF k) := by
  classical
  obtain ⟨h, ⟨d, hd, hh⟩, hrange⟩ := hk
  obtain ⟨y, hky⟩ := hc.2.2 k hkm
  by_cases hy : E y V
  · refine ⟨update hZF h d y, finiteSequence_append hZF hd hh hy, ?_⟩
    intro x
    rw [inRange_update, hrange x, prefixRange_successor hZF hc.2.1 hky x]
    constructor
    · rintro (⟨hp, hx⟩ | hxy)
      · exact ⟨Or.inl hp, hx⟩
      · exact ⟨Or.inr hxy, hxy.symm ▸ hy⟩
    · rintro ⟨hp | hxy, hx⟩
      · exact Or.inl ⟨hp, hx⟩
      · exact Or.inr hxy
  · refine ⟨h, ⟨d, hd, hh⟩, ?_⟩
    intro x
    rw [hrange x, prefixRange_successor hZF hc.2.1 hky x]
    constructor
    · rintro ⟨hp, hx⟩
      exact ⟨Or.inl hp, hx⟩
    · rintro ⟨hp | hxy, hx⟩
      · exact ⟨hp, hx⟩
      · exact False.elim (hy (hxy ▸ hx))

/-- Fixed-formula induction establishes the exact filter at every actual
finite prefix, including prefixes with nonstandard length. -/
theorem filteredPrefix_of_subset (hZF : ZFModel E) {V c m k : M}
    (hc : IsFunctionOn E c m) (hk : IsNatural E k) (hkm : Subset E k m) :
    FilteredPrefix E V c k := by
  let params : Fin 3 → M := extend V (extend c (extend m Fin.elim0))
  have hind := omega_induction hZF boundedFilteringFormula params ?_ ?_
  · exact (realize_boundedFilteringFormula E (extend k params)).mp
      (hind k ((mem_omega hZF k).mpr hk)) hkm
  · apply (realize_boundedFilteringFormula E (extend (empty hZF) params)).mpr
    intro _
    exact filteredPrefix_zero hZF V c
  · intro i _ ih
    apply (realize_boundedFilteringFormula E (extend (succ hZF i) params)).mpr
    intro hsub
    have him : Subset E i m := fun j hj =>
      hsub j ((mem_succ hZF j i).mpr (Or.inl hj))
    have hi := (realize_boundedFilteringFormula E (extend i params)).mp ih him
    have hmem : E i m := hsub i ((mem_succ hZF i i).mpr (Or.inr rfl))
    exact filteredPrefix_successor hZF hc hmem hi

/-- The input graph needs no supplied output bound. -/
theorem exists_range_filter_on (hZF : ZFModel E) (V : M) {c m : M}
    (hm : IsNatural E m) (hc : IsFunctionOn E c m) :
    ∃ h : M, IsFiniteSequence E h V ∧
      ∀ x : M, InRange E h x ↔ InRange E c x ∧ E x V := by
  obtain ⟨h, hh, hrange⟩ :=
    filteredPrefix_of_subset (V := V) hZF hc hm (fun _ hx => hx)
  refine ⟨h, hh, ?_⟩
  intro x
  exact (hrange x).trans (and_congr (prefixRange_full hZF hc x) Iff.rfl)

/-- Every actual internally finite input sequence has an exact finite
enumerator of the intersection of its range with V. -/
theorem exists_range_filter (hZF : ZFModel E) (V : M) {A c : M}
    (hc : IsFiniteSequence E c A) :
    ∃ h : M, IsFiniteSequence E h V ∧
      ∀ x : M, InRange E h x ↔ InRange E c x ∧ E x V := by
  obtain ⟨m, hm, hc⟩ := hc
  exact exists_range_filter_on hZF V hm (functionOn_of_function hc)

/-- The filtered range is an actual set with its exact finite enumerator. -/
theorem exists_filtered_range_set (hZF : ZFModel E) (V : M) {A c : M}
    (hc : IsFiniteSequence E c A) :
    ∃ h U : M, IsFiniteSequence E h V ∧ IsRange E U h ∧
      ∀ x : M, E x U ↔ InRange E c x ∧ E x V := by
  obtain ⟨h, ⟨d, hd, hh⟩, hrange⟩ := exists_range_filter hZF V hc
  have hU := isRange_range hZF hh.1.1
  exact ⟨h, range hZF h V, ⟨d, hd, hh⟩, hU,
    fun x => (hU x).trans (hrange x)⟩

end Boffa.InternalFiniteRangeFilter
