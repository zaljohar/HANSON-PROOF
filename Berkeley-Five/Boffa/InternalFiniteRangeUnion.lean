import Boffa.InternalFiniteSequences
import Boffa.InternalUnboundedFunctions

/-!
# Exact unions of ranges of actual internally finite sequences

A fixed first-order formula states that an actual finite sequence extends
the first input graph and enumerates its range together with the first k
values of the second input graph. Internal omega induction proves this
formula. At a successor, the new value is appended at the actual current
length of the output graph.

No addition of internal naturals, concatenation, internal Choice, external
finite list, or external well-foundedness is used. The input and output
lengths may be nonstandard members of the model's own omega.
-/

namespace Boffa.InternalFiniteRangeUnion

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalFunctionRestrictions InternalRelationOperations
  InternalUnboundedFunctions InternalOrdinals InternalOmega InternalFiniteSequences

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Relational membership in the full range of an actual graph. -/
def InRange (E : M → M → Prop) (f x : M) : Prop :=
  ∃ i : M, Rel E f i x

def inRangeAt {n : ℕ} (f x : Fin n) : Formula n :=
  rangeMemberFormula.rename (binaryVars x f)

@[simp] theorem realize_inRangeAt (E : M → M → Prop) {n : ℕ}
    (f x : Fin n) (env : Fin n → M) :
    Realize E (inRangeAt f x) env ↔ InRange E (env f) (env x) := by
  simp only [inRangeAt, realize_rename, realize_rangeMemberFormula, InRange]
  rfl

theorem inRange_update (hZF : ZFModel E) (f a b x : M) :
    InRange E (update hZF f a b) x ↔ InRange E f x ∨ x = b := by
  constructor
  · rintro ⟨i, hix⟩
    rcases (rel_update hZF f a b i x).mp hix with hold | hnew
    · exact Or.inl ⟨i, hold⟩
    · exact Or.inr hnew.2
  · rintro (⟨i, hix⟩ | rfl)
    · exact ⟨i, rel_mono (update_extends hZF f a b) hix⟩
    · exact ⟨a, rel_update_at hZF f a _⟩

theorem finiteSequence_empty (hZF : ZFModel E) (A : M) :
    IsFiniteSequence E (empty hZF) A :=
  ⟨empty hZF, (mem_omega hZF _).mp (empty_mem_omega hZF), isFunction_empty hZF A⟩

theorem finiteSequence_append (hZF : ZFModel E) {f n A x : M}
    (hn : IsNatural E n) (hf : IsFunction E f n A) (hx : E x A) :
    IsFiniteSequence E (update hZF f n x) A :=
  ⟨succ hZF n, (mem_omega hZF _).mp (succ_mem_omega hZF ((mem_omega hZF n).mpr hn)),
    function_update_on_succ hZF hf hx⟩

/-- The range contributed by the first k positions of a graph. -/
def PrefixRange (E : M → M → Prop) (g k x : M) : Prop :=
  ∃ i : M, E i k ∧ Rel E g i x

/-- Slots `[g,k,x]`; after the input binder, `[i,g,k,x]`. -/
def prefixRangeFormula : Formula 3 :=
  ((Formula.member 0 2).and (relAt 1 0 3)).exists_

@[simp] theorem realize_prefixRangeFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E prefixRangeFormula env ↔ PrefixRange E (env 0) (env 1) (env 2) := by
  simp only [prefixRangeFormula, realize_exists, realize_and, Realize,
    realize_relAt, PrefixRange]
  rfl

def prefixRangeAt {n : ℕ} (g k x : Fin n) : Formula n :=
  prefixRangeFormula.rename (ternaryVars g k x)

@[simp] theorem realize_prefixRangeAt (E : M → M → Prop) {n : ℕ}
    (g k x : Fin n) (env : Fin n → M) :
    Realize E (prefixRangeAt g k x) env ↔ PrefixRange E (env g) (env k) (env x) := by
  simp only [prefixRangeAt, realize_rename, realize_prefixRangeFormula]
  rfl

theorem prefixRange_full (hZF : ZFModel E) {g m : M}
    (hg : IsFunctionOn E g m) (x : M) :
    PrefixRange E g m x ↔ InRange E g x := by
  constructor
  · rintro ⟨i, _, hix⟩
    exact ⟨i, hix⟩
  · rintro ⟨i, hix⟩
    exact ⟨i, functionOn_typed hZF hg hix, hix⟩

theorem prefixRange_successor (hZF : ZFModel E) {g k y : M}
    (hg : IsFunctional E g) (hky : Rel E g k y) (x : M) :
    PrefixRange E g (succ hZF k) x ↔ PrefixRange E g k x ∨ x = y := by
  constructor
  · rintro ⟨i, hi, hix⟩
    rcases (mem_succ hZF i k).mp hi with hi | rfl
    · exact Or.inl ⟨i, hi, hix⟩
    · exact Or.inr (hg _ x y hix hky)
  · rintro (⟨i, hi, hix⟩ | rfl)
    · exact ⟨i, (mem_succ hZF i k).mpr (Or.inl hi), hix⟩
    · exact ⟨k, (mem_succ hZF k k).mpr (Or.inr rfl), hky⟩

/-- An actual finite extension of f with the exact bounded union range. -/
def UnionPrefix (E : M → M → Prop) (A f g k : M) : Prop :=
  ∃ h : M, IsFiniteSequence E h A ∧ Subset E f h ∧
    ∀ x : M, InRange E h x ↔ InRange E f x ∨ PrefixRange E g k x

/-- Slots `[A,f,g,k]`; the range equation has context `[x,h,A,f,g,k]`. -/
def unionPrefixFormula : Formula 4 :=
  ((finiteSequenceFormula.rename (binaryVars 0 1)).and
    ((subsetFormula.rename (binaryVars 2 0)).and
      (.all ((inRangeAt 1 0).iff ((inRangeAt 3 0).or (prefixRangeAt 4 5 0)))))).exists_

@[simp] theorem realize_unionPrefixFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E unionPrefixFormula env ↔
      UnionPrefix E (env 0) (env 1) (env 2) (env 3) := by
  simp only [unionPrefixFormula, realize_exists, realize_and, realize_rename,
    realize_finiteSequenceFormula, realize_subsetFormula, Realize, realize_iff,
    realize_or, realize_inRangeAt, realize_prefixRangeAt, UnionPrefix]
  rfl

def unionPrefixAt {n : ℕ} (A f g k : Fin n) : Formula n :=
  unionPrefixFormula.rename (Fin.cases A (Fin.cases f (binaryVars g k)))

@[simp] theorem realize_unionPrefixAt (E : M → M → Prop) {n : ℕ}
    (A f g k : Fin n) (env : Fin n → M) :
    Realize E (unionPrefixAt A f g k) env ↔
      UnionPrefix E (env A) (env f) (env g) (env k) := by
  simp only [unionPrefixAt, realize_rename, realize_unionPrefixFormula]
  rfl

/-- Fixed induction slots `[k,A,f,g,m]`. -/
def boundedUnionFormula : Formula 5 :=
  (subsetFormula.rename (binaryVars 0 4)).implies (unionPrefixAt 1 2 3 0)

@[simp] theorem realize_boundedUnionFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E boundedUnionFormula env ↔
      (Subset E (env 0) (env 4) →
        UnionPrefix E (env 1) (env 2) (env 3) (env 0)) := by
  simp only [boundedUnionFormula, Realize, realize_rename,
    realize_subsetFormula, realize_unionPrefixAt]
  rfl

theorem unionPrefix_zero (hZF : ZFModel E) {A f g : M}
    (hf : IsFiniteSequence E f A) : UnionPrefix E A f g (empty hZF) := by
  refine ⟨f, hf, (fun _ hz => hz), ?_⟩
  intro x
  constructor
  · exact fun hx => Or.inl hx
  · rintro (hx | ⟨i, hi, _⟩)
    · exact hx
    · exact False.elim (mem_empty hZF i hi)

theorem unionPrefix_successor (hZF : ZFModel E) {A f g k m : M}
    (hg : IsFunction E g m A) (hkm : E k m)
    (hk : UnionPrefix E A f g k) : UnionPrefix E A f g (succ hZF k) := by
  obtain ⟨h, ⟨d, hd, hh⟩, hfh, hrange⟩ := hk
  obtain ⟨y, hky⟩ := hg.2 k hkm
  have hyA := (rel_typed hZF hg.1.1 hky).2
  refine ⟨update hZF h d y, finiteSequence_append hZF hd hh hyA,
    (fun z hz => update_extends hZF h d y z (hfh z hz)), ?_⟩
  intro x
  rw [inRange_update, hrange x, prefixRange_successor hZF hg.1.2 hky x]
  exact or_assoc

/-- All actual prefixes, including nonstandard ones, admit an exact finite
range union. The induction predicate is the displayed fixed formula. -/
theorem unionPrefix_of_subset (hZF : ZFModel E) {A f g m k : M}
    (hf : IsFiniteSequence E f A) (hg : IsFunction E g m A)
    (hk : IsNatural E k) (hkm : Subset E k m) : UnionPrefix E A f g k := by
  let params : Fin 4 → M := extend A (extend f (extend g (extend m Fin.elim0)))
  have hind := omega_induction hZF boundedUnionFormula params ?_ ?_
  · exact (realize_boundedUnionFormula E (extend k params)).mp
      (hind k ((mem_omega hZF k).mpr hk)) hkm
  · apply (realize_boundedUnionFormula E (extend (empty hZF) params)).mpr
    intro _
    exact unionPrefix_zero hZF hf
  · intro i _ ih
    apply (realize_boundedUnionFormula E (extend (succ hZF i) params)).mpr
    intro hsub
    have him : Subset E i m := fun j hj =>
      hsub j ((mem_succ hZF j i).mpr (Or.inl hj))
    have hi := (realize_boundedUnionFormula E (extend i params)).mp ih him
    have hmem : E i m := hsub i ((mem_succ hZF i i).mpr (Or.inr rfl))
    exact unionPrefix_successor hZF hg hmem hi

/-- Two actual internally finite sequences have an actual finite range
union, and the output graph extends the first input graph. -/
theorem exists_range_union (hZF : ZFModel E) {A f g : M}
    (hf : IsFiniteSequence E f A) (hg : IsFiniteSequence E g A) :
    ∃ h : M, IsFiniteSequence E h A ∧ Subset E f h ∧
      ∀ x : M, InRange E h x ↔ InRange E f x ∨ InRange E g x := by
  obtain ⟨m, hm, hg⟩ := hg
  obtain ⟨h, hh, hfh, hrange⟩ :=
    unionPrefix_of_subset hZF hf hg hm (fun _ hx => hx)
  refine ⟨h, hh, hfh, ?_⟩
  intro x
  exact (hrange x).trans (or_congr Iff.rfl
    (prefixRange_full hZF (functionOn_of_function hg) x))

/-- The same exact range union, stated using the actual range sets. -/
theorem exists_range_union_set (hZF : ZFModel E) {A f g : M}
    (hf : IsFiniteSequence E f A) (hg : IsFiniteSequence E g A) :
    ∃ h : M, IsFiniteSequence E h A ∧ Subset E f h ∧
      IsRange E (binaryUnion hZF (range hZF f A) (range hZF g A)) h := by
  obtain ⟨h, hh, hfh, hrange⟩ := exists_range_union hZF hf hg
  obtain ⟨_, _, hf⟩ := hf
  obtain ⟨_, _, hg⟩ := hg
  refine ⟨h, hh, hfh, ?_⟩
  intro x
  exact (mem_binaryUnion hZF x _ _).trans
    ((or_congr (isRange_range hZF hf.1.1 x) (isRange_range hZF hg.1.1 x)).trans
      (hrange x).symm)

end Boffa.InternalFiniteRangeUnion
