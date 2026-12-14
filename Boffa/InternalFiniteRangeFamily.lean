import Boffa.InternalFiniteRangeUnion

/-!
# Exact range unions of actual internally finite families

An actual sequence s of actual finite sequences is flattened to one actual
finite sequence. The induction predicate states that the output range is
exactly the union of the ranges of the first k input sequences. At each
successor the proved binary range-union construction supplies the new
output. This is a second fixed-formula internal omega induction.

The graph s, its length, all input sequences, the output sequence, and its
length are model objects. No externally finite enumeration of the input
positions or simultaneous choice of output lengths is assumed.
-/

namespace Boffa.InternalFiniteRangeFamily

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalFunctionRestrictions InternalRelationOperations
  InternalUnboundedFunctions InternalOrdinals InternalOmega InternalFiniteSequences
  InternalFiniteRangeUnion

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The union of the relational ranges of all graphs in the range of s. -/
def FamilyRange (E : M → M → Prop) (s x : M) : Prop :=
  ∃ t : M, InRange E s t ∧ InRange E t x

/-- Slots `[s,x]`; after binding t, `[t,s,x]`. -/
def familyRangeFormula : Formula 2 :=
  ((inRangeAt 1 0).and (inRangeAt 0 2)).exists_

@[simp] theorem realize_familyRangeFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E familyRangeFormula env ↔ FamilyRange E (env 0) (env 1) := by
  simp only [familyRangeFormula, realize_exists, realize_and,
    realize_inRangeAt, FamilyRange]
  rfl

/-- The union of ranges of the input graphs at positions below k. -/
def FamilyPrefix (E : M → M → Prop) (s k x : M) : Prop :=
  ∃ t : M, PrefixRange E s k t ∧ InRange E t x

/-- Slots `[s,k,x]`; after binding t, `[t,s,k,x]`. -/
def familyPrefixFormula : Formula 3 :=
  ((prefixRangeAt 1 2 0).and (inRangeAt 0 3)).exists_

@[simp] theorem realize_familyPrefixFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E familyPrefixFormula env ↔ FamilyPrefix E (env 0) (env 1) (env 2) := by
  simp only [familyPrefixFormula, realize_exists, realize_and,
    realize_prefixRangeAt, realize_inRangeAt, FamilyPrefix]
  rfl

def familyPrefixAt {n : ℕ} (s k x : Fin n) : Formula n :=
  familyPrefixFormula.rename (ternaryVars s k x)

@[simp] theorem realize_familyPrefixAt (E : M → M → Prop) {n : ℕ}
    (s k x : Fin n) (env : Fin n → M) :
    Realize E (familyPrefixAt s k x) env ↔
      FamilyPrefix E (env s) (env k) (env x) := by
  simp only [familyPrefixAt, realize_rename, realize_familyPrefixFormula]
  rfl

theorem familyPrefix_full (hZF : ZFModel E) {s m : M}
    (hs : IsFunctionOn E s m) (x : M) :
    FamilyPrefix E s m x ↔ FamilyRange E s x := by
  constructor
  · rintro ⟨t, ht, htx⟩
    exact ⟨t, (prefixRange_full hZF hs t).mp ht, htx⟩
  · rintro ⟨t, ht, htx⟩
    exact ⟨t, (prefixRange_full hZF hs t).mpr ht, htx⟩

theorem familyPrefix_successor (hZF : ZFModel E) {s k t : M}
    (hs : IsFunctional E s) (hkt : Rel E s k t) (x : M) :
    FamilyPrefix E s (succ hZF k) x ↔ FamilyPrefix E s k x ∨ InRange E t x := by
  constructor
  · rintro ⟨r, hr, hrx⟩
    rcases (prefixRange_successor hZF hs hkt r).mp hr with hold | heq
    · exact Or.inl ⟨r, hold, hrx⟩
    · exact Or.inr (heq ▸ hrx)
  · rintro (⟨r, hr, hrx⟩ | htx)
    · exact ⟨r, (prefixRange_successor hZF hs hkt r).mpr (Or.inl hr), hrx⟩
    · exact ⟨t, (prefixRange_successor hZF hs hkt t).mpr (Or.inr rfl), htx⟩

/-- An actual finite sequence with the exact union range for the first k inputs. -/
def FlattenedPrefix (E : M → M → Prop) (A s k : M) : Prop :=
  ∃ h : M, IsFiniteSequence E h A ∧
    ∀ x : M, InRange E h x ↔ FamilyPrefix E s k x

/-- Slots `[A,s,k]`; the range equation has context `[x,h,A,s,k]`. -/
def flattenedPrefixFormula : Formula 3 :=
  ((finiteSequenceFormula.rename (binaryVars 0 1)).and
    (.all ((inRangeAt 1 0).iff (familyPrefixAt 3 4 0)))).exists_

@[simp] theorem realize_flattenedPrefixFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E flattenedPrefixFormula env ↔
      FlattenedPrefix E (env 0) (env 1) (env 2) := by
  simp only [flattenedPrefixFormula, realize_exists, realize_and,
    realize_rename, realize_finiteSequenceFormula, Realize, realize_iff,
    realize_inRangeAt, realize_familyPrefixAt, FlattenedPrefix]
  rfl

def flattenedPrefixAt {n : ℕ} (A s k : Fin n) : Formula n :=
  flattenedPrefixFormula.rename (ternaryVars A s k)

@[simp] theorem realize_flattenedPrefixAt (E : M → M → Prop) {n : ℕ}
    (A s k : Fin n) (env : Fin n → M) :
    Realize E (flattenedPrefixAt A s k) env ↔
      FlattenedPrefix E (env A) (env s) (env k) := by
  simp only [flattenedPrefixAt, realize_rename, realize_flattenedPrefixFormula]
  rfl

/-- Fixed induction slots `[k,A,s,m]`. -/
def boundedFlatteningFormula : Formula 4 :=
  (subsetFormula.rename (binaryVars 0 3)).implies (flattenedPrefixAt 1 2 0)

@[simp] theorem realize_boundedFlatteningFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E boundedFlatteningFormula env ↔
      (Subset E (env 0) (env 3) → FlattenedPrefix E (env 1) (env 2) (env 0)) := by
  simp only [boundedFlatteningFormula, Realize, realize_rename,
    realize_subsetFormula, realize_flattenedPrefixAt]
  rfl

theorem flattenedPrefix_zero (hZF : ZFModel E) (A s : M) :
    FlattenedPrefix E A s (empty hZF) := by
  refine ⟨empty hZF, finiteSequence_empty hZF A, ?_⟩
  intro x
  constructor
  · rintro ⟨i, hix⟩
    exact False.elim (not_rel_empty hZF i x hix)
  · rintro ⟨_, ⟨i, hi, _⟩, _⟩
    exact False.elim (mem_empty hZF i hi)

theorem flattenedPrefix_successor (hZF : ZFModel E) {A s k m : M}
    (hs : IsFunctionOn E s m) (hkm : E k m)
    (hinner : ∀ i t : M, Rel E s i t → IsFiniteSequence E t A)
    (hk : FlattenedPrefix E A s k) : FlattenedPrefix E A s (succ hZF k) := by
  obtain ⟨h, hh, hrange⟩ := hk
  obtain ⟨t, hkt⟩ := hs.2.2 k hkm
  obtain ⟨q, hq, _, hqrange⟩ := exists_range_union hZF hh (hinner k t hkt)
  refine ⟨q, hq, ?_⟩
  intro x
  exact (hqrange x).trans
    ((or_congr (hrange x) Iff.rfl).trans
      (familyPrefix_successor hZF hs.2.1 hkt x).symm)

/-- The induction concerns a fixed formula and the model's actual omega. -/
theorem flattenedPrefix_of_subset (hZF : ZFModel E) {A s m k : M}
    (hs : IsFunctionOn E s m)
    (hinner : ∀ i t : M, Rel E s i t → IsFiniteSequence E t A)
    (hk : IsNatural E k) (hkm : Subset E k m) : FlattenedPrefix E A s k := by
  let params : Fin 3 → M := extend A (extend s (extend m Fin.elim0))
  have hind := omega_induction hZF boundedFlatteningFormula params ?_ ?_
  · exact (realize_boundedFlatteningFormula E (extend k params)).mp
      (hind k ((mem_omega hZF k).mpr hk)) hkm
  · apply (realize_boundedFlatteningFormula E (extend (empty hZF) params)).mpr
    intro _
    exact flattenedPrefix_zero hZF A s
  · intro i _ ih
    apply (realize_boundedFlatteningFormula E (extend (succ hZF i) params)).mpr
    intro hsub
    have him : Subset E i m := fun j hj =>
      hsub j ((mem_succ hZF j i).mpr (Or.inl hj))
    have hi := (realize_boundedFlatteningFormula E (extend i params)).mp ih him
    have hmem : E i m := hsub i ((mem_succ hZF i i).mpr (Or.inr rfl))
    exact flattenedPrefix_successor hZF hs hmem hinner hi

/-- Flattening with an explicit actual finite domain and no supplied bound
on the outer function's values. All inner finite sequences are hypotheses. -/
theorem exists_range_union_family_on (hZF : ZFModel E) {A s m : M}
    (hm : IsNatural E m) (hs : IsFunctionOn E s m)
    (hinner : ∀ i t : M, Rel E s i t → IsFiniteSequence E t A) :
    ∃ h : M, IsFiniteSequence E h A ∧
      ∀ x : M, InRange E h x ↔ FamilyRange E s x := by
  obtain ⟨h, hh, hrange⟩ :=
    flattenedPrefix_of_subset hZF hs hinner hm (fun _ hx => hx)
  exact ⟨h, hh, fun x => (hrange x).trans (familyPrefix_full hZF hs x)⟩

/-- Every actual internally finite sequence of actual internally finite
sequences over A has one exact actual finite range-union enumerator. -/
theorem exists_range_union_family (hZF : ZFModel E) {A s : M}
    (hs : IsFiniteSequence E s (finiteSequences hZF A)) :
    ∃ h : M, IsFiniteSequence E h A ∧
      ∀ x : M, InRange E h x ↔ FamilyRange E s x := by
  obtain ⟨m, hm, hs⟩ := hs
  apply exists_range_union_family_on hZF hm (functionOn_of_function hs)
  intro i t hit
  exact (mem_finiteSequences hZF A t).mp (rel_typed hZF hs.1.1 hit).2

/-- The union of all input ranges is also an actual set with the constructed
finite enumerator. The displayed membership law is exact. -/
theorem exists_family_range_set (hZF : ZFModel E) {A s : M}
    (hs : IsFiniteSequence E s (finiteSequences hZF A)) :
    ∃ h U : M, IsFiniteSequence E h A ∧ IsRange E U h ∧
      ∀ x : M, E x U ↔ FamilyRange E s x := by
  obtain ⟨h, hh, hrange⟩ := exists_range_union_family hZF hs
  obtain ⟨d, hd, hf⟩ := hh
  have hU := isRange_range hZF hf.1.1
  exact ⟨h, range hZF h A, ⟨d, hd, hf⟩, hU,
    fun x => (hU x).trans (hrange x)⟩

end Boffa.InternalFiniteRangeFamily
