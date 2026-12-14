import Boffa.InternalDefinability
import Boffa.InternalTransitiveClosure
import Boffa.InternalInfiniteCardinals

/-!
# Actual internal hierarchies of definable subsets

For a fixed standard formula `Sat` and an actual code set `C`, this module
constructs the hierarchy whose zero stage is `TC({A})`, whose successor
stage is `DefSat` of the preceding stage, and whose nonzero limit stage is
the union of all preceding stages. Every history is an actual function
graph inside the model. The existence proof uses internal transfinite
recursion and its fixed-formula induction, including on externally
ill-founded internal ordinals.

No correctness or closure properties of `Sat` are assumed. Consequently
the construction does not assert that the stages are nested or transitive.
-/

namespace Boffa.InternalDefinabilityHierarchy

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionRestrictions InternalUnboundedFunctions InternalOrdinals
  InternalOmega InternalBoundedRecursion InternalTransitiveClosure
  InternalDefinability

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The zero stage, with no chosen set operations in the predicate. -/
def IsBase (E : M → M → Prop) (A y : M) : Prop :=
  ∃ s : M, IsSingleton E s A ∧ IsTransitiveClosure E s y

/-- Slots `[A,y]`. -/
def baseFormula : Formula 2 :=
  ((singletonFormula.rename (binaryVars 0 1)).and
    (transitiveClosureAt 0 2)).exists_

@[simp] theorem realize_baseFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E baseFormula env ↔ IsBase E (env 0) (env 1) := by
  simp only [baseFormula, realize_exists, realize_and, realize_rename,
    realize_singletonFormula, realize_transitiveClosureAt, IsBase]
  rfl

def baseAt {n : ℕ} (A y : Fin n) : Formula n :=
  baseFormula.rename (binaryVars A y)

@[simp] theorem realize_baseAt (E : M → M → Prop) {n : ℕ}
    (A y : Fin n) (env : Fin n → M) :
    Realize E (baseAt A y) env ↔ IsBase E (env A) (env y) := by
  simp only [baseAt, realize_rename, realize_baseFormula]
  rfl

theorem isBase_iff_eq (hZF : ZFModel E) (A y : M) :
    IsBase E A y ↔ y = transitiveClosure hZF (singleton hZF A) := by
  constructor
  · rintro ⟨s, hs, hy⟩
    have heq := (isSingleton_iff hZF s A).mp hs
    subst s
    exact (isTransitiveClosure_iff_eq hZF _ y).mp hy
  · intro hy
    refine ⟨singleton hZF A, isSingleton_singleton hZF A, ?_⟩
    exact (isTransitiveClosure_iff_eq hZF _ y).mpr hy

theorem exists_unique_base (hZF : ZFModel E) (A : M) : ∃! y : M, IsBase E A y :=
  ⟨transitiveClosure hZF (singleton hZF A), (isBase_iff_eq hZF A _).mpr rfl,
    fun y hy => (isBase_iff_eq hZF A y).mp hy⟩

/-- The raw limit branch. Ordinalhood is supplied separately. -/
def LimitCase (E : M → M → Prop) (i : M) : Prop :=
  ¬ IsEmpty E i ∧ ¬ ∃ j : M, IsSuccessor E i j

def limitCaseFormula : Formula 1 :=
  (emptyAt 0).neg.and ((successorAt 1 0).exists_).neg

@[simp] theorem realize_limitCaseFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E limitCaseFormula env ↔ LimitCase E (env 0) := by
  simp only [limitCaseFormula, realize_and, realize_neg, realize_emptyAt,
    realize_exists, realize_successorAt, LimitCase]
  rfl

def limitCaseAt {n : ℕ} (i : Fin n) : Formula n :=
  limitCaseFormula.rename (unaryVars i)

@[simp] theorem realize_limitCaseAt (E : M → M → Prop) {n : ℕ}
    (i : Fin n) (env : Fin n → M) :
    Realize E (limitCaseAt i) env ↔ LimitCase E (env i) := by
  simp only [limitCaseAt, realize_rename, realize_limitCaseFormula]
  rfl

/-- A nonzero limit ordinal. -/
def IsLimit (E : M → M → Prop) (i : M) : Prop :=
  IsOrdinal E i ∧ LimitCase E i

def limitFormula : Formula 1 := ordinalFormula.and limitCaseFormula

@[simp] theorem realize_limitFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E limitFormula env ↔ IsLimit E (env 0) := by
  simp only [limitFormula, realize_and, realize_ordinalFormula,
    realize_limitCaseFormula, IsLimit]

/-- Union of the values at earlier indices, expressed without a range parameter. -/
def IsHistoryUnion (E : M → M → Prop) (i g y : M) : Prop :=
  ∀ x : M, E x y ↔ ∃ j : M, E j i ∧ ∃ b : M, Rel E g j b ∧ E x b

/-- Slots `[x,i,g]`. -/
def historyUnionMemberFormula : Formula 3 :=
  ((Formula.member 0 2).and
    (((relAt 4 1 0).and (Formula.member 2 0)).exists_)).exists_

@[simp] theorem realize_historyUnionMemberFormula (E : M → M → Prop)
    (env : Fin 3 → M) :
    Realize E historyUnionMemberFormula env ↔
      ∃ j : M, E j (env 1) ∧ ∃ b : M, Rel E (env 2) j b ∧ E (env 0) b := by
  simp only [historyUnionMemberFormula, realize_exists, realize_and,
    Realize, realize_relAt]
  rfl

/-- Slots `[i,g,y]`. -/
def historyUnionFormula : Formula 3 :=
  .all ((Formula.member 0 3).iff
    (historyUnionMemberFormula.rename (ternaryVars 0 1 2)))

@[simp] theorem realize_historyUnionFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E historyUnionFormula env ↔ IsHistoryUnion E (env 0) (env 1) (env 2) := by
  simp only [historyUnionFormula, Realize, realize_iff, realize_rename,
    realize_historyUnionMemberFormula, IsHistoryUnion]
  rfl

def historyUnionAt {n : ℕ} (i g y : Fin n) : Formula n :=
  historyUnionFormula.rename (ternaryVars i g y)

@[simp] theorem realize_historyUnionAt (E : M → M → Prop) {n : ℕ}
    (i g y : Fin n) (env : Fin n → M) :
    Realize E (historyUnionAt i g y) env ↔ IsHistoryUnion E (env i) (env g) (env y) := by
  simp only [historyUnionAt, realize_rename, realize_historyUnionFormula]
  rfl

theorem historyUnion_unique (hZF : ZFModel E) {i g y z : M}
    (hy : IsHistoryUnion E i g y) (hz : IsHistoryUnion E i g z) : y = z :=
  hZF.extensionality y z (fun x => (hy x).trans (hz x).symm)

theorem isHistoryUnion_union_range (hZF : ZFModel E) {i g R : M}
    (hg : IsFunctionOn E g i) (hR : InternalRelationOperations.IsRange E R g) :
    IsHistoryUnion E i g (union hZF R) := by
  intro x
  rw [mem_union hZF x R]
  constructor
  · rintro ⟨b, hb, hxb⟩
    obtain ⟨j, hjb⟩ := (hR b).mp hb
    exact ⟨j, functionOn_typed hZF hg hjb, b, hjb, hxb⟩
  · rintro ⟨j, _, b, hjb, hxb⟩
    exact ⟨b, (hR b).mpr ⟨j, hjb⟩, hxb⟩

theorem exists_unique_historyUnion (hZF : ZFModel E) {i g : M}
    (hg : IsFunctionOn E g i) : ∃! y : M, IsHistoryUnion E i g y := by
  have hy := isHistoryUnion_union_range hZF hg (isRange_fullRange hZF hg)
  exact ⟨union hZF (fullRange hZF hg), hy, fun z hz => historyUnion_unique hZF hz hy⟩

theorem historyUnion_restrict_iff (hZF : ZFModel E) (i f y : M) :
    IsHistoryUnion E i (restrict hZF f i) y ↔ IsHistoryUnion E i f y := by
  constructor
  · intro h x
    rw [h x]
    constructor
    · rintro ⟨j, hj, b, hjb, hxb⟩
      exact ⟨j, hj, b, ((rel_restrict hZF f i j b).mp hjb).1, hxb⟩
    · rintro ⟨j, hj, b, hjb, hxb⟩
      exact ⟨j, hj, b, (rel_restrict hZF f i j b).mpr ⟨hjb, hj⟩, hxb⟩
  · intro h x
    rw [h x]
    constructor
    · rintro ⟨j, hj, b, hjb, hxb⟩
      exact ⟨j, hj, b, (rel_restrict hZF f i j b).mpr ⟨hjb, hj⟩, hxb⟩
    · rintro ⟨j, hj, b, hjb, hxb⟩
      exact ⟨j, hj, b, ((rel_restrict hZF f i j b).mp hjb).1, hxb⟩

def defSatAt {n : ℕ} (Sat : Formula 3) (D B C : Fin n) : Formula n :=
  (defSatFormula Sat).rename (ternaryVars D B C)

@[simp] theorem realize_defSatAt (E : M → M → Prop) {n : ℕ}
    (Sat : Formula 3) (D B C : Fin n) (env : Fin n → M) :
    Realize E (defSatAt Sat D B C) env ↔ IsDefSat E Sat (env C) (env B) (env D) := by
  simp only [defSatAt, realize_rename, realize_defSatFormula]
  rfl

/-- One total stage operation on ordinal-indexed actual histories. -/
def Next (E : M → M → Prop) (Sat : Formula 3) (C A i g y : M) : Prop :=
  (IsEmpty E i ∧ IsBase E A y) ∨
  (∃ j b : M, IsSuccessor E i j ∧ Rel E g j b ∧ IsDefSat E Sat C b y) ∨
  (LimitCase E i ∧ IsHistoryUnion E i g y)

/-- Slots `[i,g,y,C,A]`, in the transfinite-recursion convention. -/
def nextFormula (Sat : Formula 3) : Formula 5 :=
  ((emptyAt 0).and (baseAt 4 2)).or
    (((((successorAt 2 1).and
      ((relAt 3 1 0).and (defSatAt Sat 4 0 5))).exists_).exists_).or
      ((limitCaseAt 0).and (historyUnionAt 0 1 2)))

@[simp] theorem realize_nextFormula (E : M → M → Prop) (Sat : Formula 3)
    (env : Fin 5 → M) :
    Realize E (nextFormula Sat) env ↔
      Next E Sat (env 3) (env 4) (env 0) (env 1) (env 2) := by
  simp only [nextFormula, realize_or, realize_and, realize_emptyAt,
    realize_baseAt, realize_exists, realize_successorAt, realize_relAt,
    realize_defSatAt, realize_limitCaseAt, realize_historyUnionAt, Next]
  rfl

def fiveVars {n : ℕ} (a b c d e : Fin n) : Fin 5 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e Fin.elim0))))

def nextAt {n : ℕ} (Sat : Formula 3) (i g y C A : Fin n) : Formula n :=
  (nextFormula Sat).rename (fiveVars i g y C A)

@[simp] theorem realize_nextAt (E : M → M → Prop) {n : ℕ}
    (Sat : Formula 3) (i g y C A : Fin n) (env : Fin n → M) :
    Realize E (nextAt Sat i g y C A) env ↔
      Next E Sat (env C) (env A) (env i) (env g) (env y) := by
  simp only [nextAt, realize_rename, realize_nextFormula]
  rfl

theorem successor_mem {i j : M} (h : IsSuccessor E i j) : E j i :=
  (h j).mpr (Or.inr rfl)

theorem next_empty_iff {Sat : Formula 3} {C A i g y : M} (hi : IsEmpty E i) :
    Next E Sat C A i g y ↔ IsBase E A y := by
  constructor
  · rintro (⟨_, hy⟩ | ⟨j, b, hj, _, _⟩ | ⟨hl, _⟩)
    · exact hy
    · exact False.elim (hi j (successor_mem hj))
    · exact False.elim (hl.1 hi)
  · exact fun hy => Or.inl ⟨hi, hy⟩

theorem next_successor_iff (hZF : ZFModel E) {Sat : Formula 3}
    {C A i j g b y : M} (hj : IsOrdinal E j) (hi : IsSuccessor E i j)
    (hg : IsFunctional E g) (hjb : Rel E g j b) :
    Next E Sat C A i g y ↔ IsDefSat E Sat C b y := by
  constructor
  · rintro (⟨he, _⟩ | ⟨k, c, hk, hkc, hy⟩ | ⟨hl, _⟩)
    · exact False.elim (he j (successor_mem hi))
    · have heq : j = k := InternalInfiniteCardinals.ordinal_succ_injective hZF hj
        (((isSuccessor_iff hZF i j).mp hi).symm.trans
          ((isSuccessor_iff hZF i k).mp hk))
      subst k
      have hcb : c = b := hg j c b hkc hjb
      exact hcb ▸ hy
    · exact False.elim (hl.2 ⟨j, hi⟩)
  · exact fun hy => Or.inr (Or.inl ⟨j, b, hi, hjb, hy⟩)

theorem next_limit_iff {Sat : Formula 3} {C A i g y : M} (hi : LimitCase E i) :
    Next E Sat C A i g y ↔ IsHistoryUnion E i g y := by
  constructor
  · rintro (⟨he, _⟩ | ⟨j, b, hj, _, _⟩ | ⟨_, hy⟩)
    · exact False.elim (hi.1 he)
    · exact False.elim (hi.2 ⟨j, hj⟩)
    · exact hy
  · exact fun hy => Or.inr (Or.inr ⟨hi, hy⟩)

/-- Totality and uniqueness are derived from ZF for every actual history. -/
theorem exists_unique_next (hZF : ZFModel E) (Sat : Formula 3) (C A : M)
    {i g : M} (hi : IsOrdinal E i) (hg : IsFunctionOn E g i) :
    ∃! y : M, Next E Sat C A i g y := by
  classical
  by_cases he : IsEmpty E i
  · obtain ⟨y, hy, hu⟩ := exists_unique_base hZF A
    exact ⟨y, (next_empty_iff he).mpr hy, fun z hz => hu z ((next_empty_iff he).mp hz)⟩
  · by_cases hs : ∃ j : M, IsSuccessor E i j
    · obtain ⟨j, hj⟩ := hs
      obtain ⟨b, hjb⟩ := hg.2.2 j (successor_mem hj)
      have hjo := isOrdinal_of_mem hi (successor_mem hj)
      obtain ⟨y, hy, hu⟩ := exists_unique_defSat hZF Sat C b
      exact ⟨y, (next_successor_iff hZF hjo hj hg.2.1 hjb).mpr hy,
        fun z hz => hu z ((next_successor_iff hZF hjo hj hg.2.1 hjb).mp hz)⟩
    · obtain ⟨y, hy, hu⟩ := exists_unique_historyUnion hZF hg
      exact ⟨y, (next_limit_iff ⟨he, hs⟩).mpr hy,
        fun z hz => hu z ((next_limit_iff ⟨he, hs⟩).mp hz)⟩

theorem next_restrict_iff (hZF : ZFModel E) (Sat : Formula 3) (C A i f y : M) :
    Next E Sat C A i (restrict hZF f i) y ↔ Next E Sat C A i f y := by
  constructor
  · rintro (h | ⟨j, b, hj, hjb, hy⟩ | ⟨hi, hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, b, hj, ((rel_restrict hZF f i j b).mp hjb).1, hy⟩)
    · exact Or.inr (Or.inr ⟨hi, (historyUnion_restrict_iff hZF i f y).mp hy⟩)
  · rintro (h | ⟨j, b, hj, hjb, hy⟩ | ⟨hi, hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, b, hj,
        (rel_restrict hZF f i j b).mpr ⟨hjb, successor_mem hj⟩, hy⟩)
    · exact Or.inr (Or.inr ⟨hi, (historyUnion_restrict_iff hZF i f y).mpr hy⟩)

/-- An actual graph satisfying the three stage equations on its domain. -/
def IsHierarchy (E : M → M → Prop) (Sat : Formula 3) (C A f I : M) : Prop :=
  IsFunctionOn E f I ∧
    ∀ i : M, E i I → ∀ y : M, Rel E f i y → Next E Sat C A i f y

/-- Slots `[f,I,C,A]`. -/
def hierarchyFormula (Sat : Formula 3) : Formula 4 :=
  (functionOnAt 0 1).and
    (.all ((Formula.member 0 2).implies
      (.all ((relAt 2 1 0).implies (nextAt Sat 1 2 0 4 5)))))

@[simp] theorem realize_hierarchyFormula (E : M → M → Prop) (Sat : Formula 3)
    (env : Fin 4 → M) :
    Realize E (hierarchyFormula Sat) env ↔
      IsHierarchy E Sat (env 2) (env 3) (env 0) (env 1) := by
  simp only [hierarchyFormula, realize_and, realize_functionOnAt,
    Realize, realize_relAt, realize_nextAt, IsHierarchy]
  rfl

def hierarchyAt {n : ℕ} (Sat : Formula 3) (f I C A : Fin n) : Formula n :=
  (hierarchyFormula Sat).rename (fourVars f I C A)

@[simp] theorem realize_hierarchyAt (E : M → M → Prop) {n : ℕ}
    (Sat : Formula 3) (f I C A : Fin n) (env : Fin n → M) :
    Realize E (hierarchyAt Sat f I C A) env ↔
      IsHierarchy E Sat (env C) (env A) (env f) (env I) := by
  simp only [hierarchyAt, realize_rename, realize_hierarchyFormula]
  rfl

theorem hierarchy_iff_recursion (hZF : ZFModel E) (Sat : Formula 3)
    (C A f I : M) :
    IsHierarchy E Sat C A f I ↔
      InternalTransfiniteRecursion.IsRecursion E (nextFormula Sat) (params2 C A) I f := by
  change IsHierarchy E Sat C A f I ↔ IsFunctionOn E f I ∧
    Recurrence E (nextFormula Sat) (params2 C A) I f
  rw [recurrence_iff_restrict hZF (nextFormula Sat) (params2 C A) I f]
  constructor
  · rintro ⟨hf, hr⟩
    refine ⟨hf, ?_⟩
    intro i y hi hiy
    apply (realize_nextFormula E Sat _).mpr
    exact (next_restrict_iff hZF Sat C A i f y).mpr (hr i hi y hiy)
  · rintro ⟨hf, hr⟩
    refine ⟨hf, ?_⟩
    intro i hi y hiy
    exact (next_restrict_iff hZF Sat C A i f y).mp
      ((realize_nextFormula E Sat _).mp (hr i y hi hiy))

theorem next_step_total (hZF : ZFModel E) (Sat : Formula 3) (C A : M)
    {i g : M} (hi : IsOrdinal E i) (hg : IsFunctionOn E g i) :
    ∃! y : M, Step E (nextFormula Sat) (params2 C A) i g y := by
  obtain ⟨y, hy, hu⟩ := exists_unique_next hZF Sat C A hi hg
  exact ⟨y, (realize_nextFormula E Sat _).mpr hy,
    fun z hz => hu z ((realize_nextFormula E Sat _).mp hz)⟩

/-- The recursion has one unique actual graph on every internal ordinal. -/
theorem exists_unique_hierarchy (hZF : ZFModel E) (Sat : Formula 3) (C A : M)
    {I : M} (hI : IsOrdinal E I) : ∃! f : M, IsHierarchy E Sat C A f I := by
  obtain ⟨f, hf, hu⟩ := InternalTransfiniteRecursion.exists_unique_recursion
    hZF hI (nextFormula Sat) (params2 C A)
    (fun i hi g hg => next_step_total hZF Sat C A (isOrdinal_of_mem hI hi) hg)
  exact ⟨f, (hierarchy_iff_recursion hZF Sat C A f I).mpr hf,
    fun g hg => hu g ((hierarchy_iff_recursion hZF Sat C A g I).mp hg)⟩

theorem hierarchy_unique (hZF : ZFModel E) {Sat : Formula 3} {C A I f g : M}
    (hI : IsOrdinal E I) (hf : IsHierarchy E Sat C A f I)
    (hg : IsHierarchy E Sat C A g I) : f = g := by
  obtain ⟨a, _, hu⟩ := exists_unique_hierarchy hZF Sat C A hI
  exact (hu f hf).trans (hu g hg).symm

theorem hierarchy_restrict (hZF : ZFModel E) {Sat : Formula 3} {C A f I J : M}
    (hJ : IsOrdinal E J) (hJI : Subset E J I)
    (hf : IsHierarchy E Sat C A f I) :
    IsHierarchy E Sat C A (restrict hZF f J) J := by
  apply (hierarchy_iff_recursion hZF Sat C A _ J).mpr
  exact InternalTransfiniteRecursion.recursion_restrict hZF hJ hJI
    ((hierarchy_iff_recursion hZF Sat C A f I).mp hf)

theorem hierarchies_agree (hZF : ZFModel E) {Sat : Formula 3} {C A I J f g : M}
    (hI : IsOrdinal E I) (hJ : IsOrdinal E J)
    (hf : IsHierarchy E Sat C A f I) (hg : IsHierarchy E Sat C A g J) :
    ∀ i x y : M, Rel E f i x → Rel E g i y → x = y := by
  rcases ordinal_subset_total hZF hI hJ with hIJ | hJI
  · exact InternalTransfiniteRecursion.recursions_agree hZF hJ
      (fun i hi g hg => next_step_total hZF Sat C A (isOrdinal_of_mem hJ hi) hg)
      hI hIJ hJ (fun _ h => h)
      ((hierarchy_iff_recursion hZF Sat C A f I).mp hf)
      ((hierarchy_iff_recursion hZF Sat C A g J).mp hg)
  · exact InternalTransfiniteRecursion.recursions_agree hZF hI
      (fun i hi g hg => next_step_total hZF Sat C A (isOrdinal_of_mem hI hi) hg)
      hI (fun _ h => h) hJ hJI
      ((hierarchy_iff_recursion hZF Sat C A f I).mp hf)
      ((hierarchy_iff_recursion hZF Sat C A g J).mp hg)

noncomputable def hierarchy (hZF : ZFModel E) (Sat : Formula 3) (C A I : M)
    (hI : IsOrdinal E I) : M :=
  Classical.choose (exists_unique_hierarchy hZF Sat C A hI)

theorem isHierarchy_hierarchy (hZF : ZFModel E) (Sat : Formula 3) (C A I : M)
    (hI : IsOrdinal E I) : IsHierarchy E Sat C A (hierarchy hZF Sat C A I hI) I :=
  (Classical.choose_spec (exists_unique_hierarchy hZF Sat C A hI)).1

theorem isHierarchy_iff_eq (hZF : ZFModel E) (Sat : Formula 3) (C A I : M)
    (hI : IsOrdinal E I) (f : M) :
    IsHierarchy E Sat C A f I ↔ f = hierarchy hZF Sat C A I hI :=
  ⟨fun hf => hierarchy_unique hZF hI hf (isHierarchy_hierarchy hZF Sat C A I hI),
    fun h => h.symm ▸ isHierarchy_hierarchy hZF Sat C A I hI⟩

theorem hierarchy_restrict_eq (hZF : ZFModel E) (Sat : Formula 3) (C A : M)
    {I J : M} (hI : IsOrdinal E I) (hJ : IsOrdinal E J) (hJI : Subset E J I) :
    restrict hZF (hierarchy hZF Sat C A I hI) J = hierarchy hZF Sat C A J hJ :=
  hierarchy_unique hZF hJ
    (hierarchy_restrict hZF hJ hJI (isHierarchy_hierarchy hZF Sat C A I hI))
    (isHierarchy_hierarchy hZF Sat C A J hJ)

/-- A stage is a value of an actual hierarchy through its index. -/
def IsLevel (E : M → M → Prop) (Sat : Formula 3) (C A α V : M) : Prop :=
  IsOrdinal E α ∧ ∃ I f : M,
    IsSuccessor E I α ∧ IsHierarchy E Sat C A f I ∧ Rel E f α V

/-- One standard whole-code stage formula, with slots `[α,V,C,A]`. -/
def levelFormula (Sat : Formula 3) : Formula 4 :=
  (ordinalFormula.rename (unaryVars 0)).and
    (((successorAt 1 2).and
      ((hierarchyAt Sat 0 1 4 5).and (relAt 0 2 3))).exists_).exists_

@[simp] theorem realize_levelFormula (E : M → M → Prop) (Sat : Formula 3)
    (env : Fin 4 → M) :
    Realize E (levelFormula Sat) env ↔ IsLevel E Sat (env 2) (env 3) (env 0) (env 1) := by
  simp only [levelFormula, realize_and, realize_rename, realize_ordinalFormula,
    realize_exists, realize_successorAt, realize_hierarchyAt, realize_relAt, IsLevel]
  rfl

def levelAt {n : ℕ} (Sat : Formula 3) (α V C A : Fin n) : Formula n :=
  (levelFormula Sat).rename (fourVars α V C A)

@[simp] theorem realize_levelAt (E : M → M → Prop) {n : ℕ}
    (Sat : Formula 3) (α V C A : Fin n) (env : Fin n → M) :
    Realize E (levelAt Sat α V C A) env ↔
      IsLevel E Sat (env C) (env A) (env α) (env V) := by
  simp only [levelAt, realize_rename, realize_levelFormula]
  rfl

theorem exists_unique_level (hZF : ZFModel E) (Sat : Formula 3) (C A : M)
    {α : M} (hα : IsOrdinal E α) : ∃! V : M, IsLevel E Sat C A α V := by
  obtain ⟨f, hf, _⟩ := exists_unique_hierarchy hZF Sat C A (isOrdinal_succ hZF hα)
  obtain ⟨V, hV⟩ := hf.1.2.2 α ((mem_succ hZF α α).mpr (Or.inr rfl))
  refine ⟨V, ⟨hα, succ hZF α, f, fun x => mem_succ hZF x α, hf, hV⟩, ?_⟩
  rintro W ⟨_, I, g, hI, hg, hW⟩
  have hIeq := (isSuccessor_iff hZF I α).mp hI
  subst I
  exact hierarchies_agree hZF (isOrdinal_succ hZF hα) (isOrdinal_succ hZF hα)
    hg hf α W V hW hV

theorem level_unique (hZF : ZFModel E) {Sat : Formula 3} {C A α V W : M}
    (hV : IsLevel E Sat C A α V) (hW : IsLevel E Sat C A α W) : V = W := by
  obtain ⟨B, _, hu⟩ := exists_unique_level hZF Sat C A hV.1
  exact (hu V hV).trans (hu W hW).symm

noncomputable def level (hZF : ZFModel E) (Sat : Formula 3) (C A α : M)
    (hα : IsOrdinal E α) : M := Classical.choose (exists_unique_level hZF Sat C A hα)

theorem isLevel_level (hZF : ZFModel E) (Sat : Formula 3) (C A α : M)
    (hα : IsOrdinal E α) : IsLevel E Sat C A α (level hZF Sat C A α hα) :=
  (Classical.choose_spec (exists_unique_level hZF Sat C A hα)).1

theorem isLevel_iff_eq (hZF : ZFModel E) (Sat : Formula 3) (C A : M)
    {α : M} (hα : IsOrdinal E α) (V : M) :
    IsLevel E Sat C A α V ↔ V = level hZF Sat C A α hα :=
  ⟨fun hV => level_unique hZF hV (isLevel_level hZF Sat C A α hα),
    fun h => h.symm ▸ isLevel_level hZF Sat C A α hα⟩

theorem isLevel_of_hierarchy (hZF : ZFModel E) {Sat : Formula 3} {C A I f α V : M}
    (hI : IsOrdinal E I) (hf : IsHierarchy E Sat C A f I)
    (hαI : E α I) (hαV : Rel E f α V) : IsLevel E Sat C A α V := by
  have hα := isOrdinal_of_mem hI hαI
  have hsub := InternalTransfiniteRecursion.successor_subset hZF hI hαI
  refine ⟨hα, succ hZF α, restrict hZF f (succ hZF α),
    fun x => mem_succ hZF x α,
    hierarchy_restrict hZF (isOrdinal_succ hZF hα) hsub hf, ?_⟩
  exact (rel_restrict hZF f (succ hZF α) α V).mpr
    ⟨hαV, (mem_succ hZF α α).mpr (Or.inr rfl)⟩

theorem hierarchy_value_eq_level (hZF : ZFModel E) {Sat : Formula 3}
    {C A I f α V : M} (hI : IsOrdinal E I) (hf : IsHierarchy E Sat C A f I)
    (hαI : E α I) (hαV : Rel E f α V) :
    V = level hZF Sat C A α (isOrdinal_of_mem hI hαI) :=
  (isLevel_iff_eq hZF Sat C A _ V).mp (isLevel_of_hierarchy hZF hI hf hαI hαV)

theorem hierarchy_rel_iff_level (hZF : ZFModel E) {Sat : Formula 3}
    {C A I f α V : M} (hI : IsOrdinal E I) (hf : IsHierarchy E Sat C A f I)
    (hαI : E α I) : Rel E f α V ↔ IsLevel E Sat C A α V := by
  constructor
  · exact isLevel_of_hierarchy hZF hI hf hαI
  · intro hV
    obtain ⟨W, hW⟩ := hf.1.2.2 α hαI
    have heq := level_unique hZF (isLevel_of_hierarchy hZF hI hf hαI hW) hV
    exact heq ▸ hW

/-- A level satisfies its stage rule against any actual coherent earlier history. -/
theorem isLevel_next (hZF : ZFModel E) {Sat : Formula 3} {C A α f V : M}
    (hV : IsLevel E Sat C A α V) (hf : IsHierarchy E Sat C A f α) :
    Next E Sat C A α f V := by
  obtain ⟨hα, I, g, hI, hg, hαV⟩ := hV
  have hIeq := (isSuccessor_iff hZF I α).mp hI
  subst I
  have hself : E α (succ hZF α) := (mem_succ hZF α α).mpr (Or.inr rfl)
  have hnext := (next_restrict_iff hZF Sat C A α g V).mpr (hg.2 α hself V hαV)
  have hsub : Subset E α (succ hZF α) :=
    fun x hx => (mem_succ hZF x α).mpr (Or.inl hx)
  have heq : restrict hZF g α = f :=
    hierarchy_unique hZF hα (hierarchy_restrict hZF hα hsub hg) hf
  exact heq ▸ hnext

theorem isLevel_iff_next (hZF : ZFModel E) {Sat : Formula 3} {C A α f V : M}
    (hα : IsOrdinal E α) (hf : IsHierarchy E Sat C A f α) :
    IsLevel E Sat C A α V ↔ Next E Sat C A α f V := by
  constructor
  · exact fun hV => isLevel_next hZF hV hf
  · intro hV
    obtain ⟨W, hW, _⟩ := exists_unique_level hZF Sat C A hα
    obtain ⟨Y, _, hu⟩ := exists_unique_next hZF Sat C A hα hf.1
    have heq : V = W := (hu V hV).trans (hu W (isLevel_next hZF hW hf)).symm
    exact heq.symm ▸ hW

/-- Exact zero-stage equation, in raw definable predicates. -/
theorem isLevel_zero_iff (hZF : ZFModel E) (Sat : Formula 3) (C A V : M) :
    IsLevel E Sat C A (empty hZF) V ↔ IsBase E A V :=
  (isLevel_iff_next hZF (isOrdinal_empty hZF)
    (isHierarchy_hierarchy hZF Sat C A (empty hZF) (isOrdinal_empty hZF))).trans
    (next_empty_iff (fun x => mem_empty hZF x))

theorem isLevel_zero (hZF : ZFModel E) (Sat : Formula 3) (C A : M) :
    IsLevel E Sat C A (empty hZF) (transitiveClosure hZF (singleton hZF A)) :=
  (isLevel_zero_iff hZF Sat C A _).mpr ((isBase_iff_eq hZF A _).mpr rfl)

theorem level_zero (hZF : ZFModel E) (Sat : Formula 3) (C A : M) :
    level hZF Sat C A (empty hZF) (isOrdinal_empty hZF) =
      transitiveClosure hZF (singleton hZF A) :=
  (isBase_iff_eq hZF A _).mp ((isLevel_zero_iff hZF Sat C A _).mp
    (isLevel_level hZF Sat C A (empty hZF) (isOrdinal_empty hZF)))

/-- Exact successor-stage equation, independent of the chosen hierarchy graph. -/
theorem isDefSat_of_levels (hZF : ZFModel E) {Sat : Formula 3} {C A α V W : M}
    (hV : IsLevel E Sat C A α V) (hW : IsLevel E Sat C A (succ hZF α) W) :
    IsDefSat E Sat C V W := by
  let f := hierarchy hZF Sat C A (succ hZF α) (isOrdinal_succ hZF hV.1)
  have hf : IsHierarchy E Sat C A f (succ hZF α) :=
    isHierarchy_hierarchy hZF Sat C A (succ hZF α) (isOrdinal_succ hZF hV.1)
  have hαf : Rel E f α V :=
    (hierarchy_rel_iff_level hZF (isOrdinal_succ hZF hV.1) hf
      ((mem_succ hZF α α).mpr (Or.inr rfl))).mpr hV
  exact (next_successor_iff hZF hV.1 (fun x => mem_succ hZF x α)
    hf.1.2.1 hαf).mp (isLevel_next hZF hW hf)

theorem isLevel_successor_iff (hZF : ZFModel E) {Sat : Formula 3} {C A α V : M}
    (hV : IsLevel E Sat C A α V) (W : M) :
    IsLevel E Sat C A (succ hZF α) W ↔ IsDefSat E Sat C V W := by
  constructor
  · exact isDefSat_of_levels hZF hV
  · intro hW
    obtain ⟨Z, hZ, _⟩ := exists_unique_level hZF Sat C A (isOrdinal_succ hZF hV.1)
    have heq : W = Z := ((isDefSat_iff_eq hZF Sat C V W).mp hW).trans
      ((isDefSat_iff_eq hZF Sat C V Z).mp (isDefSat_of_levels hZF hV hZ)).symm
    exact heq.symm ▸ hZ

theorem isLevel_successor (hZF : ZFModel E) {Sat : Formula 3} {C A α V : M}
    (hV : IsLevel E Sat C A α V) :
    IsLevel E Sat C A (succ hZF α) (defSat hZF Sat C V) :=
  (isLevel_successor_iff hZF hV _).mpr (defSat_isDefSat hZF Sat C V)

theorem level_successor (hZF : ZFModel E) (Sat : Formula 3) (C A : M)
    {α : M} (hα : IsOrdinal E α) :
    level hZF Sat C A (succ hZF α) (isOrdinal_succ hZF hα) =
      defSat hZF Sat C (level hZF Sat C A α hα) :=
  (isDefSat_iff_eq hZF Sat C _ _).mp
    (isDefSat_of_levels hZF (isLevel_level hZF Sat C A α hα)
      (isLevel_level hZF Sat C A (succ hZF α) (isOrdinal_succ hZF hα)))

/-- Exact nonzero-limit equation against any actual earlier hierarchy. -/
theorem isLevel_limit_iff (hZF : ZFModel E) {Sat : Formula 3} {C A δ f V : M}
    (hδ : IsLimit E δ) (hf : IsHierarchy E Sat C A f δ) :
    IsLevel E Sat C A δ V ↔ IsHistoryUnion E δ f V :=
  (isLevel_iff_next hZF hδ.1 hf).trans (next_limit_iff hδ.2)

theorem isLevel_limit_mem_iff (hZF : ZFModel E) {Sat : Formula 3} {C A δ V : M}
    (hδ : IsLimit E δ) (hV : IsLevel E Sat C A δ V) (x : M) :
    E x V ↔ ∃ β : M, E β δ ∧ ∃ W : M, IsLevel E Sat C A β W ∧ E x W := by
  let f := hierarchy hZF Sat C A δ hδ.1
  have hf : IsHierarchy E Sat C A f δ := isHierarchy_hierarchy hZF Sat C A δ hδ.1
  have hu := (isLevel_limit_iff hZF hδ hf).mp hV
  rw [hu x]
  constructor
  · rintro ⟨β, hβ, W, hW, hxW⟩
    exact ⟨β, hβ, W, isLevel_of_hierarchy hZF hδ.1 hf hβ hW, hxW⟩
  · rintro ⟨β, hβ, W, hW, hxW⟩
    exact ⟨β, hβ, W, (hierarchy_rel_iff_level hZF hδ.1 hf hβ).mpr hW, hxW⟩

theorem mem_level_limit (hZF : ZFModel E) (Sat : Formula 3) (C A : M)
    {δ : M} (hδ : IsLimit E δ) (x : M) :
    E x (level hZF Sat C A δ hδ.1) ↔
      ∃ β : M, E β δ ∧ ∃ W : M, IsLevel E Sat C A β W ∧ E x W :=
  isLevel_limit_mem_iff hZF hδ (isLevel_level hZF Sat C A δ hδ.1) x

/-- The limit is the union of an actual internal range, not an external family. -/
theorem isLevel_limit_union_range (hZF : ZFModel E) {Sat : Formula 3}
    {C A δ f R : M} (hδ : IsLimit E δ) (hf : IsHierarchy E Sat C A f δ)
    (hR : InternalRelationOperations.IsRange E R f) :
    IsLevel E Sat C A δ (union hZF R) :=
  (isLevel_limit_iff hZF hδ hf).mpr (isHistoryUnion_union_range hZF hf.1 hR)

theorem level_limit_eq_union_range (hZF : ZFModel E) {Sat : Formula 3}
    {C A δ f R : M} (hδ : IsLimit E δ) (hf : IsHierarchy E Sat C A f δ)
    (hR : InternalRelationOperations.IsRange E R f) :
    level hZF Sat C A δ hδ.1 = union hZF R :=
  level_unique hZF (isLevel_level hZF Sat C A δ hδ.1)
    (isLevel_limit_union_range hZF hδ hf hR)

theorem level_limit (hZF : ZFModel E) (Sat : Formula 3) (C A : M)
    {δ : M} (hδ : IsLimit E δ) :
    level hZF Sat C A δ hδ.1 =
      union hZF (fullRange hZF (isHierarchy_hierarchy hZF Sat C A δ hδ.1).1) :=
  level_limit_eq_union_range hZF hδ (isHierarchy_hierarchy hZF Sat C A δ hδ.1)
    (isRange_fullRange hZF (isHierarchy_hierarchy hZF Sat C A δ hδ.1).1)

end Boffa.InternalDefinabilityHierarchy
