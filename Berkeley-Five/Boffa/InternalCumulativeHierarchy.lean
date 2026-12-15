import Boffa.InternalUnboundedFunctions
import Boffa.InternalBoundedRecursion
import Boffa.InternalInduction
import Boffa.InternalOmega
import Boffa.InternalTransfiniteRecursion

/-!
# The actual internal cumulative hierarchy

The uniform recursion rule is V_i = union of P(V_j) for j in i. Every
history and stage is an actual ground object. The rule has one standard
first-order formula, with its totality proved from Separation and the
actual range of the supplied history. No ambient ordinal recursion or
external well-foundedness is used.
-/

namespace Boffa.InternalCumulativeHierarchy

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionRestrictions InternalUnboundedFunctions InternalOrdinals
  InternalBoundedRecursion

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The uniform cumulative step: the union of all preceding power sets. -/
def Next (E : M → M → Prop) (i g y : M) : Prop :=
  ∀ x : M, E x y ↔ ∃ j : M, E j i ∧ ∃ a : M, Rel E g j a ∧ Subset E x a

/-- Slots `[x,i,g]`. -/
def nextMemberFormula : Formula 3 :=
  ((Formula.member 0 2).and
    (((relAt 4 1 0).and (subsetFormula.rename (binaryVars 2 0))).exists_)).exists_

@[simp] theorem realize_nextMemberFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E nextMemberFormula env ↔
      ∃ j : M, E j (env 1) ∧ ∃ a : M, Rel E (env 2) j a ∧ Subset E (env 0) a := by
  simp only [nextMemberFormula, realize_exists, realize_and, Realize,
    realize_relAt, realize_rename, realize_subsetFormula]
  rfl

/-- Slots `[i,g,y]`, matching the general recursion's step convention. -/
def nextFormula : Formula 3 :=
  .all ((Formula.member 0 3).iff
    (nextMemberFormula.rename (ternaryVars 0 1 2)))

@[simp] theorem realize_nextFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E nextFormula env ↔ Next E (env 0) (env 1) (env 2) := by
  simp only [nextFormula, Realize, realize_iff, realize_rename,
    realize_nextMemberFormula, Next]
  rfl

def nextAt {n : ℕ} (i g y : Fin n) : Formula n :=
  nextFormula.rename (ternaryVars i g y)

@[simp] theorem realize_nextAt (E : M → M → Prop) {n : ℕ}
    (i g y : Fin n) (env : Fin n → M) :
    Realize E (nextAt i g y) env ↔ Next E (env i) (env g) (env y) := by
  simp only [nextAt, realize_rename, realize_nextFormula]
  rfl

theorem next_unique (hZF : ZFModel E) {i g y z : M}
    (hy : Next E i g y) (hz : Next E i g z) : y = z :=
  hZF.extensionality y z (fun x => (hy x).trans (hz x).symm)

/-- The power of the union of the history range bounds every subset of
one of its values. Separation therefore constructs the next stage. -/
theorem exists_unique_next (hZF : ZFModel E) {i g : M}
    (hg : IsFunctionOn E g i) : ∃! y : M, Next E i g y := by
  obtain ⟨R, hR⟩ := exists_fullRange hZF hg
  obtain ⟨y, hy⟩ := hZF.separation 2 nextMemberFormula (params2 i g)
    (power hZF (union hZF R))
  have hnext : Next E i g y := by
    intro x
    rw [hy x, realize_nextMemberFormula]
    change (E x (power hZF (union hZF R)) ∧
      (∃ j : M, E j i ∧ ∃ a : M, Rel E g j a ∧ Subset E x a)) ↔ _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨j, _, a, hja, hxa⟩ := h
      apply (mem_power hZF x (union hZF R)).mpr
      intro z hz
      exact (mem_union hZF z R).mpr ⟨a, (hR a).mpr ⟨j, hja⟩, hxa z hz⟩
  exact ⟨y, hnext, fun z hz => next_unique hZF hz hnext⟩

def IsHierarchy (E : M → M → Prop) (f I : M) : Prop :=
  IsFunctionOn E f I ∧ ∀ i : M, E i I → ∀ y : M, Rel E f i y → Next E i f y

/-- Slots `[f,I]`. -/
def hierarchyFormula : Formula 2 :=
  functionOnFormula.and
    (.all ((Formula.member 0 2).implies
      (.all ((relAt 2 1 0).implies (nextAt 1 2 0)))))

@[simp] theorem realize_hierarchyFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E hierarchyFormula env ↔ IsHierarchy E (env 0) (env 1) := by
  simp only [hierarchyFormula, realize_and, realize_functionOnFormula,
    Realize, realize_relAt, realize_nextAt, IsHierarchy]
  rfl

def hierarchyAt {n : ℕ} (f I : Fin n) : Formula n :=
  hierarchyFormula.rename (binaryVars f I)

@[simp] theorem realize_hierarchyAt (E : M → M → Prop) {n : ℕ}
    (f I : Fin n) (env : Fin n → M) :
    Realize E (hierarchyAt f I) env ↔ IsHierarchy E (env f) (env I) := by
  simp only [hierarchyAt, realize_rename, realize_hierarchyFormula]
  rfl

theorem next_restrict_iff (hZF : ZFModel E) (i f y : M) :
    Next E i (restrict hZF f i) y ↔ Next E i f y := by
  constructor
  · intro h x
    rw [h x]
    constructor
    · rintro ⟨j, hj, a, hja, hxa⟩
      exact ⟨j, hj, a, ((rel_restrict hZF f i j a).mp hja).1, hxa⟩
    · rintro ⟨j, hj, a, hja, hxa⟩
      exact ⟨j, hj, a, (rel_restrict hZF f i j a).mpr ⟨hja, hj⟩, hxa⟩
  · intro h x
    rw [h x]
    constructor
    · rintro ⟨j, hj, a, hja, hxa⟩
      exact ⟨j, hj, a, (rel_restrict hZF f i j a).mpr ⟨hja, hj⟩, hxa⟩
    · rintro ⟨j, hj, a, hja, hxa⟩
      exact ⟨j, hj, a, ((rel_restrict hZF f i j a).mp hja).1, hxa⟩

theorem hierarchy_iff_recurrence (hZF : ZFModel E) (f I : M) :
    IsHierarchy E f I ↔ IsFunctionOn E f I ∧
      Recurrence E nextFormula Fin.elim0 I f := by
  rw [recurrence_iff_restrict hZF nextFormula Fin.elim0 I f]
  constructor
  · rintro ⟨hf, hr⟩
    refine ⟨hf, ?_⟩
    intro i y hi hiy
    apply (realize_nextFormula E _).mpr
    exact (next_restrict_iff hZF i f y).mpr (hr i hi y hiy)
  · rintro ⟨hf, hr⟩
    refine ⟨hf, ?_⟩
    intro i hi y hiy
    exact (next_restrict_iff hZF i f y).mp
      ((realize_nextFormula E _).mp (hr i y hi hiy))

theorem hierarchy_restrict (hZF : ZFModel E) {f I J : M}
    (_hI : IsOrdinal E I) (hJ : IsOrdinal E J) (hJI : Subset E J I)
    (hf : IsHierarchy E f I) : IsHierarchy E (restrict hZF f J) J := by
  refine ⟨functionOn_restrict hZF hf.1 hJI, ?_⟩
  intro i hi y hiy x
  have hiy' := ((rel_restrict hZF f J i y).mp hiy).1
  rw [hf.2 i (hJI i hi) y hiy' x]
  constructor
  · rintro ⟨j, hj, a, hja, hxa⟩
    exact ⟨j, hj, a, (rel_restrict hZF f J j a).mpr ⟨hja, hJ.1 i hi j hj⟩, hxa⟩
  · rintro ⟨j, hj, a, hja, hxa⟩
    exact ⟨j, hj, a, ((rel_restrict hZF f J j a).mp hja).1, hxa⟩

theorem next_step_total (hZF : ZFModel E) (i g : M)
    (hg : IsFunctionOn E g i) :
    ∃! y : M, Step E nextFormula Fin.elim0 i g y := by
  obtain ⟨y, hy, hu⟩ := exists_unique_next hZF hg
  exact ⟨y, (realize_nextFormula E _).mpr hy,
    fun z hz => hu z ((realize_nextFormula E _).mp hz)⟩

theorem exists_unique_hierarchy (hZF : ZFModel E) {I : M}
    (hI : IsOrdinal E I) : ∃! f : M, IsHierarchy E f I := by
  obtain ⟨f, hf, hu⟩ := InternalTransfiniteRecursion.exists_unique_recursion
    hZF hI nextFormula Fin.elim0 (fun i _ g hg => next_step_total hZF i g hg)
  exact ⟨f, (hierarchy_iff_recurrence hZF f I).mpr hf,
    fun g hg => hu g ((hierarchy_iff_recurrence hZF g I).mp hg)⟩

theorem hierarchy_unique (hZF : ZFModel E) {I f g : M}
    (hI : IsOrdinal E I) (hf : IsHierarchy E f I) (hg : IsHierarchy E g I) : f = g := by
  obtain ⟨a, _, hu⟩ := exists_unique_hierarchy hZF hI
  exact (hu f hf).trans (hu g hg).symm

theorem hierarchies_agree (hZF : ZFModel E) {I J f g : M}
    (hI : IsOrdinal E I) (hJ : IsOrdinal E J)
    (hf : IsHierarchy E f I) (hg : IsHierarchy E g J) :
    ∀ i x y : M, Rel E f i x → Rel E g i y → x = y := by
  rcases ordinal_subset_total hZF hI hJ with hIJ | hJI
  · exact InternalTransfiniteRecursion.recursions_agree hZF hJ
      (fun i _ g hg => next_step_total hZF i g hg)
      hI hIJ hJ (fun _ h => h)
      ((hierarchy_iff_recurrence hZF f I).mp hf)
      ((hierarchy_iff_recurrence hZF g J).mp hg)
  · exact InternalTransfiniteRecursion.recursions_agree hZF hI
      (fun i _ g hg => next_step_total hZF i g hg)
      hI (fun _ h => h) hJ hJI
      ((hierarchy_iff_recurrence hZF f I).mp hf)
      ((hierarchy_iff_recurrence hZF g J).mp hg)

/-- A stage is the value at alpha of an actual hierarchy through alpha. -/
def IsLevel (E : M → M → Prop) (α V : M) : Prop :=
  IsOrdinal E α ∧ ∃ I f : M,
    InternalOmega.IsSuccessor E I α ∧ IsHierarchy E f I ∧ Rel E f α V

/-- Slots `[alpha,V]`. -/
def levelFormula : Formula 2 :=
  (ordinalFormula.rename (unaryVars 0)).and
    (((InternalOmega.successorAt 1 2).and
      ((hierarchyAt 0 1).and (relAt 0 2 3))).exists_).exists_

@[simp] theorem realize_levelFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E levelFormula env ↔ IsLevel E (env 0) (env 1) := by
  simp only [levelFormula, realize_and, realize_rename, realize_ordinalFormula,
    realize_exists, InternalOmega.realize_successorAt, realize_hierarchyAt,
    realize_relAt, IsLevel]
  rfl

def levelAt {n : ℕ} (α V : Fin n) : Formula n :=
  levelFormula.rename (binaryVars α V)

@[simp] theorem realize_levelAt (E : M → M → Prop) {n : ℕ}
    (α V : Fin n) (env : Fin n → M) :
    Realize E (levelAt α V) env ↔ IsLevel E (env α) (env V) := by
  simp only [levelAt, realize_rename, realize_levelFormula]
  rfl

theorem exists_unique_level (hZF : ZFModel E) {α : M}
    (hα : IsOrdinal E α) : ∃! V : M, IsLevel E α V := by
  obtain ⟨f, hf, _⟩ := exists_unique_hierarchy hZF (isOrdinal_succ hZF hα)
  obtain ⟨V, hV⟩ := hf.1.2.2 α ((mem_succ hZF α α).mpr (Or.inr rfl))
  refine ⟨V, ⟨hα, succ hZF α, f, fun x => mem_succ hZF x α, hf, hV⟩, ?_⟩
  rintro W ⟨_, I, g, hI, hg, hW⟩
  have hIeq := (InternalOmega.isSuccessor_iff hZF I α).mp hI
  subst I
  exact hierarchies_agree hZF (isOrdinal_succ hZF hα) (isOrdinal_succ hZF hα)
    hg hf α W V hW hV

theorem level_unique (hZF : ZFModel E) {α V W : M}
    (hV : IsLevel E α V) (hW : IsLevel E α W) : V = W := by
  obtain ⟨A, _, hu⟩ := exists_unique_level hZF hV.1
  exact (hu V hV).trans (hu W hW).symm

noncomputable def level (hZF : ZFModel E) (α : M) (hα : IsOrdinal E α) : M :=
  Classical.choose (exists_unique_level hZF hα)

theorem isLevel_level (hZF : ZFModel E) (α : M) (hα : IsOrdinal E α) :
    IsLevel E α (level hZF α hα) :=
  (Classical.choose_spec (exists_unique_level hZF hα)).1

theorem isLevel_iff_eq (hZF : ZFModel E) {α : M} (hα : IsOrdinal E α) (V : M) :
    IsLevel E α V ↔ V = level hZF α hα :=
  ⟨fun hV => level_unique hZF hV (isLevel_level hZF α hα),
    fun h => h.symm ▸ isLevel_level hZF α hα⟩

/-- Every value in a hierarchy is its uniquely specified cumulative stage. -/
theorem isLevel_of_hierarchy (hZF : ZFModel E) {I f α V : M}
    (hI : IsOrdinal E I) (hf : IsHierarchy E f I)
    (hαI : E α I) (hαV : Rel E f α V) : IsLevel E α V := by
  have hα := isOrdinal_of_mem hI hαI
  have hsuccsub : Subset E (succ hZF α) I := by
    intro x hx
    rcases (mem_succ hZF x α).mp hx with hx | rfl
    · exact hI.1 α hαI x hx
    · exact hαI
  refine ⟨hα, succ hZF α, restrict hZF f (succ hZF α),
    fun x => mem_succ hZF x α,
    hierarchy_restrict hZF hI (isOrdinal_succ hZF hα) hsuccsub hf, ?_⟩
  exact (rel_restrict hZF f (succ hZF α) α V).mpr
    ⟨hαV, (mem_succ hZF α α).mpr (Or.inr rfl)⟩

theorem hierarchy_value_eq_level (hZF : ZFModel E) {I f α V : M}
    (hI : IsOrdinal E I) (hf : IsHierarchy E f I)
    (hαI : E α I) (hαV : Rel E f α V) :
    V = level hZF α (isOrdinal_of_mem hI hαI) :=
  (isLevel_iff_eq hZF _ V).mp (isLevel_of_hierarchy hZF hI hf hαI hαV)

end Boffa.InternalCumulativeHierarchy
