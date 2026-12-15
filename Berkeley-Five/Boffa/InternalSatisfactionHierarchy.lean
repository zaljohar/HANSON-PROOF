import Boffa.InternalDefinabilityHierarchy
import Boffa.InternalSetDefinability

/-!
# The concrete internal program-definability hierarchy

The satisfaction formula and complete actual program-code set are fixed
constructions. The only free model parameters of the level predicate are
the index, the stage, and the starting set. Unique actual hierarchy graphs
and stages exist on every internal ordinal, by the previously established
internal recursion theorem.

The equations are `L_0 = TC({A})`, `L_(alpha+1) = Def(L_alpha)`, and union
at nonzero limits. Concrete Def laws prove that the stages are transitive
and increasing by induction on standard formulas inside the model.

These are stages of the concrete instruction-program semantics. An
identification with another particular Goedel coding convention or a
manuscript term representation is not asserted here.
-/

namespace Boffa.InternalSatisfactionHierarchy

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionRestrictions InternalUnboundedFunctions InternalOrdinals
  InternalOmega InternalTransitiveClosure InternalFormulaCodes InternalSetDefinability

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A hierarchy with the unique actual set of all concrete program codes. -/
def IsHierarchy (E : M → M → Prop) (A f I : M) : Prop :=
  ∃ C : M, IsCodes E C ∧
    InternalDefinabilityHierarchy.IsHierarchy E InternalSetSatisfaction.satFormula C A f I

/-- Slots `[f,I,A]`; neither Sat nor the code set is a free parameter. -/
def hierarchyFormula : Formula 3 :=
  ((codesAt 0).and
    (InternalDefinabilityHierarchy.hierarchyAt InternalSetSatisfaction.satFormula 1 2 0 3)).exists_

@[simp] theorem realize_hierarchyFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E hierarchyFormula env ↔ IsHierarchy E (env 2) (env 0) (env 1) := by
  simp only [hierarchyFormula, realize_exists, realize_and, realize_codesAt,
    InternalDefinabilityHierarchy.realize_hierarchyAt, IsHierarchy]
  rfl

def hierarchyAt {n : ℕ} (f I A : Fin n) : Formula n :=
  hierarchyFormula.rename (ternaryVars f I A)

@[simp] theorem realize_hierarchyAt (E : M → M → Prop) {n : ℕ}
    (f I A : Fin n) (env : Fin n → M) :
    Realize E (hierarchyAt f I A) env ↔ IsHierarchy E (env A) (env f) (env I) := by
  simp only [hierarchyAt, realize_rename, realize_hierarchyFormula]
  rfl

theorem isHierarchy_iff (hZF : ZFModel E) (A f I : M) :
    IsHierarchy E A f I ↔
      InternalDefinabilityHierarchy.IsHierarchy E InternalSetSatisfaction.satFormula
        (codes hZF) A f I := by
  constructor
  · rintro ⟨C, hC, hf⟩
    have heq := (isCodes_iff_eq hZF C).mp hC
    exact heq ▸ hf
  · exact fun hf => ⟨codes hZF, codes_isCodes hZF, hf⟩

theorem exists_unique_hierarchy (hZF : ZFModel E) (A : M) {I : M}
    (hI : IsOrdinal E I) : ∃! f : M, IsHierarchy E A f I := by
  obtain ⟨f, hf, hu⟩ := InternalDefinabilityHierarchy.exists_unique_hierarchy
    hZF InternalSetSatisfaction.satFormula (codes hZF) A hI
  exact ⟨f, (isHierarchy_iff hZF A f I).mpr hf,
    fun g hg => hu g ((isHierarchy_iff hZF A g I).mp hg)⟩

theorem hierarchy_unique (hZF : ZFModel E) {A I f g : M} (hI : IsOrdinal E I)
    (hf : IsHierarchy E A f I) (hg : IsHierarchy E A g I) : f = g :=
  InternalDefinabilityHierarchy.hierarchy_unique hZF hI
    ((isHierarchy_iff hZF A f I).mp hf) ((isHierarchy_iff hZF A g I).mp hg)

theorem hierarchy_function (hZF : ZFModel E) {A I f : M}
    (hf : IsHierarchy E A f I) : IsFunctionOn E f I :=
  ((isHierarchy_iff hZF A f I).mp hf).1

theorem hierarchy_restrict (hZF : ZFModel E) {A f I J : M}
    (hJ : IsOrdinal E J) (hJI : Subset E J I) (hf : IsHierarchy E A f I) :
    IsHierarchy E A (restrict hZF f J) J :=
  (isHierarchy_iff hZF A _ J).mpr
    (InternalDefinabilityHierarchy.hierarchy_restrict hZF hJ hJI
      ((isHierarchy_iff hZF A f I).mp hf))

theorem hierarchies_agree (hZF : ZFModel E) {A I J f g : M}
    (hI : IsOrdinal E I) (hJ : IsOrdinal E J)
    (hf : IsHierarchy E A f I) (hg : IsHierarchy E A g J) :
    ∀ i x y : M, Rel E f i x → Rel E g i y → x = y :=
  InternalDefinabilityHierarchy.hierarchies_agree hZF hI hJ
    ((isHierarchy_iff hZF A f I).mp hf) ((isHierarchy_iff hZF A g J).mp hg)

noncomputable def hierarchy (hZF : ZFModel E) (A I : M) (hI : IsOrdinal E I) : M :=
  InternalDefinabilityHierarchy.hierarchy hZF InternalSetSatisfaction.satFormula (codes hZF) A I hI

theorem isHierarchy_hierarchy (hZF : ZFModel E) (A I : M) (hI : IsOrdinal E I) :
    IsHierarchy E A (hierarchy hZF A I hI) I :=
  (isHierarchy_iff hZF A _ I).mpr
    (InternalDefinabilityHierarchy.isHierarchy_hierarchy hZF InternalSetSatisfaction.satFormula
      (codes hZF) A I hI)

theorem hierarchy_restrict_eq (hZF : ZFModel E) (A : M) {I J : M}
    (hI : IsOrdinal E I) (hJ : IsOrdinal E J) (hJI : Subset E J I) :
    restrict hZF (hierarchy hZF A I hI) J = hierarchy hZF A J hJ :=
  InternalDefinabilityHierarchy.hierarchy_restrict_eq hZF InternalSetSatisfaction.satFormula
    (codes hZF) A hI hJ hJI

/-- A concrete stage; the code set is internally specified, not supplied. -/
def IsLevel (E : M → M → Prop) (A α V : M) : Prop :=
  ∃ C : M, IsCodes E C ∧
    InternalDefinabilityHierarchy.IsLevel E InternalSetSatisfaction.satFormula C A α V

/-- One standard whole-code formula with precisely slots `[α,V,A]`. -/
def levelFormula : Formula 3 :=
  ((codesAt 0).and
    (InternalDefinabilityHierarchy.levelAt InternalSetSatisfaction.satFormula 1 2 0 3)).exists_

@[simp] theorem realize_levelFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E levelFormula env ↔ IsLevel E (env 2) (env 0) (env 1) := by
  simp only [levelFormula, realize_exists, realize_and, realize_codesAt,
    InternalDefinabilityHierarchy.realize_levelAt, IsLevel]
  rfl

def levelAt {n : ℕ} (α V A : Fin n) : Formula n :=
  levelFormula.rename (ternaryVars α V A)

@[simp] theorem realize_levelAt (E : M → M → Prop) {n : ℕ}
    (α V A : Fin n) (env : Fin n → M) :
    Realize E (levelAt α V A) env ↔ IsLevel E (env A) (env α) (env V) := by
  simp only [levelAt, realize_rename, realize_levelFormula]
  rfl

theorem isLevel_iff (hZF : ZFModel E) (A α V : M) :
    IsLevel E A α V ↔
      InternalDefinabilityHierarchy.IsLevel E InternalSetSatisfaction.satFormula
        (codes hZF) A α V := by
  constructor
  · rintro ⟨C, hC, hV⟩
    have heq := (isCodes_iff_eq hZF C).mp hC
    exact heq ▸ hV
  · exact fun hV => ⟨codes hZF, codes_isCodes hZF, hV⟩

theorem isOrdinal_of_isLevel {A α V : M} (hV : IsLevel E A α V) : IsOrdinal E α := by
  obtain ⟨_, _, h⟩ := hV
  exact h.1

theorem exists_unique_level (hZF : ZFModel E) (A : M) {α : M}
    (hα : IsOrdinal E α) : ∃! V : M, IsLevel E A α V := by
  obtain ⟨V, hV, hu⟩ := InternalDefinabilityHierarchy.exists_unique_level
    hZF InternalSetSatisfaction.satFormula (codes hZF) A hα
  exact ⟨V, (isLevel_iff hZF A α V).mpr hV,
    fun W hW => hu W ((isLevel_iff hZF A α W).mp hW)⟩

theorem level_unique (hZF : ZFModel E) {A α V W : M}
    (hV : IsLevel E A α V) (hW : IsLevel E A α W) : V = W :=
  InternalDefinabilityHierarchy.level_unique hZF
    ((isLevel_iff hZF A α V).mp hV) ((isLevel_iff hZF A α W).mp hW)

noncomputable def level (hZF : ZFModel E) (A α : M) (hα : IsOrdinal E α) : M :=
  InternalDefinabilityHierarchy.level hZF InternalSetSatisfaction.satFormula (codes hZF) A α hα

theorem isLevel_level (hZF : ZFModel E) (A α : M) (hα : IsOrdinal E α) :
    IsLevel E A α (level hZF A α hα) :=
  (isLevel_iff hZF A α _).mpr (InternalDefinabilityHierarchy.isLevel_level
    hZF InternalSetSatisfaction.satFormula (codes hZF) A α hα)

theorem isLevel_iff_eq (hZF : ZFModel E) (A : M) {α : M}
    (hα : IsOrdinal E α) (V : M) : IsLevel E A α V ↔ V = level hZF A α hα :=
  ⟨fun hV => level_unique hZF hV (isLevel_level hZF A α hα),
    fun h => h.symm ▸ isLevel_level hZF A α hα⟩

theorem hierarchy_rel_iff_level (hZF : ZFModel E) {A I f α V : M}
    (hI : IsOrdinal E I) (hf : IsHierarchy E A f I) (hαI : E α I) :
    Rel E f α V ↔ IsLevel E A α V :=
  (InternalDefinabilityHierarchy.hierarchy_rel_iff_level hZF hI
    ((isHierarchy_iff hZF A f I).mp hf) hαI).trans (isLevel_iff hZF A α V).symm

theorem isLevel_zero_iff (hZF : ZFModel E) (A V : M) :
    IsLevel E A (empty hZF) V ↔ V = transitiveClosure hZF (singleton hZF A) :=
  (isLevel_iff hZF A (empty hZF) V).trans
    ((InternalDefinabilityHierarchy.isLevel_zero_iff hZF InternalSetSatisfaction.satFormula
      (codes hZF) A V).trans (InternalDefinabilityHierarchy.isBase_iff_eq hZF A V))

theorem isLevel_zero (hZF : ZFModel E) (A : M) :
    IsLevel E A (empty hZF) (transitiveClosure hZF (singleton hZF A)) :=
  (isLevel_zero_iff hZF A _).mpr rfl

theorem level_zero (hZF : ZFModel E) (A : M) :
    level hZF A (empty hZF) (isOrdinal_empty hZF) =
      transitiveClosure hZF (singleton hZF A) :=
  InternalDefinabilityHierarchy.level_zero hZF InternalSetSatisfaction.satFormula (codes hZF) A

theorem isLevel_successor_iff (hZF : ZFModel E) {A α V : M}
    (hV : IsLevel E A α V) (W : M) :
    IsLevel E A (succ hZF α) W ↔ W = Def hZF V :=
  (isLevel_iff hZF A (succ hZF α) W).trans
    ((InternalDefinabilityHierarchy.isLevel_successor_iff hZF
      ((isLevel_iff hZF A α V).mp hV) W).trans
        (InternalDefinability.isDefSat_iff_eq hZF InternalSetSatisfaction.satFormula
          (codes hZF) V W))

theorem isLevel_successor (hZF : ZFModel E) {A α V : M} (hV : IsLevel E A α V) :
    IsLevel E A (succ hZF α) (Def hZF V) :=
  (isLevel_successor_iff hZF hV _).mpr rfl

theorem level_successor (hZF : ZFModel E) (A : M) {α : M} (hα : IsOrdinal E α) :
    level hZF A (succ hZF α) (isOrdinal_succ hZF hα) = Def hZF (level hZF A α hα) :=
  InternalDefinabilityHierarchy.level_successor hZF InternalSetSatisfaction.satFormula
    (codes hZF) A hα

theorem isLevel_limit_mem_iff (hZF : ZFModel E) {A δ V : M}
    (hδ : InternalDefinabilityHierarchy.IsLimit E δ) (hV : IsLevel E A δ V) (x : M) :
    E x V ↔ ∃ β : M, E β δ ∧ ∃ W : M, IsLevel E A β W ∧ E x W := by
  rw [InternalDefinabilityHierarchy.isLevel_limit_mem_iff hZF hδ
    ((isLevel_iff hZF A δ V).mp hV) x]
  simp only [isLevel_iff hZF]

theorem mem_level_limit (hZF : ZFModel E) (A : M) {δ : M}
    (hδ : InternalDefinabilityHierarchy.IsLimit E δ) (x : M) :
    E x (level hZF A δ hδ.1) ↔ ∃ β : M, E β δ ∧ ∃ W : M, IsLevel E A β W ∧ E x W :=
  isLevel_limit_mem_iff hZF hδ (isLevel_level hZF A δ hδ.1) x

theorem level_limit_eq_union_range (hZF : ZFModel E) {A δ f R : M}
    (hδ : InternalDefinabilityHierarchy.IsLimit E δ) (hf : IsHierarchy E A f δ)
    (hR : InternalRelationOperations.IsRange E R f) :
    level hZF A δ hδ.1 = union hZF R :=
  InternalDefinabilityHierarchy.level_limit_eq_union_range hZF hδ
    ((isHierarchy_iff hZF A f δ).mp hf) hR

/-- The standard induction predicate for transitivity, with slots `[α,A]`. -/
def transitiveLevelFormula : Formula 2 :=
  .all ((levelAt 1 0 2).implies (transitiveAt 0))

@[simp] theorem realize_transitiveLevelFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E transitiveLevelFormula env ↔
      ∀ V : M, IsLevel E (env 1) (env 0) V → Transitive E V := by
  simp only [transitiveLevelFormula, Realize, realize_levelAt, realize_transitiveAt]
  rfl

/-- Transitivity is proved by standard-formula induction in an actual ordinal. -/
theorem transitive_levels_below (hZF : ZFModel E) (A : M) {I : M}
    (hI : IsOrdinal E I) :
    ∀ i : M, E i I → ∀ V : M, IsLevel E A i V → Transitive E V := by
  classical
  have hind := InternalInduction.transitive_bound_induction hZF I
    (fun x y hx hy => hI.1 x hx y hy) transitiveLevelFormula (fun _ : Fin 1 => A) (by
      intro i _ ih
      apply (realize_transitiveLevelFormula E _).mpr
      intro V hV
      by_cases he : IsEmpty E i
      · have heq := empty_unique hZF he
        subst i
        rw [(isLevel_zero_iff hZF A V).mp hV]
        exact transitiveClosure_transitive hZF _
      · by_cases hs : ∃ j : M, IsSuccessor E i j
        · obtain ⟨j, hj⟩ := hs
          have hji := InternalDefinabilityHierarchy.successor_mem hj
          have hjo := isOrdinal_of_mem (isOrdinal_of_isLevel hV) hji
          obtain ⟨B, hB, _⟩ := exists_unique_level hZF A hjo
          have hBt : Transitive E B :=
            (realize_transitiveLevelFormula E _).mp (ih j hji) B hB
          have hi : i = succ hZF j := (isSuccessor_iff hZF i j).mp hj
          have hV' : IsLevel E A (succ hZF j) V := hi ▸ hV
          rw [(isLevel_successor_iff hZF hB V).mp hV']
          exact Def_transitive hZF hBt
        · have hlimit : InternalDefinabilityHierarchy.IsLimit E i :=
            ⟨isOrdinal_of_isLevel hV, he, hs⟩
          intro x hx y hy
          obtain ⟨j, hj, B, hB, hxB⟩ := (isLevel_limit_mem_iff hZF hlimit hV x).mp hx
          have hBt : Transitive E B :=
            (realize_transitiveLevelFormula E _).mp (ih j hj) B hB
          exact (isLevel_limit_mem_iff hZF hlimit hV y).mpr
            ⟨j, hj, B, hB, hBt x hxB y hy⟩)
  intro i hi V hV
  exact (realize_transitiveLevelFormula E _).mp (hind i hi) V hV

theorem isLevel_transitive (hZF : ZFModel E) {A α V : M} (hV : IsLevel E A α V) :
    Transitive E V :=
  transitive_levels_below hZF A (isOrdinal_succ hZF (isOrdinal_of_isLevel hV)) α
    ((mem_succ hZF α α).mpr (Or.inr rfl)) V hV

theorem level_transitive (hZF : ZFModel E) (A α : M) (hα : IsOrdinal E α) :
    Transitive E (level hZF A α hα) := isLevel_transitive hZF (isLevel_level hZF A α hα)

theorem levels_subset_successor (hZF : ZFModel E) {A α V W : M}
    (hV : IsLevel E A α V) (hW : IsLevel E A (succ hZF α) W) : Subset E V W := by
  rw [(isLevel_successor_iff hZF hV W).mp hW]
  exact subset_Def_of_transitive hZF (isLevel_transitive hZF hV)

/-- The standard induction predicate for increasing stages, slots `[α,A]`. -/
def increasingLevelFormula : Formula 2 :=
  .all ((levelAt 1 0 2).implies
    (.all ((Formula.member 0 2).implies
      (.all ((levelAt 1 0 4).implies (subsetFormula.rename (binaryVars 0 2)))))))

@[simp] theorem realize_increasingLevelFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E increasingLevelFormula env ↔
      ∀ V : M, IsLevel E (env 1) (env 0) V →
        ∀ β : M, E β (env 0) → ∀ W : M, IsLevel E (env 1) β W → Subset E W V := by
  simp only [increasingLevelFormula, Realize, realize_levelAt,
    realize_rename, realize_subsetFormula]
  rfl

theorem increasing_levels_below (hZF : ZFModel E) (A : M) {I : M}
    (hI : IsOrdinal E I) :
    ∀ i : M, E i I → ∀ V : M, IsLevel E A i V →
      ∀ β : M, E β i → ∀ W : M, IsLevel E A β W → Subset E W V := by
  classical
  have hind := InternalInduction.transitive_bound_induction hZF I
    (fun x y hx hy => hI.1 x hx y hy) increasingLevelFormula (fun _ : Fin 1 => A) (by
      intro i _ ih
      apply (realize_increasingLevelFormula E _).mpr
      intro V hV β hβ W hW
      by_cases he : IsEmpty E i
      · exact False.elim (he β hβ)
      · by_cases hs : ∃ j : M, IsSuccessor E i j
        · obtain ⟨j, hj⟩ := hs
          have hji := InternalDefinabilityHierarchy.successor_mem hj
          have hjo := isOrdinal_of_mem (isOrdinal_of_isLevel hV) hji
          obtain ⟨B, hB, _⟩ := exists_unique_level hZF A hjo
          have hi : i = succ hZF j := (isSuccessor_iff hZF i j).mp hj
          have hV' : IsLevel E A (succ hZF j) V := hi ▸ hV
          have hBV := levels_subset_successor hZF hB hV'
          rcases (hj β).mp hβ with hβj | hβj
          · have hWB : Subset E W B :=
              (realize_increasingLevelFormula E _).mp (ih j hji) B hB β hβj W hW
            exact fun x hx => hBV x (hWB x hx)
          · subst β
            have heq : W = B := level_unique hZF hW hB
            exact heq.symm ▸ hBV
        · have hlimit : InternalDefinabilityHierarchy.IsLimit E i :=
            ⟨isOrdinal_of_isLevel hV, he, hs⟩
          intro x hx
          exact (isLevel_limit_mem_iff hZF hlimit hV x).mpr ⟨β, hβ, W, hW, hx⟩)
  intro i hi V hV β hβ W hW
  exact (realize_increasingLevelFormula E _).mp (hind i hi) V hV β hβ W hW

theorem levels_subset_of_mem (hZF : ZFModel E) {A α β V W : M}
    (hV : IsLevel E A α V) (hW : IsLevel E A β W) (hαβ : E α β) : Subset E V W :=
  increasing_levels_below hZF A (isOrdinal_succ hZF (isOrdinal_of_isLevel hW)) β
    ((mem_succ hZF β β).mpr (Or.inr rfl)) W hW α hαβ V hV

theorem levels_subset_of_subset (hZF : ZFModel E) {A α β V W : M}
    (hV : IsLevel E A α V) (hW : IsLevel E A β W) (hαβ : Subset E α β) :
    Subset E V W := by
  rcases ordinal_subset_initial hZF (isOrdinal_of_isLevel hV) (isOrdinal_of_isLevel hW)
    hαβ with heq | hmem
  · subst α
    have heq : V = W := level_unique hZF hV hW
    exact fun x hx => heq ▸ hx
  · exact levels_subset_of_mem hZF hV hW hmem

theorem level_mono (hZF : ZFModel E) (A : M) {α β : M}
    (hα : IsOrdinal E α) (hβ : IsOrdinal E β) (hαβ : Subset E α β) :
    Subset E (level hZF A α hα) (level hZF A β hβ) :=
  levels_subset_of_subset hZF (isLevel_level hZF A α hα) (isLevel_level hZF A β hβ) hαβ

/-- The previous stage is itself a member of its successor stage. -/
theorem levels_mem_successor (hZF : ZFModel E) {A α V W : M}
    (hV : IsLevel E A α V) (hW : IsLevel E A (succ hZF α) W) : E V W := by
  rw [(isLevel_successor_iff hZF hV W).mp hW]
  exact self_mem_Def hZF V

theorem levels_mem_of_mem (hZF : ZFModel E) {A α β V W : M}
    (hV : IsLevel E A α V) (hW : IsLevel E A β W) (hαβ : E α β) : E V W := by
  have hVs := isLevel_successor hZF hV
  have hsub := levels_subset_of_subset hZF hVs hW
    (InternalTransfiniteRecursion.successor_subset hZF (isOrdinal_of_isLevel hW) hαβ)
  exact hsub V (levels_mem_successor hZF hV hVs)

theorem seed_mem_level (hZF : ZFModel E) {A α V : M} (hV : IsLevel E A α V) : E A V := by
  have hsub := levels_subset_of_subset hZF (isLevel_zero hZF A) hV
    (fun x hx => False.elim (mem_empty hZF x hx))
  exact hsub A (mem_transitiveClosure_singleton hZF A)

end Boffa.InternalSatisfactionHierarchy
