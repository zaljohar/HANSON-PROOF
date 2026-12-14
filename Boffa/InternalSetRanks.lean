import Boffa.InternalSetRecursion
import Boffa.InternalTransitiveClosure
import Boffa.InternalCumulativeProperties

/-!
# Actual internal set ranks and coverage by the cumulative hierarchy

A fixed formula recursively assigns to x the union of the successors of the
ordinal values already assigned to its members. Nonordinal history values
are ignored, making the step total for every actual history. Its output is
always an ordinal; genuine recursion values therefore give the usual rank.

Set recursion is performed on actual transitive ground domains. Agreement
makes the rank independent of that domain. One standard-formula Foundation
induction then proves that every ground set lies in an actual cumulative
hierarchy level. No external well-foundedness, internal Choice, or presumed
rank coverage is used.
-/

namespace Boffa.InternalSetRanks

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionRestrictions InternalOrdinals InternalUnboundedFunctions
  InternalBoundedRecursion InternalTransfiniteRecursion InternalTransitiveClosure
  InternalCumulativeHierarchy

universe u
variable {M : Type u} {E : M → M → Prop}

def RankStep (E : M → M → Prop) (x g α : M) : Prop :=
  ∀ β : M, E β α ↔ ∃ y : M, E y x ∧ ∃ γ : M,
    Rel E g y γ ∧ IsOrdinal E γ ∧ (E β γ ∨ β = γ)

/-- Slots `[β,x,g]`. -/
def rankMemberFormula : Formula 3 :=
  ((Formula.member 0 2).and
    (((relAt 4 1 0).and ((ordinalFormula.rename (unaryVars 0)).and
      ((Formula.member 2 0).or (Formula.equal 2 0)))).exists_)).exists_

@[simp] theorem realize_rankMemberFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E rankMemberFormula env ↔
      ∃ y : M, E y (env 1) ∧ ∃ γ : M,
        Rel E (env 2) y γ ∧ IsOrdinal E γ ∧ (E (env 0) γ ∨ env 0 = γ) := by
  simp only [rankMemberFormula, realize_exists, realize_and, realize_or, Realize,
    realize_relAt, realize_rename, realize_ordinalFormula]
  rfl

/-- Slots `[x,g,α]`. -/
def rankStepFormula : Formula 3 :=
  .all ((Formula.member 0 3).iff (rankMemberFormula.rename (ternaryVars 0 1 2)))

@[simp] theorem realize_rankStepFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E rankStepFormula env ↔ RankStep E (env 0) (env 1) (env 2) := by
  simp only [rankStepFormula, Realize, realize_iff, realize_rename,
    realize_rankMemberFormula, RankStep]
  rfl

def rankStepAt {n : ℕ} (x g α : Fin n) : Formula n :=
  rankStepFormula.rename (ternaryVars x g α)

@[simp] theorem realize_rankStepAt (E : M → M → Prop) {n : ℕ}
    (x g α : Fin n) (env : Fin n → M) :
    Realize E (rankStepAt x g α) env ↔ RankStep E (env x) (env g) (env α) := by
  simp only [rankStepAt, realize_rename, realize_rankStepFormula]
  rfl

theorem rankStep_unique (hZF : ZFModel E) {x g α β : M}
    (hα : RankStep E x g α) (hβ : RankStep E x g β) : α = β :=
  hZF.extensionality α β (fun γ => (hα γ).trans (hβ γ).symm)

/-- The actual range R together with its union bounds every ordinal value
and every predecessor of such a value. Ordinary Separation therefore suffices. -/
theorem exists_unique_rankStep (hZF : ZFModel E) {x g : M}
    (hg : IsFunctionOn E g x) : ∃! α : M, RankStep E x g α := by
  obtain ⟨R, hR⟩ := exists_fullRange hZF hg
  obtain ⟨α, hα⟩ := hZF.separation 2 rankMemberFormula (params2 x g)
    (binaryUnion hZF R (union hZF R))
  have hstep : RankStep E x g α := by
    intro β
    rw [hα β, realize_rankMemberFormula]
    change (E β (binaryUnion hZF R (union hZF R)) ∧
      (∃ y : M, E y x ∧ ∃ γ : M,
        Rel E g y γ ∧ IsOrdinal E γ ∧ (E β γ ∨ β = γ))) ↔ _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨y, _, γ, hyγ, _, hβγ⟩ := h
      have hγR := (hR γ).mpr ⟨y, hyγ⟩
      apply (mem_binaryUnion hZF β R (union hZF R)).mpr
      rcases hβγ with hβγ | hβγ
      · exact Or.inr ((mem_union hZF β R).mpr ⟨γ, hγR, hβγ⟩)
      · exact Or.inl (hβγ.symm ▸ hγR)
  exact ⟨α, hstep, fun β hβ => rankStep_unique hZF hβ hstep⟩

/-- Every output is an ordinal, even before history values are known to
be ordinals. The ordinal guard is part of the total step formula. -/
theorem rankStep_isOrdinal (hZF : ZFModel E) {x g α : M}
    (h : RankStep E x g α) : IsOrdinal E α := by
  have hords : ∀ β : M, E β α → IsOrdinal E β := by
    intro β hβ
    obtain ⟨_, _, γ, _, hγ, hβγ⟩ := (h β).mp hβ
    rcases hβγ with hβγ | hβγ
    · exact isOrdinal_of_mem hγ hβγ
    · exact hβγ.symm ▸ hγ
  refine ⟨?_, fun β hβ => (hords β hβ).1, ?_⟩
  · intro β hβ δ hδ
    obtain ⟨y, hy, γ, hyg, hγ, hβγ⟩ := (h β).mp hβ
    apply (h δ).mpr
    refine ⟨y, hy, γ, hyg, hγ, Or.inl ?_⟩
    rcases hβγ with hβγ | hβγ
    · exact hγ.1 β hβγ δ hδ
    · exact hβγ ▸ hδ
  · intro β hβ γ hγ
    exact ordinal_trichotomy hZF (hords β hβ) (hords γ hγ)

theorem rankStep_restrict_iff (hZF : ZFModel E) (x f α : M) :
    RankStep E x (restrict hZF f x) α ↔ RankStep E x f α := by
  have heq : ∀ β : M,
      (∃ y : M, E y x ∧ ∃ γ : M, Rel E (restrict hZF f x) y γ ∧
        IsOrdinal E γ ∧ (E β γ ∨ β = γ)) ↔
      (∃ y : M, E y x ∧ ∃ γ : M, Rel E f y γ ∧
        IsOrdinal E γ ∧ (E β γ ∨ β = γ)) := by
    intro β
    constructor
    · rintro ⟨y, hy, γ, hyg, ho, hb⟩
      exact ⟨y, hy, γ, ((rel_restrict hZF f x y γ).mp hyg).1, ho, hb⟩
    · rintro ⟨y, hy, γ, hyg, ho, hb⟩
      exact ⟨y, hy, γ, (rel_restrict hZF f x y γ).mpr ⟨hyg, hy⟩, ho, hb⟩
  exact ⟨fun h β => (h β).trans (heq β), fun h β => (h β).trans (heq β).symm⟩

def IsRankAssignment (E : M → M → Prop) (D f : M) : Prop :=
  IsFunctionOn E f D ∧ ∀ x : M, E x D → ∀ α : M,
    Rel E f x α → RankStep E x f α

/-- Slots `[f,D]`. -/
def rankAssignmentFormula : Formula 2 :=
  functionOnFormula.and (.all ((Formula.member 0 2).implies
    (.all ((relAt 2 1 0).implies (rankStepAt 1 2 0)))))

@[simp] theorem realize_rankAssignmentFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E rankAssignmentFormula env ↔ IsRankAssignment E (env 1) (env 0) := by
  simp only [rankAssignmentFormula, realize_and, realize_functionOnFormula,
    Realize, realize_relAt, realize_rankStepAt, IsRankAssignment]
  rfl

def rankAssignmentAt {n : ℕ} (f D : Fin n) : Formula n :=
  rankAssignmentFormula.rename (binaryVars f D)

@[simp] theorem realize_rankAssignmentAt (E : M → M → Prop) {n : ℕ}
    (f D : Fin n) (env : Fin n → M) :
    Realize E (rankAssignmentAt f D) env ↔ IsRankAssignment E (env D) (env f) := by
  simp only [rankAssignmentAt, realize_rename, realize_rankAssignmentFormula]
  rfl

theorem rankAssignment_iff_recursion (hZF : ZFModel E) (D f : M) :
    IsRankAssignment E D f ↔ IsRecursion E rankStepFormula Fin.elim0 D f := by
  constructor
  · rintro ⟨hf, hstep⟩
    refine ⟨hf, (recurrence_iff_restrict hZF _ _ _ _).mpr ?_⟩
    intro x α hx hxα
    apply (realize_rankStepFormula E _).mpr
    exact (rankStep_restrict_iff hZF x f α).mpr (hstep x hx α hxα)
  · rintro ⟨hf, hrec⟩
    refine ⟨hf, ?_⟩
    intro x hx α hxα
    apply (rankStep_restrict_iff hZF x f α).mp
    exact (realize_rankStepFormula E _).mp
      ((recurrence_iff_restrict hZF _ _ _ _).mp hrec x α hx hxα)

theorem exists_unique_rankAssignment (hZF : ZFModel E) {D : M}
    (hD : Transitive E D) : ∃! f : M, IsRankAssignment E D f := by
  have hstep : ∀ x : M, E x D → ∀ g : M, IsFunctionOn E g x →
      ∃! α : M, Step E rankStepFormula Fin.elim0 x g α := by
    intro x _ g hg
    obtain ⟨α, hα, huniq⟩ := exists_unique_rankStep hZF hg
    exact ⟨α, (realize_rankStepFormula E _).mpr hα,
      fun β hβ => huniq β ((realize_rankStepFormula E _).mp hβ)⟩
  obtain ⟨f, hf, huniq⟩ := InternalSetRecursion.exists_unique_recursion
    hZF hD rankStepFormula Fin.elim0 hstep
  exact ⟨f, (rankAssignment_iff_recursion hZF D f).mpr hf,
    fun g hg => huniq g ((rankAssignment_iff_recursion hZF D g).mp hg)⟩

theorem rankAssignments_agree (hZF : ZFModel E) {D C f g : M}
    (hD : Transitive E D) (hC : Transitive E C)
    (hf : IsRankAssignment E D f) (hg : IsRankAssignment E C g) :
    ∀ x α β : M, Rel E f x α → Rel E g x β → α = β := by
  apply InternalSetRecursion.recursions_agree (D := binaryUnion hZF D C) hZF
    (φ := rankStepFormula) (params := Fin.elim0)
  · intro x _ h hh
    obtain ⟨α, hα, huniq⟩ := exists_unique_rankStep hZF hh
    exact ⟨α, (realize_rankStepFormula E _).mpr hα,
      fun β hβ => huniq β ((realize_rankStepFormula E _).mp hβ)⟩
  · exact hD
  · exact fun x hx => (mem_binaryUnion hZF x D C).mpr (Or.inl hx)
  · exact hC
  · exact fun x hx => (mem_binaryUnion hZF x D C).mpr (Or.inr hx)
  · exact (rankAssignment_iff_recursion hZF D f).mp hf
  · exact (rankAssignment_iff_recursion hZF C g).mp hg

theorem rankAssignment_value_ordinal (hZF : ZFModel E) {D f x α : M}
    (hf : IsRankAssignment E D f) (hxα : Rel E f x α) : IsOrdinal E α :=
  rankStep_isOrdinal hZF (hf.2 x (functionOn_typed hZF hf.1 hxα) α hxα)

theorem rankAssignment_mem (hZF : ZFModel E) {D f x y α β : M}
    (hf : IsRankAssignment E D f) (hxy : E x y)
    (hxα : Rel E f x α) (hyβ : Rel E f y β) : E α β :=
  (hf.2 y (functionOn_typed hZF hf.1 hyβ) β hyβ α).mpr
    ⟨x, hxy, α, hxα, rankAssignment_value_ordinal hZF hf hxα, Or.inr rfl⟩

def IsRank (E : M → M → Prop) (x α : M) : Prop :=
  ∃ D f : M, Transitive E D ∧ IsRankAssignment E D f ∧ Rel E f x α

/-- Slots `[x,α]`. -/
def rankFormula : Formula 2 :=
  ((transitiveAt 1).and ((rankAssignmentAt 0 1).and (relAt 0 2 3))).exists_.exists_

@[simp] theorem realize_rankFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E rankFormula env ↔ IsRank E (env 0) (env 1) := by
  simp only [rankFormula, realize_exists, realize_and, realize_transitiveAt,
    realize_rankAssignmentAt, realize_relAt, IsRank]
  rfl

def rankAt {n : ℕ} (x α : Fin n) : Formula n := rankFormula.rename (binaryVars x α)

@[simp] theorem realize_rankAt (E : M → M → Prop) {n : ℕ}
    (x α : Fin n) (env : Fin n → M) :
    Realize E (rankAt x α) env ↔ IsRank E (env x) (env α) := by
  simp only [rankAt, realize_rename, realize_rankFormula]
  rfl

theorem rank_unique (hZF : ZFModel E) {x α β : M}
    (hα : IsRank E x α) (hβ : IsRank E x β) : α = β := by
  obtain ⟨D, f, hD, hf, hxα⟩ := hα
  obtain ⟨C, g, hC, hg, hxβ⟩ := hβ
  exact rankAssignments_agree hZF hD hC hf hg x α β hxα hxβ

theorem exists_unique_rank (hZF : ZFModel E) (x : M) : ∃! α : M, IsRank E x α := by
  let D := transitiveClosure hZF (singleton hZF x)
  have hD : Transitive E D := transitiveClosure_transitive hZF _
  obtain ⟨f, hf, _⟩ := exists_unique_rankAssignment hZF hD
  obtain ⟨α, hxα⟩ := hf.1.2.2 x (mem_transitiveClosure_singleton hZF x)
  exact ⟨α, ⟨D, f, hD, hf, hxα⟩,
    fun β hβ => rank_unique hZF hβ ⟨D, f, hD, hf, hxα⟩⟩

noncomputable def rank (hZF : ZFModel E) (x : M) : M :=
  Classical.choose (exists_unique_rank hZF x)

theorem isRank_rank (hZF : ZFModel E) (x : M) : IsRank E x (rank hZF x) :=
  (Classical.choose_spec (exists_unique_rank hZF x)).1

theorem isRank_iff_eq (hZF : ZFModel E) (x α : M) :
    IsRank E x α ↔ α = rank hZF x :=
  ⟨fun h => rank_unique hZF h (isRank_rank hZF x), fun h => h.symm ▸ isRank_rank hZF x⟩

theorem rankAssignment_value_eq_rank (hZF : ZFModel E) {D f x α : M}
    (hD : Transitive E D) (hf : IsRankAssignment E D f) (hxα : Rel E f x α) :
    α = rank hZF x := (isRank_iff_eq hZF x α).mp ⟨D, f, hD, hf, hxα⟩

theorem isRank_isOrdinal (hZF : ZFModel E) {x α : M} (hα : IsRank E x α) :
    IsOrdinal E α := by
  obtain ⟨D, f, _, hf, hxα⟩ := hα
  exact rankAssignment_value_ordinal hZF hf hxα

theorem rank_isOrdinal (hZF : ZFModel E) (x : M) : IsOrdinal E (rank hZF x) :=
  isRank_isOrdinal hZF (isRank_rank hZF x)

theorem rank_mem (hZF : ZFModel E) {x y : M} (hxy : E x y) :
    E (rank hZF x) (rank hZF y) := by
  obtain ⟨D, f, hD, hf, hyβ⟩ := isRank_rank hZF y
  have hyD := functionOn_typed hZF hf.1 hyβ
  obtain ⟨α, hxα⟩ := hf.1.2.2 x (hD y hyD x hxy)
  exact rankAssignment_value_eq_rank hZF hD hf hxα ▸
    rankAssignment_mem hZF hf hxy hxα hyβ

/-- A child's rank decreases through its singleton and ordered-pair
containers, so a name occurrence strictly decreases the ground set rank. -/
theorem rank_rel_first (hZF : ZFModel E) {τ ρ p : M} (h : Rel E τ ρ p) :
    E (rank hZF ρ) (rank hZF τ) := by
  have h1 := rank_mem hZF ((mem_singleton hZF ρ ρ).mpr rfl)
  have h2 := rank_mem hZF
    ((mem_orderedPair hZF (singleton hZF ρ) ρ p).mpr (Or.inl rfl))
  have h3 := rank_mem hZF ((rel_iff_mem_orderedPair hZF τ ρ p).mp h)
  have h2' := (rank_isOrdinal hZF τ).1 _ h3 _ h2
  exact (rank_isOrdinal hZF τ).1 _ h2' _ h1

/-- Slots `[x,f]`: each rank value of x bounds all of x's members in its
corresponding actual cumulative hierarchy level. -/
def rankCoveredFormula : Formula 2 :=
  .all ((relAt 2 1 0).implies
    ((levelAt 1 0).and (subsetFormula.rename (binaryVars 2 0))).exists_)

@[simp] theorem realize_rankCoveredFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E rankCoveredFormula env ↔
      ∀ α : M, Rel E (env 1) (env 0) α →
        ∃ V : M, IsLevel E α V ∧ Subset E (env 0) V := by
  simp only [rankCoveredFormula, Realize, realize_relAt, realize_exists,
    realize_and, realize_levelAt, realize_rename, realize_subsetFormula]
  rfl

/-- Coverage uses standard-formula induction on the actual transitive
recursion domain, not external induction on its possibly ill-founded members. -/
theorem rankAssignment_covered (hZF : ZFModel E) {D f : M}
    (hD : Transitive E D) (hf : IsRankAssignment E D f) :
    ∀ x : M, E x D → ∀ α : M, Rel E f x α →
      ∃ V : M, IsLevel E α V ∧ Subset E x V := by
  have hlocal : ∀ x : M, E x D →
      Realize E rankCoveredFormula (extend x (fun _ : Fin 1 => f)) := by
    apply InternalInduction.transitive_bound_induction hZF D
      (fun x y hx hy => hD x hx y hy) rankCoveredFormula (fun _ : Fin 1 => f)
    intro x hx ih
    apply (realize_rankCoveredFormula E _).mpr
    intro α hxα
    change Rel E f x α at hxα
    obtain ⟨V, hV, _⟩ := exists_unique_level hZF (rankAssignment_value_ordinal hZF hf hxα)
    refine ⟨V, hV, ?_⟩
    intro y hyx
    obtain ⟨β, hyβ⟩ := hf.1.2.2 y (hD x hx y hyx)
    obtain ⟨W, hW, hyW⟩ := (realize_rankCoveredFormula E _).mp (ih y hyx) β hyβ
    exact (isLevel_mem_iff hZF hV y).mpr
      ⟨β, rankAssignment_mem hZF hf hyx hyβ hxα, W, hW, hyW⟩
  intro x hx
  exact (realize_rankCoveredFormula E _).mp (hlocal x hx)

theorem isRank_covered (hZF : ZFModel E) {x α : M} (hα : IsRank E x α) :
    ∃ V : M, IsLevel E α V ∧ Subset E x V := by
  obtain ⟨D, f, hD, hf, hxα⟩ := hα
  exact rankAssignment_covered hZF hD hf x (functionOn_typed hZF hf.1 hxα) α hxα

theorem rank_subset_level (hZF : ZFModel E) (x : M) :
    Subset E x (level hZF (rank hZF x) (rank_isOrdinal hZF x)) := by
  obtain ⟨V, hV, hxV⟩ := isRank_covered hZF (isRank_rank hZF x)
  exact level_unique hZF hV (isLevel_level hZF _ _) ▸ hxV

/-- Every actual ground set belongs to an actual cumulative hierarchy
level. This theorem is derived from ZF, rather than assumed as rank coverage. -/
theorem exists_level_containing (hZF : ZFModel E) (x : M) :
    ∃ α V : M, IsOrdinal E α ∧ IsLevel E α V ∧ E x V := by
  obtain ⟨V, hV, hxV⟩ := isRank_covered hZF (isRank_rank hZF x)
  exact ⟨succ hZF (rank hZF x), power hZF V,
    isOrdinal_succ hZF (rank_isOrdinal hZF x), isLevel_successor hZF hV,
    (mem_power hZF x V).mpr hxV⟩

end Boffa.InternalSetRanks
