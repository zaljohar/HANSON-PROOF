import Boffa.InternalCumulativeHierarchy
import Boffa.InternalPairClosedHull

/-!
# Structural properties of actual cumulative hierarchies

The uniform hierarchy equation yields monotonicity and transitivity
directly. Inclusion of each ordinal index in its stage uses one explicit
standard formula for internal induction. No external induction along the
ground membership relation is used.
-/

namespace Boffa.InternalCumulativeHierarchy

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionRestrictions InternalUnboundedFunctions InternalOrdinals
  InternalBoundedRecursion InternalOmega InternalPairClosedHull

universe u
variable {M : Type u} {E : M → M → Prop}

theorem hierarchy_mono {f I i j a b : M} (hf : IsHierarchy E f I)
    (hi : E i I) (hj : E j I) (hij : Subset E i j)
    (ha : Rel E f i a) (hb : Rel E f j b) : Subset E a b := by
  intro x hx
  obtain ⟨k, hk, c, hkc, hxc⟩ := (hf.2 i hi a ha x).mp hx
  exact (hf.2 j hj b hb x).mpr ⟨k, hij k hk, c, hkc, hxc⟩

theorem hierarchy_transitive {f I i a : M} (hI : IsOrdinal E I)
    (hf : IsHierarchy E f I) (hi : E i I) (ha : Rel E f i a) :
    Transitive E a := by
  intro x hx z hz
  obtain ⟨j, hj, b, hjb, hxb⟩ := (hf.2 i hi a ha x).mp hx
  exact hierarchy_mono hf (hI.1 i hi j hj) hi (hI.2.1 i hi j hj)
    hjb ha z (hxb z hz)

theorem hierarchy_zero (hZF : ZFModel E) {f I a : M}
    (hf : IsHierarchy E f I) (hzero : E (empty hZF) I)
    (ha : Rel E f (empty hZF) a) : a = empty hZF := by
  apply empty_unique hZF
  intro x hx
  obtain ⟨j, hj, _⟩ := (hf.2 (empty hZF) hzero a ha x).mp hx
  exact mem_empty hZF j hj

theorem hierarchy_successor (hZF : ZFModel E) {f I i a b : M}
    (hI : IsOrdinal E I) (hf : IsHierarchy E f I)
    (hi : E i I) (hs : E (succ hZF i) I)
    (ha : Rel E f i a) (hb : Rel E f (succ hZF i) b) :
    b = power hZF a := by
  apply power_unique hZF
  intro x
  rw [hf.2 (succ hZF i) hs b hb x]
  constructor
  · rintro ⟨j, hj, c, hjc, hxc⟩
    rcases (mem_succ hZF j i).mp hj with hj | hji
    · have hca := hierarchy_mono hf (hI.1 i hi j hj) hi
        (hI.2.1 i hi j hj) hjc ha
      exact fun z hz => hca z (hxc z hz)
    · subst j
      have hca := hf.1.2.1 i c a hjc ha
      exact hca ▸ hxc
  · intro hxa
    exact ⟨i, (mem_succ hZF i i).mpr (Or.inr rfl), a, ha, hxa⟩

/-- Slots `[i,f]`: the value of f at i contains its ordinal index. -/
def indexIncludedFormula : Formula 2 :=
  .all ((relAt 2 1 0).implies (subsetFormula.rename (binaryVars 1 0)))

@[simp] theorem realize_indexIncludedFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E indexIncludedFormula env ↔
      ∀ a : M, Rel E (env 1) (env 0) a → Subset E (env 0) a := by
  simp only [indexIncludedFormula, Realize, realize_relAt, realize_rename,
    realize_subsetFormula]
  rfl

theorem hierarchy_contains_index (hZF : ZFModel E) {f I i a : M}
    (hI : IsOrdinal E I) (hf : IsHierarchy E f I)
    (hi : E i I) (ha : Rel E f i a) : Subset E i a := by
  have hind := InternalInduction.bounded_induction hZF I indexIncludedFormula
    (fun _ : Fin 1 => f) ?_
  · exact (realize_indexIncludedFormula E _).mp (hind i hi) a ha
  · intro j hj ih
    apply (realize_indexIncludedFormula E _).mpr
    intro b hjb k hk
    have hkI := hI.1 j hj k hk
    obtain ⟨c, hkc⟩ := hf.1.2.2 k hkI
    have hkcsub := (realize_indexIncludedFormula E _).mp (ih k hkI hk) c hkc
    exact (hf.2 j hj b hjb k).mpr ⟨k, hk, c, hkc, hkcsub⟩

theorem hierarchy_value_mem_next (hZF : ZFModel E) {f I i a b : M}
    (hf : IsHierarchy E f I) (hs : E (succ hZF i) I)
    (ha : Rel E f i a) (hb : Rel E f (succ hZF i) b) : E a b :=
  (hf.2 (succ hZF i) hs b hb a).mpr
    ⟨i, (mem_succ hZF i i).mpr (Or.inr rfl), a, ha, fun _ hx => hx⟩

theorem orderedPair_mem_doublePower (hZF : ZFModel E) {A x y : M}
    (hx : E x A) (hy : E y A) :
    E (orderedPair hZF x y) (power hZF (power hZF A)) := by
  apply (mem_power hZF _ _).mpr
  intro z hz
  apply (mem_power hZF _ _).mpr
  intro w hw
  rcases (mem_orderedPair hZF z x y).mp hz with rfl | rfl
  · exact ((mem_singleton hZF w x).mp hw).symm ▸ hx
  · rcases (mem_pair hZF w x y).mp hw with rfl | rfl
    · exact hx
    · exact hy

theorem isLevel_mem_iff (hZF : ZFModel E) {α V : M} (hV : IsLevel E α V) (x : M) :
    E x V ↔ ∃ β : M, E β α ∧ ∃ B : M, IsLevel E β B ∧ Subset E x B := by
  obtain ⟨hα, I, f, hI, hf, hαV⟩ := hV
  have hIeq := (isSuccessor_iff hZF I α).mp hI
  subst I
  have hαI := (mem_succ hZF α α).mpr (Or.inr rfl)
  rw [hf.2 α hαI V hαV x]
  constructor
  · rintro ⟨β, hβ, B, hβB, hxB⟩
    exact ⟨β, hβ, B, isLevel_of_hierarchy hZF (isOrdinal_succ hZF hα) hf
      ((mem_succ hZF β α).mpr (Or.inl hβ)) hβB, hxB⟩
  · rintro ⟨β, hβ, B, hB, hxB⟩
    have hβI := (mem_succ hZF β α).mpr (Or.inl hβ)
    obtain ⟨C, hβC⟩ := hf.1.2.2 β hβI
    have hBC := level_unique hZF hB
      (isLevel_of_hierarchy hZF (isOrdinal_succ hZF hα) hf hβI hβC)
    subst C
    exact ⟨β, hβ, B, hβC, hxB⟩

theorem mem_level (hZF : ZFModel E) (α : M) (hα : IsOrdinal E α) (x : M) :
    E x (level hZF α hα) ↔
      ∃ β : M, E β α ∧ ∃ B : M, IsLevel E β B ∧ Subset E x B :=
  isLevel_mem_iff hZF (isLevel_level hZF α hα) x

theorem isLevel_mono (hZF : ZFModel E) {α β V W : M}
    (hV : IsLevel E α V) (hW : IsLevel E β W) (hαβ : Subset E α β) :
    Subset E V W := by
  intro x hx
  obtain ⟨γ, hγ, C, hC, hxC⟩ := (isLevel_mem_iff hZF hV x).mp hx
  exact (isLevel_mem_iff hZF hW x).mpr ⟨γ, hαβ γ hγ, C, hC, hxC⟩

theorem level_mono (hZF : ZFModel E) {α β : M}
    (hα : IsOrdinal E α) (hβ : IsOrdinal E β) (hαβ : Subset E α β) :
    Subset E (level hZF α hα) (level hZF β hβ) :=
  isLevel_mono hZF (isLevel_level hZF α hα) (isLevel_level hZF β hβ) hαβ

theorem isLevel_transitive (hZF : ZFModel E) {α V : M} (hV : IsLevel E α V) :
    Transitive E V := by
  intro x hx y hy
  obtain ⟨β, hβ, B, hB, hxB⟩ := (isLevel_mem_iff hZF hV x).mp hx
  exact isLevel_mono hZF hB hV (hV.1.1 β hβ) y (hxB y hy)

theorem level_transitive (hZF : ZFModel E) (α : M) (hα : IsOrdinal E α) :
    Transitive E (level hZF α hα) :=
  isLevel_transitive hZF (isLevel_level hZF α hα)

theorem isLevel_zero (hZF : ZFModel E) :
    IsLevel E (empty hZF) (empty hZF) := by
  obtain ⟨V, hV, _⟩ := exists_unique_level hZF (isOrdinal_empty hZF)
  have hVe : V = empty hZF := by
    apply empty_unique hZF
    intro x hx
    obtain ⟨β, hβ, _⟩ := (isLevel_mem_iff hZF hV x).mp hx
    exact mem_empty hZF β hβ
  exact hVe ▸ hV

theorem level_zero (hZF : ZFModel E) :
    level hZF (empty hZF) (isOrdinal_empty hZF) = empty hZF :=
  level_unique hZF (isLevel_level hZF _ _) (isLevel_zero hZF)

theorem isLevel_successor (hZF : ZFModel E) {α V : M} (hV : IsLevel E α V) :
    IsLevel E (succ hZF α) (power hZF V) := by
  obtain ⟨W, hW, _⟩ := exists_unique_level hZF (isOrdinal_succ hZF hV.1)
  have hWP : W = power hZF V := by
    apply power_unique hZF
    intro x
    rw [isLevel_mem_iff hZF hW x]
    constructor
    · rintro ⟨β, hβ, B, hB, hxB⟩
      rcases (mem_succ hZF β α).mp hβ with hβ | hβα
      · exact fun y hy => isLevel_mono hZF hB hV (hV.1.1 β hβ) y (hxB y hy)
      · subst β
        exact level_unique hZF hB hV ▸ hxB
    · intro hxV
      exact ⟨α, (mem_succ hZF α α).mpr (Or.inr rfl), V, hV, hxV⟩
  exact hWP ▸ hW

theorem level_successor (hZF : ZFModel E) (α : M) (hα : IsOrdinal E α) :
    level hZF (succ hZF α) (isOrdinal_succ hZF hα) = power hZF (level hZF α hα) :=
  level_unique hZF (isLevel_level hZF _ _)
    (isLevel_successor hZF (isLevel_level hZF α hα))

theorem isLevel_contains_index (hZF : ZFModel E) {α V : M} (hV : IsLevel E α V) :
    Subset E α V := by
  obtain ⟨hα, I, f, hI, hf, hαV⟩ := hV
  have hIeq := (isSuccessor_iff hZF I α).mp hI
  subst I
  exact hierarchy_contains_index hZF (isOrdinal_succ hZF hα) hf
    ((mem_succ hZF α α).mpr (Or.inr rfl)) hαV

theorem index_subset_level (hZF : ZFModel E) (α : M) (hα : IsOrdinal E α) :
    Subset E α (level hZF α hα) :=
  isLevel_contains_index hZF (isLevel_level hZF α hα)

theorem omega_subset_level (hZF : ZFModel E) {α : M} (hα : IsOrdinal E α)
    (hω : Subset E (omega hZF) α) : Subset E (omega hZF) (level hZF α hα) :=
  fun x hx => index_subset_level hZF α hα x (hω x hx)

/-- At a successor-closed ordinal, every member occurs in an earlier
stage. This is the ordinary limit-stage union equation. -/
theorem isLevel_limit_mem_iff (hZF : ZFModel E) {δ V : M} (hV : IsLevel E δ V)
    (hlim : ∀ α : M, E α δ → E (succ hZF α) δ) (x : M) :
    E x V ↔ ∃ α : M, E α δ ∧ ∃ A : M, IsLevel E α A ∧ E x A := by
  constructor
  · intro hx
    obtain ⟨α, hα, A, hA, hxA⟩ := (isLevel_mem_iff hZF hV x).mp hx
    exact ⟨succ hZF α, hlim α hα, power hZF A,
      isLevel_successor hZF hA, (mem_power hZF x A).mpr hxA⟩
  · rintro ⟨α, hα, A, hA, hxA⟩
    exact isLevel_mono hZF hA hV (hV.1.1 α hα) x hxA

theorem level_limit_mem_iff (hZF : ZFModel E) (δ : M) (hδ : IsOrdinal E δ)
    (hlim : ∀ α : M, E α δ → E (succ hZF α) δ) (x : M) :
    E x (level hZF δ hδ) ↔
      ∃ α : M, E α δ ∧ ∃ A : M, IsLevel E α A ∧ E x A :=
  isLevel_limit_mem_iff hZF (isLevel_level hZF δ hδ) hlim x

/-- Any limit stage closed under successor indices is closed under
internal Kuratowski pairing. All intermediate stages are actual sets. -/
theorem isLevel_pairClosed (hZF : ZFModel E) {δ V : M} (hV : IsLevel E δ V)
    (hlim : ∀ α : M, E α δ → E (succ hZF α) δ) : PairClosed E V := by
  apply (pairClosed_iff hZF V).mpr
  intro x y hx hy
  obtain ⟨α, hα, A, hA, hxA⟩ := (isLevel_limit_mem_iff hZF hV hlim x).mp hx
  obtain ⟨β, hβ, B, hB, hyB⟩ := (isLevel_limit_mem_iff hZF hV hlim y).mp hy
  have hcommon : ∃ γ C : M, E γ δ ∧ IsLevel E γ C ∧ E x C ∧ E y C := by
    rcases ordinal_subset_total hZF hA.1 hB.1 with hαβ | hβα
    · exact ⟨β, B, hβ, hB, isLevel_mono hZF hA hB hαβ x hxA, hyB⟩
    · exact ⟨α, A, hα, hA, hxA, isLevel_mono hZF hB hA hβα y hyB⟩
  obtain ⟨γ, C, hγ, hC, hxC, hyC⟩ := hcommon
  have hpair := orderedPair_mem_doublePower hZF hxC hyC
  exact isLevel_mono hZF (isLevel_successor hZF (isLevel_successor hZF hC)) hV
    (hV.1.1 _ (hlim _ (hlim γ hγ))) _ hpair

theorem level_pairClosed (hZF : ZFModel E) (δ : M) (hδ : IsOrdinal E δ)
    (hlim : ∀ α : M, E α δ → E (succ hZF α) δ) :
    PairClosed E (level hZF δ hδ) :=
  isLevel_pairClosed hZF (isLevel_level hZF δ hδ) hlim

/-- Every actual subset of a member of a cumulative level is again a
member of that level. This follows from its defining power-union law. -/
theorem isLevel_downward (hZF : ZFModel E) {α V x y : M}
    (hV : IsLevel E α V) (hx : E x V) (hyx : Subset E y x) : E y V := by
  obtain ⟨β, hβ, B, hB, hxB⟩ := (isLevel_mem_iff hZF hV x).mp hx
  exact (isLevel_mem_iff hZF hV y).mpr
    ⟨β, hβ, B, hB, fun z hz => hxB z (hyx z hz)⟩

theorem level_downward (hZF : ZFModel E) {α x y : M} (hα : IsOrdinal E α)
    (hx : E x (level hZF α hα)) (hyx : Subset E y x) :
    E y (level hZF α hα) :=
  isLevel_downward hZF (isLevel_level hZF α hα) hx hyx

theorem isLevel_empty_mem (hZF : ZFModel E) {α V : M}
    (hV : IsLevel E α V) (hzero : E (empty hZF) α) : E (empty hZF) V :=
  isLevel_contains_index hZF hV (empty hZF) hzero

theorem level_empty_mem (hZF : ZFModel E) {α : M} (hα : IsOrdinal E α)
    (hzero : E (empty hZF) α) : E (empty hZF) (level hZF α hα) :=
  isLevel_empty_mem hZF (isLevel_level hZF α hα) hzero

theorem isLevel_pair_mem (hZF : ZFModel E) {δ V x y : M} (hV : IsLevel E δ V)
    (hlim : ∀ α : M, E α δ → E (succ hZF α) δ)
    (hx : E x V) (hy : E y V) : E (pair hZF x y) V := by
  obtain ⟨α, hα, A, hA, hxA⟩ := (isLevel_limit_mem_iff hZF hV hlim x).mp hx
  obtain ⟨β, hβ, B, hB, hyB⟩ := (isLevel_limit_mem_iff hZF hV hlim y).mp hy
  have hcommon : ∃ γ C : M, E γ δ ∧ IsLevel E γ C ∧ E x C ∧ E y C := by
    rcases ordinal_subset_total hZF hA.1 hB.1 with hαβ | hβα
    · exact ⟨β, B, hβ, hB, isLevel_mono hZF hA hB hαβ x hxA, hyB⟩
    · exact ⟨α, A, hα, hA, hxA, isLevel_mono hZF hB hA hβα y hyB⟩
  obtain ⟨γ, C, hγ, hC, hxC, hyC⟩ := hcommon
  apply (isLevel_mem_iff hZF hV _).mpr
  refine ⟨γ, hγ, C, hC, ?_⟩
  intro z hz
  rcases (mem_pair hZF z x y).mp hz with rfl | rfl
  · exact hxC
  · exact hyC

theorem level_pair_mem (hZF : ZFModel E) {δ x y : M} (hδ : IsOrdinal E δ)
    (hlim : ∀ α : M, E α δ → E (succ hZF α) δ)
    (hx : E x (level hZF δ hδ)) (hy : E y (level hZF δ hδ)) :
    E (pair hZF x y) (level hZF δ hδ) :=
  isLevel_pair_mem hZF (isLevel_level hZF δ hδ) hlim hx hy

theorem isLevel_singleton_mem (hZF : ZFModel E) {δ V x : M} (hV : IsLevel E δ V)
    (hlim : ∀ α : M, E α δ → E (succ hZF α) δ) (hx : E x V) :
    E (singleton hZF x) V :=
  isLevel_pair_mem hZF hV hlim hx hx

theorem level_singleton_mem (hZF : ZFModel E) {δ x : M} (hδ : IsOrdinal E δ)
    (hlim : ∀ α : M, E α δ → E (succ hZF α) δ)
    (hx : E x (level hZF δ hδ)) : E (singleton hZF x) (level hZF δ hδ) :=
  isLevel_singleton_mem hZF (isLevel_level hZF δ hδ) hlim hx

/-- Union closure uses transitivity of an earlier stage and holds at
every cumulative level, not only at limit indices. -/
theorem isLevel_union_mem (hZF : ZFModel E) {α V A : M}
    (hV : IsLevel E α V) (hA : E A V) : E (union hZF A) V := by
  obtain ⟨β, hβ, B, hB, hAB⟩ := (isLevel_mem_iff hZF hV A).mp hA
  apply (isLevel_mem_iff hZF hV _).mpr
  refine ⟨β, hβ, B, hB, ?_⟩
  intro x hx
  obtain ⟨a, haA, hxa⟩ := (mem_union hZF x A).mp hx
  exact isLevel_transitive hZF hB a (hAB a haA) x hxa

theorem level_union_mem (hZF : ZFModel E) {α A : M} (hα : IsOrdinal E α)
    (hA : E A (level hZF α hα)) : E (union hZF A) (level hZF α hα) :=
  isLevel_union_mem hZF (isLevel_level hZF α hα) hA

theorem isLevel_binaryUnion_mem (hZF : ZFModel E) {δ V A B : M}
    (hV : IsLevel E δ V) (hlim : ∀ α : M, E α δ → E (succ hZF α) δ)
    (hA : E A V) (hB : E B V) : E (binaryUnion hZF A B) V :=
  isLevel_union_mem hZF hV (isLevel_pair_mem hZF hV hlim hA hB)

theorem level_binaryUnion_mem (hZF : ZFModel E) {δ A B : M} (hδ : IsOrdinal E δ)
    (hlim : ∀ α : M, E α δ → E (succ hZF α) δ)
    (hA : E A (level hZF δ hδ)) (hB : E B (level hZF δ hδ)) :
    E (binaryUnion hZF A B) (level hZF δ hδ) :=
  isLevel_binaryUnion_mem hZF (isLevel_level hZF δ hδ) hlim hA hB

theorem isLevel_power_mem (hZF : ZFModel E) {δ V A : M}
    (hV : IsLevel E δ V) (hlim : ∀ α : M, E α δ → E (succ hZF α) δ)
    (hA : E A V) : E (power hZF A) V := by
  obtain ⟨β, hβ, B, hB, hAB⟩ := (isLevel_mem_iff hZF hV A).mp hA
  apply (isLevel_mem_iff hZF hV _).mpr
  refine ⟨succ hZF β, hlim β hβ, power hZF B, isLevel_successor hZF hB, ?_⟩
  intro x hx
  apply (mem_power hZF x B).mpr
  intro y hy
  exact hAB y ((mem_power hZF x A).mp hx y hy)

theorem level_power_mem (hZF : ZFModel E) {δ A : M} (hδ : IsOrdinal E δ)
    (hlim : ∀ α : M, E α δ → E (succ hZF α) δ)
    (hA : E A (level hZF δ hδ)) : E (power hZF A) (level hZF δ hδ) :=
  isLevel_power_mem hZF (isLevel_level hZF δ hδ) hlim hA

end Boffa.InternalCumulativeHierarchy
