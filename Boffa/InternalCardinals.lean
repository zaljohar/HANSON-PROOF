import Boffa.InternalRelationOperations
import Boffa.InternalFunctionRestrictions
import Boffa.InternalOrdinalUnions

/-!
# Internal cardinal comparison and least ordinal bounds

Cardinal comparison means existence of an actual ground injection graph.
Initial ordinals and least noninjectable ordinals have explicit standard
formulas. The minima below are obtained by actual Separation/Foundation,
and remain valid when the ground structure is externally ill-founded.

This module constructs minimal bounds from supplied ordinal bounds. The
unconditional existence of such bounds is supplied separately by Hartogs
and internal wellordering, rather than hidden in these definitions.
-/

namespace Boffa.InternalCardinals

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalFunctionRestrictions InternalFunctionUpdates
  InternalOrdinals

universe u
variable {M : Type u} {E : M → M → Prop}

def Injects (E : M → M → Prop) (A B : M) : Prop :=
  ∃ f : M, IsInjection E f A B

def IsCardinal (E : M → M → Prop) (μ : M) : Prop :=
  IsOrdinal E μ ∧ ∀ β : M, E β μ → ¬ Injects E μ β

def IsHartogs (E : M → M → Prop) (κ A : M) : Prop :=
  IsOrdinal E κ ∧ ¬ Injects E κ A ∧ ∀ β : M, E β κ → Injects E β A

def injectsFormula : Formula 2 := (injectionAt 0 1 2).exists_

@[simp]
theorem realize_injectsFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E injectsFormula env ↔ Injects E (env 0) (env 1) := by
  simp only [injectsFormula, realize_exists, realize_injectionAt, Injects]
  rfl

def injectsAt {n : ℕ} (A B : Fin n) : Formula n :=
  injectsFormula.rename (binaryVars A B)

@[simp]
theorem realize_injectsAt (E : M → M → Prop) {n : ℕ}
    (A B : Fin n) (env : Fin n → M) :
    Realize E (injectsAt A B) env ↔ Injects E (env A) (env B) := by
  simp only [injectsAt, realize_rename, realize_injectsFormula]
  rfl

def cardinalFormula : Formula 1 :=
  ordinalFormula.and (.all ((Formula.member 0 1).implies (injectsAt 1 0).neg))

@[simp]
theorem realize_cardinalFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E cardinalFormula env ↔ IsCardinal E (env 0) := by
  simp only [cardinalFormula, realize_and, realize_ordinalFormula, Realize,
    realize_neg, realize_injectsAt, IsCardinal]
  rfl

def cardinalAt {n : ℕ} (μ : Fin n) : Formula n :=
  cardinalFormula.rename (unaryVars μ)

@[simp]
theorem realize_cardinalAt (E : M → M → Prop) {n : ℕ}
    (μ : Fin n) (env : Fin n → M) :
    Realize E (cardinalAt μ) env ↔ IsCardinal E (env μ) := by
  simp only [cardinalAt, realize_rename, realize_cardinalFormula]
  rfl

def hartogsFormula : Formula 2 :=
  (ordinalFormula.rename (unaryVars 0)).and
    ((injectsAt 0 1).neg.and
      (.all ((Formula.member 0 1).implies (injectsAt 0 2))))

@[simp]
theorem realize_hartogsFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E hartogsFormula env ↔ IsHartogs E (env 0) (env 1) := by
  simp only [hartogsFormula, realize_and, realize_rename, realize_ordinalFormula,
    realize_neg, realize_injectsAt, Realize, IsHartogs]
  rfl

theorem injects_refl (hZF : ZFModel E) (A : M) : Injects E A A := by
  refine ⟨graph hZF (Formula.equal 0 1) Fin.elim0 A A, ?_⟩
  apply graph_injection hZF (Formula.equal 0 1) Fin.elim0 A A
  · intro x y z _ _ _ hxy hxz
    exact hxy.symm.trans hxz
  · intro x hx
    exact ⟨x, hx, rfl⟩
  · intro x y z _ _ _ hxz hyz
    exact hxz.trans hyz.symm

theorem injects_trans (hZF : ZFModel E) {A B C : M}
    (hAB : Injects E A B) (hBC : Injects E B C) : Injects E A C := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBC
  exact ⟨compose hZF f g A C, injection_compose hZF hf hg⟩

theorem injection_mono_target {f A B C : M}
    (hf : IsInjection E f A B) (hBC : Subset E B C) : IsInjection E f A C :=
  ⟨⟨partialFunction_mono hf.1.1 (fun _ hx => hx) hBC, hf.1.2⟩, hf.2⟩

theorem injects_mono_target {A B C : M}
    (hAB : Injects E A B) (hBC : Subset E B C) : Injects E A C := by
  obtain ⟨f, hf⟩ := hAB
  exact ⟨f, injection_mono_target hf hBC⟩

theorem injection_restrict (hZF : ZFModel E) {f A B C : M}
    (hf : IsInjection E f B C) (hAB : Subset E A B) :
    IsInjection E (restrict hZF f A) A C := by
  refine ⟨restrict_function hZF hf.1 hAB, ?_⟩
  intro x y z hxz hyz
  exact hf.2 x y z ((rel_restrict hZF f A x z).mp hxz).1
    ((rel_restrict hZF f A y z).mp hyz).1

theorem injects_mono_domain (hZF : ZFModel E) {A B C : M}
    (hAB : Subset E A B) (hBC : Injects E B C) : Injects E A C := by
  obtain ⟨f, hf⟩ := hBC
  exact ⟨restrict hZF f A, injection_restrict hZF hf hAB⟩

theorem injects_of_subset (hZF : ZFModel E) {A B : M} (hAB : Subset E A B) :
    Injects E A B := injects_mono_target (injects_refl hZF A) hAB

theorem cardinal_subset_of_injects (hZF : ZFModel E) {μ ν : M}
    (hμ : IsCardinal E μ) (hν : IsOrdinal E ν) (h : Injects E μ ν) :
    Subset E μ ν := by
  rcases ordinal_trichotomy hZF hμ.1 hν with hμν | heq | hνμ
  · exact hν.1 μ hμν
  · subst ν
    exact fun _ hx => hx
  · exact False.elim (hμ.2 ν hνμ h)

theorem cardinal_eq_of_mutual_injects (hZF : ZFModel E) {μ ν : M}
    (hμ : IsCardinal E μ) (hν : IsCardinal E ν)
    (hμν : Injects E μ ν) (hνμ : Injects E ν μ) : μ = ν := by
  apply hZF.extensionality
  intro x
  exact ⟨cardinal_subset_of_injects hZF hμ hν.1 hμν x,
    cardinal_subset_of_injects hZF hν hμ.1 hνμ x⟩

/-- Separation obtains the least ordinal admitting an injection from A,
within a supplied ordinal bound H that already admits such an injection. -/
theorem exists_cardinal_bound_of_ordinal_bound (hZF : ZFModel E) {A H : M}
    (hH : IsOrdinal E H) (hAH : Injects E A H) :
    ∃ μ : M, IsCardinal E μ ∧ Injects E A μ ∧ Subset E μ H ∧
      ∀ β : M, E β μ → ¬ Injects E A β := by
  classical
  let φ : Formula 2 := injectsAt 1 0
  obtain ⟨μ, hμ, _⟩ := definable_min hZF (succ hZF H) (isOrdinal_succ hZF hH)
    φ (fun _ : Fin 1 => A)
    ⟨H, (mem_succ hZF H H).mpr (Or.inr rfl), (realize_injectsAt E 1 0 _).mpr hAH⟩
  have hμord := isOrdinal_of_mem (isOrdinal_succ hZF hH) hμ.1
  have hAμ : Injects E A μ := (realize_injectsAt E 1 0 _).mp hμ.2.1
  have hmin : ∀ β : M, E β μ → ¬ Injects E A β := by
    intro β hβ hAβ
    exact hμ.2.2 β ((isOrdinal_succ hZF hH).1 μ hμ.1 β hβ)
      ((realize_injectsAt E 1 0 _).mpr hAβ) hβ
  refine ⟨μ, ⟨hμord, ?_⟩, hAμ, ?_, hmin⟩
  · intro β hβ hμβ
    exact hmin β hβ (injects_trans hZF hAμ hμβ)
  · rcases (mem_succ hZF μ H).mp hμ.1 with hμH | heq
    · exact hH.1 μ hμH
    · subst μ
      exact fun _ hx => hx

/-- A supplied noninjectable ordinal bounds the least such ordinal.
This is minimization, not the unconditional Hartogs existence theorem. -/
theorem exists_hartogs_of_bound (hZF : ZFModel E) {A H : M}
    (hH : IsOrdinal E H) (hnot : ¬ Injects E H A) :
    ∃ κ : M, IsHartogs E κ A ∧ Subset E κ H := by
  classical
  obtain ⟨κ, hκ, _⟩ := definable_min hZF (succ hZF H) (isOrdinal_succ hZF hH)
    injectsFormula.neg (fun _ : Fin 1 => A)
    ⟨H, (mem_succ hZF H H).mpr (Or.inr rfl),
      (realize_neg injectsFormula _).mpr ((realize_injectsFormula E _).not.mpr hnot)⟩
  have hκord := isOrdinal_of_mem (isOrdinal_succ hZF hH) hκ.1
  have hκnot : ¬ Injects E κ A := by
    exact ((realize_injectsFormula E _).not.mp ((realize_neg _ _).mp hκ.2.1))
  refine ⟨κ, ⟨hκord, hκnot, ?_⟩, ?_⟩
  · intro β hβ
    by_contra hn
    apply hκ.2.2 β ((isOrdinal_succ hZF hH).1 κ hκ.1 β hβ) _ hβ
    exact (realize_neg _ _).mpr ((realize_injectsFormula E _).not.mpr hn)
  · rcases (mem_succ hZF κ H).mp hκ.1 with hκH | heq
    · exact hH.1 κ hκH
    · subst κ
      exact fun _ hx => hx

theorem hartogs_isCardinal (hZF : ZFModel E) {κ A : M}
    (h : IsHartogs E κ A) : IsCardinal E κ := by
  refine ⟨h.1, ?_⟩
  intro β hβ hκβ
  exact h.2.1 (injects_trans hZF hκβ (h.2.2 β hβ))

theorem hartogs_unique (hZF : ZFModel E) {κ ν A : M}
    (hκ : IsHartogs E κ A) (hν : IsHartogs E ν A) : κ = ν := by
  rcases ordinal_trichotomy hZF hκ.1 hν.1 with hκν | heq | hνκ
  · exact False.elim (hκ.2.1 (hν.2.2 κ hκν))
  · exact heq
  · exact False.elim (hν.2.1 (hκ.2.2 ν hνκ))

theorem ordinal_mem_hartogs (hZF : ZFModel E) {μ κ : M}
    (hμ : IsOrdinal E μ) (hκ : IsHartogs E κ μ) : E μ κ := by
  rcases ordinal_trichotomy hZF hμ hκ.1 with hμκ | heq | hκμ
  · exact hμκ
  · subst κ
    exact False.elim (hκ.2.1 (injects_refl hZF μ))
  · exact False.elim (hκ.2.1 (injects_of_subset hZF (hμ.1 κ hκμ)))

theorem hartogs_monotone (hZF : ZFModel E) {A B κ ν : M}
    (hAB : Injects E A B) (hκ : IsHartogs E κ A) (hν : IsHartogs E ν B) :
    Subset E κ ν := by
  rcases ordinal_trichotomy hZF hκ.1 hν.1 with hκν | heq | hνκ
  · exact hν.1.1 κ hκν
  · subst ν
    exact fun _ hx => hx
  · exact False.elim (hν.2.1 (injects_trans hZF (hκ.2.2 ν hνκ) hAB))

end Boffa.InternalCardinals
