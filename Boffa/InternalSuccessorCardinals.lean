import Boffa.InternalHartogs
import Boffa.InternalCardinals
import Boffa.InternalInfiniteCardinals

/-!
# Actual least noninjectable ordinals and successor cardinals

Internal Hartogs and definable minimization construct the least ordinal
not injecting into each ground set. For an initial ordinal mu, that
object is exactly the least initial ordinal strictly above mu. The
common-bound injections used by the forcing closure theorem are derived.
-/

namespace Boffa.InternalSuccessorCardinals

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalCardinals InternalOmega InternalInfiniteCardinals

universe u
variable {M : Type u} {E : M → M → Prop}

def IsSuccessorCardinal (E : M → M → Prop) (κ μ : M) : Prop :=
  IsCardinal E μ ∧ IsCardinal E κ ∧ E μ κ ∧
    ∀ ν : M, IsCardinal E ν → E μ ν → Subset E κ ν

def successorCardinalFormula : Formula 2 :=
  (cardinalAt 1).and ((cardinalAt 0).and ((Formula.member 1 0).and
    (.all ((cardinalAt 0).implies ((Formula.member 2 0).implies
      (subsetFormula.rename (binaryVars 1 0)))))))

@[simp]
theorem realize_successorCardinalFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E successorCardinalFormula env ↔ IsSuccessorCardinal E (env 0) (env 1) := by
  simp only [successorCardinalFormula, realize_and, realize_cardinalAt,
    Realize, realize_rename, realize_subsetFormula, IsSuccessorCardinal]
  rfl

theorem exists_least_hartogs (hZF : ZFModel E) (A : M) :
    ∃ κ : M, IsHartogs E κ A := by
  obtain ⟨H, hH, hno⟩ := InternalHartogs.exists_hartogs hZF A
  obtain ⟨κ, hκ, _⟩ := exists_hartogs_of_bound hZF hH hno
  exact ⟨κ, hκ⟩

noncomputable def hartogs (hZF : ZFModel E) (A : M) : M :=
  Classical.choose (exists_least_hartogs hZF A)

theorem isHartogs_hartogs (hZF : ZFModel E) (A : M) :
    IsHartogs E (hartogs hZF A) A := Classical.choose_spec (exists_least_hartogs hZF A)

theorem successorCardinal_of_hartogs (hZF : ZFModel E) {κ μ : M}
    (hμ : IsCardinal E μ) (hκ : IsHartogs E κ μ) : IsSuccessorCardinal E κ μ := by
  refine ⟨hμ, hartogs_isCardinal hZF hκ, ordinal_mem_hartogs hZF hμ.1 hκ, ?_⟩
  intro ν hν hμν
  rcases ordinal_trichotomy hZF hκ.1 hν.1 with hκν | heq | hνκ
  · exact hν.1.1 κ hκν
  · subst ν
    exact fun _ hx => hx
  · exact False.elim (hν.2 μ hμν (hκ.2.2 ν hνκ))

/-- The common injection bound follows even from the usual minimal
initial-ordinal characterization of the successor cardinal. -/
theorem successor_common_bound (hZF : ZFModel E) {κ μ : M}
    (h : IsSuccessorCardinal E κ μ) :
    ∀ β : M, E β κ → Injects E β μ := by
  intro β hβ
  have hβord := isOrdinal_of_mem h.2.1.1 hβ
  obtain ⟨ν, hν, hβν, hνβ, _⟩ := exists_cardinal_bound_of_ordinal_bound
    hZF hβord (injects_refl hZF β)
  have hνμ : Subset E ν μ := by
    rcases ordinal_trichotomy hZF hν.1 h.1.1 with hνμ | heq | hμν
    · exact h.1.1.1 ν hνμ
    · subst ν
      exact fun _ hx => hx
    · have hκν := h.2.2.2 ν hν hμν
      exact False.elim (not_mem_self hZF β (hνβ β (hκν β hβ)))
  exact injects_mono_target hβν hνμ

theorem hartogs_of_successorCardinal (hZF : ZFModel E) {κ μ : M}
    (h : IsSuccessorCardinal E κ μ) : IsHartogs E κ μ :=
  ⟨h.2.1.1, h.2.1.2 μ h.2.2.1, successor_common_bound hZF h⟩

theorem successorCardinal_iff_hartogs (hZF : ZFModel E) {κ μ : M}
    (hμ : IsCardinal E μ) :
    IsSuccessorCardinal E κ μ ↔ IsHartogs E κ μ :=
  ⟨hartogs_of_successorCardinal hZF, successorCardinal_of_hartogs hZF hμ⟩

theorem exists_successorCardinal (hZF : ZFModel E) {μ : M}
    (hμ : IsCardinal E μ) : ∃ κ : M, IsSuccessorCardinal E κ μ :=
  ⟨hartogs hZF μ, successorCardinal_of_hartogs hZF hμ (isHartogs_hartogs hZF μ)⟩

theorem successorCardinal_unique (hZF : ZFModel E) {κ ν μ : M}
    (hκ : IsSuccessorCardinal E κ μ) (hν : IsSuccessorCardinal E ν μ) : κ = ν :=
  hartogs_unique hZF (hartogs_of_successorCardinal hZF hκ)
    (hartogs_of_successorCardinal hZF hν)

theorem successorCardinal_successorClosed (hZF : ZFModel E) {κ μ : M}
    (h : IsSuccessorCardinal E κ μ) (hω : Subset E (omega hZF) μ) :
    ∀ β : M, E β κ → E (succ hZF β) κ := by
  apply infinite_cardinal_successor_closed hZF h.2.1
  intro x hx
  exact h.2.1.1.1 μ h.2.2.1 x (hω x hx)

end Boffa.InternalSuccessorCardinals
