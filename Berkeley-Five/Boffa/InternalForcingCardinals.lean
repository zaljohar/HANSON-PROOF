import Boffa.InternalPairClosedHull
import Boffa.InternalChoiceWellOrdering
import Boffa.InternalSuccessorCardinals
import Boffa.InternalFamilyClosure
import Boffa.InternalFreshConditions

/-!
# Forcing cardinal witnesses constructed from internal ZFC

For every ground index set, a ground hull closed under ordered pairs
gives a square injection. Internal Choice and Hartogs transfer this to
an infinite initial ordinal and construct its successor cardinal.

Thus all cardinal witnesses needed by the preceding forcing closure
and decision theorems exist from ZFC, for a suitable bound. Identifying
that bound with the manuscript's prescribed successor of |V_(omega^2)|
still requires construction of that particular reservoir and its closure.
-/

namespace Boffa.InternalForcingCardinals

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalChoice InternalCardinals InternalCardinalProducts
  InternalChoiceWellOrdering InternalSuccessorCardinals InternalOmega
  InternalPairClosedHull

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Actual witnesses, packaged as a predicate rather than postulated.
The existence theorem below derives this entire package from ZFC. -/
def Witnesses (hZF : ZFModel E) (X κ μ s e : M) : Prop :=
  IsSuccessorCardinal E κ μ ∧ Subset E (omega hZF) μ ∧
    IsInjection E s (product hZF μ μ) μ ∧ IsInjection E e X μ

/-- For a specified pair-closed reservoir, mu has actual injections in
both directions with that reservoir, and kappa is its successor cardinal. -/
theorem exists_witnesses_of_pairClosed (hZF : ZFModel E) (hAC : Choice E)
    {T : M} (hω : Subset E (omega hZF) T) (hpair : PairClosed E T) :
    ∃ κ μ s e : M, Witnesses hZF T κ μ s e ∧ Injects E μ T := by
  obtain ⟨μ, hμ, hTμ, hμT⟩ := exists_cardinal_representation hZF hAC T
  have hωμ : Subset E (omega hZF) μ :=
    cardinal_subset_of_injects hZF (InternalInfiniteCardinals.omega_isCardinal hZF)
      hμ.1 (injects_mono_domain hZF hω hTμ)
  have hsq : SquareInjects E μ := squareInjects_of_mutual hZF hμT hTμ
    (pairClosed_square hZF hpair)
  obtain ⟨s, hs⟩ := (squareInjects_iff hZF μ).mp hsq
  obtain ⟨κ, hκ⟩ := exists_successorCardinal hZF hμ
  obtain ⟨e, he⟩ := hTμ
  exact ⟨κ, μ, s, e, ⟨hκ, hωμ, hs, he⟩, hμT⟩

/-- No cardinal, square-injection, Hartogs, or closure witness is an
input: they are constructed from ordinary internal ZFC and the set X. -/
theorem exists_witnesses (hZF : ZFModel E) (hAC : Choice E) (X : M) :
    ∃ κ μ s e : M, Witnesses hZF X κ μ s e := by
  obtain ⟨T, hXT, hωT, hpair⟩ := exists_pairClosed_hull hZF X
  obtain ⟨κ, μ, s, e, hw, _⟩ := exists_witnesses_of_pairClosed hZF hAC hωT hpair
  obtain ⟨d, hd⟩ := injects_mono_domain hZF hXT ⟨e, hw.2.2.2⟩
  exact ⟨κ, μ, s, d, hw.1, hw.2.1, hw.2.2.1, hd⟩

theorem witnesses_common_bound (hZF : ZFModel E) {X κ μ s e : M}
    (h : Witnesses hZF X κ μ s e) :
    ∀ β : M, E β κ → ∃ f : M, IsInjection E f β μ :=
  successor_common_bound hZF h.1

theorem witnesses_successorClosed (hZF : ZFModel E) {X κ μ s e : M}
    (h : Witnesses hZF X κ μ s e) :
    InternalFreshConditions.SuccessorClosed hZF κ :=
  successorCardinal_successorClosed hZF h.1 h.2.1

theorem witnesses_nonempty_bound (hZF : ZFModel E) {X κ μ s e : M}
    (h : Witnesses hZF X κ μ s e) : E (empty hZF) κ :=
  h.1.2.1.1.1 μ h.1.2.2.1 (empty hZF)
    (h.2.1 (empty hZF) (empty_mem_omega hZF))

end Boffa.InternalForcingCardinals
