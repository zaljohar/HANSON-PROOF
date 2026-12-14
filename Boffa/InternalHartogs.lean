import Boffa.InternalOrderTypes
import Boffa.InternalWellOrderTransport

/-!
# Hartogs bounds inside arbitrary ground models

The codes of wellorders on subsets of A form an actual bounded ground set.
Replacement collects their unique ordinal order types. The successor of the
union of those types cannot inject into A: transporting such an injection
would place that very successor among the collected order types.
-/

namespace Boffa.InternalHartogs

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalRelationOperations InternalOrdinals
  InternalWellOrders InternalOrderTypes InternalWellOrdering InternalWellOrderTransport

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Slot `[c]`: c codes a domain and a relation wellordering that domain. -/
def wellOrderCodeFormula : Formula 1 :=
  ((orderedPairAt 2 1 0).and (wellOrderAt 0 1)).exists_.exists_

@[simp]
theorem realize_wellOrderCodeFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E wellOrderCodeFormula env ↔
      ∃ D r : M, IsOrderedPair E (env 0) D r ∧ IsWellOrder E r D := by
  simp only [wellOrderCodeFormula, realize_exists, realize_and,
    realize_orderedPairAt, realize_wellOrderAt]
  rfl

/-- Slots `[c,alpha]`: alpha is the ordinal type of the coded wellorder. -/
def orderTypeCodeFormula : Formula 2 :=
  ((orderedPairAt 2 1 0).and (orderTypeAt 0 1 3)).exists_.exists_

@[simp]
theorem realize_orderTypeCodeFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E orderTypeCodeFormula env ↔
      ∃ D r : M, IsOrderedPair E (env 0) D r ∧ IsOrderType E r D (env 1) := by
  simp only [orderTypeCodeFormula, realize_exists, realize_and,
    realize_orderedPairAt, realize_orderTypeAt]
  rfl

theorem coded_pair_components (hZF : ZFModel E) {c D r D' r' : M}
    (hc : IsOrderedPair E c D r) (hc' : IsOrderedPair E c D' r') :
    D = D' ∧ r = r' := by
  apply (orderedPair_eq_iff hZF D r D' r').mp
  exact ((isOrderedPair_iff hZF c D r).mp hc).symm.trans
    ((isOrderedPair_iff hZF c D' r').mp hc')

/-- Wellorder codes are separated from P(A) × P(A×A). The relation can
have harmless extra pairs outside its indicated subset domain. -/
theorem exists_wellOrderCodes (hZF : ZFModel E) (A : M) :
    ∃ C : M, ∀ c : M, E c C ↔
      ∃ D r : M, Subset E D A ∧ Subset E r (product hZF A A) ∧
        IsOrderedPair E c D r ∧ IsWellOrder E r D := by
  obtain ⟨C, hC⟩ := hZF.separation 0 wellOrderCodeFormula Fin.elim0
    (product hZF (power hZF A) (power hZF (product hZF A A)))
  refine ⟨C, ?_⟩
  intro c
  rw [hC c, realize_wellOrderCodeFormula]
  constructor
  · rintro ⟨hbound, D, r, hpair, hWO⟩
    obtain ⟨D', hD', r', hr', hc⟩ := (mem_product hZF c _ _).mp hbound
    have hc' : IsOrderedPair E c D' r' := (isOrderedPair_iff hZF c D' r').mpr hc
    obtain ⟨hDD', hrr'⟩ := coded_pair_components hZF hpair hc'
    subst D'
    subst r'
    exact ⟨D, r, (mem_power hZF D A).mp hD',
      (mem_power hZF r (product hZF A A)).mp hr', hpair, hWO⟩
  · rintro ⟨D, r, hDA, hrA, hpair, hWO⟩
    exact ⟨(mem_product hZF c _ _).mpr
      ⟨D, (mem_power hZF D A).mpr hDA,
        r, (mem_power hZF r (product hZF A A)).mpr hrA,
        (isOrderedPair_iff hZF c D r).mp hpair⟩,
      D, r, hpair, hWO⟩

/-- Replacement collects exactly the ordinal types of wellorders on
ground subsets of A. The supplied theorem is an internal order-type
existence and uniqueness result, instantiated below by its proved version. -/
theorem exists_orderTypeCollection (hZF : ZFModel E) (A : M)
    (hTypes : ∀ r D : M, IsWellOrder E r D → ∃! α : M, IsOrderType E r D α) :
    ∃ T : M, ∀ α : M, E α T ↔
      ∃ D r : M, Subset E D A ∧ Subset E r (product hZF A A) ∧
        IsWellOrder E r D ∧ IsOrderType E r D α := by
  obtain ⟨C, hC⟩ := exists_wellOrderCodes hZF A
  have hfun : ∀ c : M, E c C → ∃! α : M,
      Realize E orderTypeCodeFormula (extend c (extend α Fin.elim0)) := by
    intro c hc
    obtain ⟨D, r, _, _, hpair, hWO⟩ := (hC c).mp hc
    obtain ⟨α, hα, huniq⟩ := hTypes r D hWO
    refine ⟨α, (realize_orderTypeCodeFormula E _).mpr ⟨D, r, hpair, hα⟩, ?_⟩
    intro β hβ
    obtain ⟨D', r', hpair', htype⟩ := (realize_orderTypeCodeFormula E _).mp hβ
    obtain ⟨hDD', hrr'⟩ := coded_pair_components hZF hpair hpair'
    subst D'
    subst r'
    exact huniq β htype
  obtain ⟨T, hT⟩ := hZF.replacement 0 orderTypeCodeFormula Fin.elim0 C hfun
  refine ⟨T, ?_⟩
  intro α
  rw [hT α]
  constructor
  · rintro ⟨c, hc, hα⟩
    obtain ⟨D, r, hDA, hrA, hpair, hWO⟩ := (hC c).mp hc
    obtain ⟨D', r', hpair', htype⟩ := (realize_orderTypeCodeFormula E _).mp hα
    obtain ⟨hDD', hrr'⟩ := coded_pair_components hZF hpair hpair'
    subst D'
    subst r'
    exact ⟨D, r, hDA, hrA, hWO, htype⟩
  · rintro ⟨D, r, hDA, hrA, hWO, htype⟩
    let c := orderedPair hZF D r
    have hpair : IsOrderedPair E c D r := (isOrderedPair_iff hZF c D r).mpr rfl
    exact ⟨c, (hC c).mpr ⟨D, r, hDA, hrA, hpair, hWO⟩,
      (realize_orderTypeCodeFormula E _).mpr ⟨D, r, hpair, htype⟩⟩

/-- Hartogs' argument from the internal order-type theorem, using only
ground collections, Replacement, Union and ordinal comparison. -/
theorem exists_hartogs_of_orderTypes (hZF : ZFModel E) (A : M)
    (hTypes : ∀ r D : M, IsWellOrder E r D → ∃! α : M, IsOrderType E r D α) :
    ∃ H : M, IsOrdinal E H ∧ ¬ ∃ e : M, IsInjection E e H A := by
  obtain ⟨T, hT⟩ := exists_orderTypeCollection hZF A hTypes
  have hOrd : ∀ α : M, E α T → IsOrdinal E α := by
    intro α hα
    obtain ⟨D, r, _, _, _, htype⟩ := (hT α).mp hα
    exact htype.1
  let H := succ hZF (union hZF T)
  have hH : IsOrdinal E H := isOrdinal_succ hZF (isOrdinal_union hZF hOrd)
  refine ⟨H, hH, ?_⟩
  rintro ⟨e, he⟩
  let D := range hZF e A
  let r := transport hZF e A
  have hDA : Subset E D A := range_subset hZF e A
  have hrA : Subset E r (product hZF A A) := by
    apply (relation_iff_subset_product hZF r A A).mp
    exact relation_mono (transport_relation hZF e A) hDA hDA
  have hWO : IsWellOrder E r D := transport_wellOrder hZF hH he
  obtain ⟨f, hf, horder⟩ := transport_isomorphism hZF he
  have htype : IsOrderType E r D H := ⟨hH, f, hf.1, hf.2, horder⟩
  have hHT : E H T := (hT H).mpr ⟨D, r, hDA, hrA, hWO, htype⟩
  have hsub : Subset E H (union hZF T) := subset_union_of_mem hZF hHT
  have hmem : E (union hZF T) H := (mem_succ hZF _ _).mpr (Or.inr rfl)
  exact not_mem_self hZF (union hZF T) (hsub (union hZF T) hmem)

/-- Internal Hartogs' theorem, derived from the represented ZF axioms.
No non-injectable-ordinal witness or order-type callback is assumed. -/
theorem exists_hartogs (hZF : ZFModel E) (A : M) :
    ∃ H : M, IsOrdinal E H ∧ ¬ ∃ e : M, IsInjection E e H A :=
  exists_hartogs_of_orderTypes hZF A
    (fun _ _ hWO => exists_unique_orderType hZF hWO)

end Boffa.InternalHartogs
