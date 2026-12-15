import Boffa.BerkeleyEmbeddings
import Boffa.InternalHartogs

/-! Large limit ordinals for the two applications of the Berkeley property. -/
namespace Berkeley
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalCardinals InternalInfiniteCardinals
  InternalCumulativeHierarchy InternalFormulaCodes InternalBoundedAbsoluteness
  InternalInduction
universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

private theorem next_limit {δ : M} (hδ : IsOrdinal E δ) (hw : E (omega hz) δ) :
    ∃ γ, IsOrdinal E γ ∧ E δ γ ∧ ∀ i, E i γ → E (succ hz i) γ := by
  obtain ⟨H,hH,hn⟩ := InternalHartogs.exists_hartogs hz δ
  obtain ⟨γ,hγ,_⟩ := exists_hartogs_of_bound hz (A := δ) hH hn
  have h := ordinal_mem_hartogs hz hδ hγ
  have hω : E (omega hz) γ := hγ.1.1 _ h _ hw
  exact ⟨γ,hγ.1,h,infinite_cardinal_successor_closed hz (hartogs_isCardinal hz hγ)
    (hγ.1.1 _ hω)⟩

/-- A limit β strictly above δ+ω. We exhibit an intervening limit γ above
δ, so even the least successor-closed ordinal above δ lies below β. -/
theorem large_limit {δ : M} (hδ : IsOrdinal E δ) (hw : E (omega hz) δ) :
    ∃ β, IsOrdinal E β ∧ E δ β ∧ (∀ i, E i β → E (succ hz i) β) ∧
      ∃ γ, IsOrdinal E γ ∧ E δ γ ∧ E γ β ∧ ∀ i, E i γ → E (succ hz i) γ := by
  obtain ⟨γ,hγ,hδγ,hlim⟩ := next_limit hz hδ hw
  obtain ⟨β,hβ,hγβ,hlim'⟩ := next_limit hz hγ (hγ.1 _ hδγ _ hw)
  exact ⟨β,hβ,hβ.1 _ hγβ _ hδγ,hlim',γ,hγ,hδγ,hγβ,hlim⟩

end Berkeley
