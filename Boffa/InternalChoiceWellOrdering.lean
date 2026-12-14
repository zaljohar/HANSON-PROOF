import Boffa.InternalHartogs
import Boffa.InternalCardinals
import Boffa.InternalInfiniteCardinals

/-!
# Internal wellordering and initial-cardinal bounds from ZFC

Hartogs' bound is proved from ZF. The actual bounded Choice recursion
therefore yields an ordinal bijection for every ground set. Definable
ordinal minimization gives an initial ordinal with actual injections in
both directions. All existence premises are discharged from ZF and the
ordinary internal Axiom of Choice.
-/

namespace Boffa.InternalChoiceWellOrdering

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalCardinals InternalChoice InternalWellOrdering
  InternalOmega InternalInfiniteCardinals

universe u
variable {M : Type u} {E : M → M → Prop}

theorem exists_ordinal_bijection (hZF : ZFModel E) (hAC : Choice E) (A : M) :
    ∃ J f : M, IsOrdinal E J ∧ IsBijection E f J A := by
  obtain ⟨H, hH, hno⟩ := InternalHartogs.exists_hartogs hZF A
  obtain ⟨J, f, hJ, _, hf⟩ := exists_ordinal_bijection_of_bound hZF hAC A hH hno
  exact ⟨J, f, hJ, hf⟩

theorem exists_ordinal_injection (hZF : ZFModel E) (hAC : Choice E) (A : M) :
    ∃ J : M, IsOrdinal E J ∧ Injects E A J := by
  obtain ⟨J, f, hJ, hf⟩ := exists_ordinal_bijection hZF hAC A
  exact ⟨J, hJ, inverse hZF f J A, (inverse_bijection hZF hf).1⟩

/-- Both comparison injections are constructed. No ambient cardinal
or external wellordering of the ground carrier enters the proof. -/
theorem exists_cardinal_representation (hZF : ZFModel E) (hAC : Choice E) (A : M) :
    ∃ μ : M, IsCardinal E μ ∧ Injects E A μ ∧ Injects E μ A := by
  obtain ⟨J, f, hJ, hf⟩ := exists_ordinal_bijection hZF hAC A
  have hAJ : Injects E A J :=
    ⟨inverse hZF f J A, (inverse_bijection hZF hf).1⟩
  obtain ⟨μ, hμ, hAμ, hμJ, _⟩ := exists_cardinal_bound_of_ordinal_bound hZF hJ hAJ
  exact ⟨μ, hμ, hAμ, injects_mono_domain hZF hμJ ⟨f, hf.1⟩⟩

theorem cardinal_representation_unique (hZF : ZFModel E) {A μ ν : M}
    (hμ : IsCardinal E μ) (hν : IsCardinal E ν)
    (hAμ : Injects E A μ) (hμA : Injects E μ A)
    (hAν : Injects E A ν) (hνA : Injects E ν A) : μ = ν :=
  cardinal_eq_of_mutual_injects hZF hμ hν
    (injects_trans hZF hμA hAν) (injects_trans hZF hνA hAμ)

/-- Every ground set has an infinite internal initial-cardinal bound.
The internal natural numbers are included by actual cardinal comparison. -/
theorem exists_infinite_cardinal_bound (hZF : ZFModel E) (hAC : Choice E) (A : M) :
    ∃ μ : M, IsCardinal E μ ∧ Subset E (omega hZF) μ ∧ Injects E A μ := by
  obtain ⟨μ, hμ, hUμ, _⟩ := exists_cardinal_representation hZF hAC
    (binaryUnion hZF A (omega hZF))
  have hAU : Subset E A (binaryUnion hZF A (omega hZF)) :=
    fun x hx => (mem_binaryUnion hZF x A (omega hZF)).mpr (Or.inl hx)
  have hωU : Subset E (omega hZF) (binaryUnion hZF A (omega hZF)) :=
    fun x hx => (mem_binaryUnion hZF x A (omega hZF)).mpr (Or.inr hx)
  have hωμ := injects_mono_domain hZF hωU hUμ
  exact ⟨μ, hμ, cardinal_subset_of_injects hZF (omega_isCardinal hZF) hμ.1 hωμ,
    injects_mono_domain hZF hAU hUμ⟩

end Boffa.InternalChoiceWellOrdering
