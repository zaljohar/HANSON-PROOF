import Boffa.InternalConstructibleChoice
import Boffa.InternalTreeFiniteAgreement

namespace Boffa.BoffaTheory

open MembershipLanguage InternalSets InternalHierarchyZF

/-- The empty-seed constructible model in any countable model of ZF
is countable and satisfies every ZFC axiom. -/
theorem conZFC_of_conZF (h : ConZF) : ConZFC := by
  obtain ⟨M,hM,E,hz⟩ := conZF_iff.mp h
  letI : Countable M := hM
  exact conZFC_iff.mpr ⟨Inner E (empty hz),inferInstance,innerMem E (empty hz),
    zfModel hz (empty hz),InternalConstructibleChoice.inner_choice hz⟩

/-- Boffa's forward relative consistency theorem from ordinary ZF. -/
theorem conBoffa_of_conZF : ConZF → ConBoffa :=
  fun h => conBoffa_of_conZFC (conZFC_of_conZF h)

/-- One countable ZF model, with one external membership automorphism
witnessing the required internal Scott-cardinal power-set shift. -/
theorem countableShift_of_countableZF (h : CountableZF) : CountableShift :=
  conBoffa_iff.mp (conBoffa_of_conZF (conZF_iff.mpr h))

end Boffa.BoffaTheory
