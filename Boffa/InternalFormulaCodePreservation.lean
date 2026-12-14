import Boffa.InitialEmbeddingCodes
import Boffa.InternalGroundFunctionPreservation

/-!
# Every internal formula-program code in the manuscript extension is old

The check embedding preserves the entire instruction set, including all
nonstandard natural variable labels and references. The full extension's
proved no-new-finite-sequences theorem, applied to that unrestricted old
target set, then recovers every program graph. Program validity is reflected
by the general initial-embedding transport lemmas. Consequently the whole
internal code set is exactly the check image of the ground code set.

No hypothesis places code objects inside the manuscript rank reservoir.
-/

namespace Boffa.InternalFormulaCodePreservation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalFullNameDecisions InternalNoNewSubsets
  InternalGroundFunctionPreservation InternalFiniteSequences InternalFormulaCodes
  GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

section Interpretation

variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

local notation "F" => atomic hZF hAC I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "j" => embedding hZF hAC I G hG
local notation "J" => groundEmbedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG

theorem preserved_instructionSet : j (instructionSet hZF) = instructionSet hQ :=
  InitialEmbedding.map_instructionSet J hZF hQ

theorem checked_program_iff (p n : M) :
    IsProgram EQ (j p) (j n) ↔ IsProgram E p n := InitialEmbedding.program_iff J hZF hQ p n

theorem checked_code_iff (p : M) : IsCode EQ (j p) ↔ IsCode E p :=
  InitialEmbedding.code_iff J hZF hQ p

/-- Every code of the full quotient, not merely an already checked code,
is the check image of an actual valid ground program graph. -/
theorem no_new_codes (p : Q) (hp : IsCode EQ p) :
    ∃ q : M, IsCode E q ∧ p = j q := by
  have hs : IsFiniteSequence EQ p (j (instructionSet hZF)) := by
    rw [preserved_instructionSet hZF hAC I G hG]
    exact code_finiteSequence hQ hp
  obtain ⟨q, _, hpq⟩ := no_new_finite_sequences hZF hAC I (instructionSet hZF) G hG p hs
  refine ⟨q, ?_, hpq⟩
  exact (checked_code_iff hZF hAC I G hG q).mp (hpq ▸ hp)

theorem code_iff_old (p : Q) : IsCode EQ p ↔ ∃ q : M, IsCode E q ∧ p = j q := by
  constructor
  · exact no_new_codes hZF hAC I G hG p
  · rintro ⟨q, hq, rfl⟩
    exact (checked_code_iff hZF hAC I G hG q).mpr hq

/-- The complete code set, with all internally finite program lengths,
is preserved as an actual quotient set. -/
theorem preserved_codes : j (codes hZF) = codes hQ := by
  apply ZFModel.extensionality hQ
  intro p
  rw [mem_codes hQ]
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := InitialEmbedding.members J (codes hZF) p hp
    exact (checked_code_iff hZF hAC I G hG q).mpr ((mem_codes hZF q).mp hq)
  · intro hp
    obtain ⟨q, hq, rfl⟩ := no_new_codes hZF hAC I G hG p hp
    exact (embedding_member hZF hAC I G hG q (codes hZF)).mpr ((mem_codes hZF q).mpr hq)

theorem member_codes_iff_old (p : Q) :
    EQ p (codes hQ) ↔ ∃ q : M, E q (codes hZF) ∧ p = j q := by
  rw [mem_codes hQ, code_iff_old hZF hAC I G hG p]
  simp only [mem_codes hZF]

/-- The recovered ground code is unique, by the actual check embedding. -/
theorem exists_unique_ground_code (p : Q) (hp : IsCode EQ p) :
    ∃! q : M, IsCode E q ∧ p = j q := by
  obtain ⟨q, hq, hpq⟩ := no_new_codes hZF hAC I G hG p hp
  exact ⟨q, ⟨hq, hpq⟩,
    fun q' hq' => embedding_injective hZF hAC I G hG (hq'.2.symm.trans hpq)⟩

end Interpretation

end Boffa.InternalFormulaCodePreservation
