import Boffa.InternalSeedTableCoding
import Boffa.InternalRowTupleRecovery
import Boffa.InitialEmbeddingCodes

/-!
# Old code tables and old row-index tuples for mixed seed tables

An actual internally finite table may contain the supplied quotient object
A, checked old data, and generic rows. The generic coding construction
separates it into a code table and an actual row tuple. The complete code
space is checked ground data, so ground finite-sequence preservation makes
the whole code table old. The actual row bijection then recovers one whole
ground index tuple for the row tuple.

The original value table and A are not assumed old. Every graph and finite
length in the conclusion is an actual model object, including nonstandard
internally finite lengths. No additional model axiom is introduced.
-/

namespace Boffa.InternalGroundSeedTables

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalRankReservoir InternalFullNameDecisions InternalGenericRows
  InternalGraphReadout InternalRowEnumeration InternalTupleTransport InternalOmega
  InternalFiniteSequences InternalSeedTableCoding InternalSeedTableDecoding
  GenericQuotient

universe u v
variable {M : Type u} {E : M → M → Prop}

section InitialTransport

variable {N : Type v} {F : N → N → Prop}

theorem map_binaryUnion (j : InitialEmbedding E F) (hM : ZFModel E) (hN : ZFModel F)
    (O P : M) : j (binaryUnion hM O P) = binaryUnion hN (j O) (j P) := by
  apply hN.extensionality
  intro z
  rw [j.member_image, mem_binaryUnion hN]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_binaryUnion hM x O P).mp hx with hx | hx
    · exact Or.inl ((j.mem_iff x O).mpr hx)
    · exact Or.inr ((j.mem_iff x P).mpr hx)
  · rintro (hz | hz)
    · obtain ⟨x, hx, rfl⟩ := j.members O z hz
      exact ⟨x, (mem_binaryUnion hM x O P).mpr (Or.inl hx), rfl⟩
    · obtain ⟨x, hx, rfl⟩ := j.members P z hz
      exact ⟨x, (mem_binaryUnion hM x O P).mpr (Or.inr hx), rfl⟩

theorem map_insert (j : InitialEmbedding E F) (hM : ZFModel E) (hN : ZFModel F)
    (a O : M) : j (insert hM a O) = insert hN (j a) (j O) := by
  change j (binaryUnion hM (singleton hM a) O) =
    binaryUnion hN (singleton hN (j a)) (j O)
  rw [map_binaryUnion j hM hN, j.map_singleton hM hN]

theorem map_tags (j : InitialEmbedding E F) (hM : ZFModel E) (hN : ZFModel F) :
    j (tags hM) = tags hN := by
  simp only [tags, map_insert j hM hN, j.map_pair hM hN, j.map_numeral hM hN]

/-- The entire code target is old, including all internal natural payloads. -/
theorem map_codeSpace (j : InitialEmbedding E F) (hM : ZFModel E) (hN : ZFModel F)
    (O : M) : j (codeSpace hM O) = codeSpace hN (j O) := by
  simp only [codeSpace, j.map_product hM hN, map_tags j hM hN,
    map_binaryUnion j hM hN, j.map_omega hM hN]

end InitialTransport

section Forcing

variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

local notation "F" => atomic hZF hAC I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "j" => InternalNoNewSubsets.embedding hZF hAC I G hG
local notation "J" => InternalCopiedGraph.initialEmbedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG
local notation "Keys" => product hZF I (kappa hZF hAC)
local notation "Rows" => rowSet hZF hAC I G hG
local notation "rows" => rowFunction hZF hAC I G hG

theorem checked_codeSpace (O : M) : j (codeSpace hZF O) = codeSpace hQ (j O) :=
  map_codeSpace J hZF hQ O

/-- Recover a whole old code table and a whole old row-index tuple while
retaining the exact decoder equation for the original quotient table.
The actual code-table domain is the original supplied internal natural n. -/
theorem exists_ground_coding (O : M) {A v n : Q}
    (hn : IsNatural EQ n)
    (hv : IsFunction EQ v n (insert hQ A (binaryUnion hQ (j O) Rows))) :
    ∃ c b : M, ∃ s : Q,
      IsFiniteSequence E c (codeSpace hZF O) ∧
      IsFiniteSequence E b Keys ∧ IsFiniteSequence EQ s Rows ∧
      IsFunction EQ (j c) n (j (codeSpace hZF O)) ∧
      TupleImage EQ rows (j b) s ∧ Decode EQ A (j c) s v := by
  obtain ⟨cQ, s, hcQ, hs, hdecode⟩ := exists_coding hQ hn hv
  have hcOld : IsFunction EQ cQ n (j (codeSpace hZF O)) := by
    rw [checked_codeSpace hZF hAC I G hG O]
    exact hcQ
  obtain ⟨c, hc, hcEq⟩ :=
    InternalGroundFunctionPreservation.no_new_finite_sequences hZF hAC I
      (codeSpace hZF O) G hG cQ ⟨n, hn, hcOld⟩
  obtain ⟨b, ⟨hb, himage⟩, _⟩ :=
    InternalRowTupleRecovery.exists_unique_ground_indices hZF hAC I G hG hs
  exact ⟨c, b, s, hc, hb, hs, hcEq ▸ hcOld, himage, hcEq ▸ hdecode⟩

/-- A convenience endpoint when the actual table is supplied as an
internally finite sequence rather than with its domain exposed. -/
theorem exists_ground_coding_of_finiteSequence (O : M) {A v : Q}
    (hv : IsFiniteSequence EQ v (insert hQ A (binaryUnion hQ (j O) Rows))) :
    ∃ c b : M, ∃ s : Q,
      IsFiniteSequence E c (codeSpace hZF O) ∧
      IsFiniteSequence E b Keys ∧ IsFiniteSequence EQ s Rows ∧
      TupleImage EQ rows (j b) s ∧ Decode EQ A (j c) s v := by
  obtain ⟨n, hn, hv⟩ := hv
  obtain ⟨c, b, s, hc, hb, hs, _, himage, hdecode⟩ :=
    exists_ground_coding hZF hAC I G hG O hn hv
  exact ⟨c, b, s, hc, hb, hs, himage, hdecode⟩

end Forcing

end Boffa.InternalGroundSeedTables
