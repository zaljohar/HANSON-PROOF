import Boffa.InternalRowEnumeration
import Boffa.InternalTupleTransport
import Boffa.InternalGroundFunctionPreservation

/-!
# Ground index recovery for every actual finite tuple of generic rows

The actual row bijection induces an actual bijection on the complete internal
finite-sequence sets. Its inverse image is a finite sequence in the old key
product, hence is itself old. This recovers a unique ground index sequence,
including all internally finite lengths and all internal positions.

This result starts with a tuple of rows. It does not assert that an arbitrary
tuple of elements of the transitive closure of the copied graph is a row tuple.
-/

namespace Boffa.InternalRowTupleRecovery

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalRankReservoir InternalFullNameDecisions InternalGenericRows
  InternalGraphReadout InternalRowEnumeration InternalTupleTransport
  InternalFiniteSequences InternalWellOrdering GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

section Interpretation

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

noncomputable def rowTupleFunction : Q :=
  tupleMap hQ rows (j Keys) Rows

/-- A single actual graph transports all internally finite row-index tuples. -/
theorem rowTuple_bijection :
    IsBijection EQ (rowTupleFunction hZF hAC I G hG)
      (finiteSequences hQ (j Keys)) (finiteSequences hQ Rows) :=
  tupleMap_bijection hQ (row_bijection hZF hAC I G hG)

/-- Its entire domain is the image of the complete ground sequence set. -/
theorem rowTuple_old_domain_bijection :
    IsBijection EQ (rowTupleFunction hZF hAC I G hG)
      (j (finiteSequences hZF Keys)) (finiteSequences hQ Rows) := by
  rw [InternalGroundFunctionPreservation.preserved_finiteSequences hZF hAC I Keys G hG]
  exact rowTuple_bijection hZF hAC I G hG

/-- Every actual internally finite row tuple has a unique ground index tuple. -/
theorem exists_unique_ground_indices {s : Q}
    (hs : IsFiniteSequence EQ s Rows) :
    ∃! b : M, IsFiniteSequence E b Keys ∧ TupleImage EQ rows (j b) s := by
  obtain ⟨t, ht, himage⟩ := exists_preimage hQ (row_bijection hZF hAC I G hG) hs
  obtain ⟨b, hb, htb⟩ :=
    InternalGroundFunctionPreservation.no_new_finite_sequences hZF hAC I Keys G hG t ht
  subst t
  refine ⟨b, ⟨hb, himage⟩, ?_⟩
  intro b' hb'
  apply (J).injective
  exact image_injective hQ (row_bijection hZF hAC I G hG).1
    (((J).finiteSequence_iff hZF hQ b' Keys).mpr hb'.1) ht hb'.2 himage

/-- Exact values at every quotient position, with an actual ground position
and ground row key. No external enumeration of the tuple is used. -/
theorem rel_recovered_tuple {b : M} {s : Q}
    (hb : IsFiniteSequence E b Keys) (himage : TupleImage EQ rows (j b) s)
    (k r : Q) :
    Rel EQ s k r ↔ ∃ a x i : M,
      Rel E b a (orderedPair hZF x i) ∧ E x I ∧ E i (kappa hZF hAC) ∧
        k = j a ∧ r = row hZF hAC I G hG x i := by
  constructor
  · intro hkr
    obtain ⟨key, hkkey, hkeyr⟩ := (himage k r).mp hkr
    obtain ⟨x, i, hx, hi, rfl, rfl⟩ :=
      (rel_rowFunction hZF hAC I G hG key r).mp hkeyr
    obtain ⟨n, _, hbn⟩ := hb
    have hkn := (rel_typed hQ ((J).map_function hZF hQ hbn).1.1 hkkey).1
    obtain ⟨a, _, rfl⟩ := (J).members n k hkn
    exact ⟨a, x, i, ((J).rel_iff hZF hQ b a (orderedPair hZF x i)).mp hkkey,
      hx, hi, rfl, rfl⟩
  · rintro ⟨a, x, i, haxi, hx, hi, rfl, rfl⟩
    exact (himage (j a) (row hZF hAC I G hG x i)).mpr
      ⟨j (orderedPair hZF x i),
        ((J).rel_iff hZF hQ b a (orderedPair hZF x i)).mpr haxi,
        row_rel hZF hAC I G hG hx hi⟩

/-- A convenient reflected relation at arbitrary ground internal positions. -/
theorem rel_recovered_tuple_at {b : M} {s : Q}
    (himage : TupleImage EQ rows (j b) s)
    (a : M) {x i : M} (hx : E x I) (hi : E i (kappa hZF hAC)) :
    Rel EQ s (j a) (row hZF hAC I G hG x i) ↔
      Rel E b a (orderedPair hZF x i) := by
  constructor
  · intro har
    obtain ⟨key, hakey, hkeyr⟩ :=
      (himage (j a) (row hZF hAC I G hG x i)).mp har
    obtain ⟨y, k, hy, hk, rfl, hrow⟩ :=
      (rel_rowFunction hZF hAC I G hG key (row hZF hAC I G hG x i)).mp hkeyr
    obtain ⟨rfl, rfl⟩ := (row_eq_iff hZF hAC G hG hx hi hy hk).mp hrow
    exact ((J).rel_iff hZF hQ b a (orderedPair hZF x i)).mp hakey
  · intro haxi
    exact (himage (j a) (row hZF hAC I G hG x i)).mpr
      ⟨j (orderedPair hZF x i),
        ((J).rel_iff hZF hQ b a (orderedPair hZF x i)).mpr haxi,
        row_rel hZF hAC I G hG hx hi⟩

end Interpretation

end Boffa.InternalRowTupleRecovery
