import Boffa.InternalCopiedGraph
import Boffa.InternalTupleTransport
import Boffa.InternalCopyPullback

/-!
# Actual copied tuples and their ground pullbacks

The actual vertex-copy bijection induces an actual bijection on the entire
internally finite sequence sets. Short-sequence preservation identifies its
source with the check image of the ground sequence set. Quotient Separation
and no-new-subsets then produce the ground pullback of every quotient set.
The finite-stabilizer conclusion of manuscript Lemma 2 is not claimed here.
-/

namespace Boffa.InternalCopiedTuples

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalWellOrdering InternalChoice InternalRankReservoir
  InternalFullNameDecisions InternalNoNewSubsets InternalCopiedGraph
  InternalGenericVertices InternalFiniteSequences InternalTupleTransport GenericQuotient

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
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG

/-- All tuples in the quotient over the actual copied subdomain. -/
noncomputable def copiedTupleSet (U : M) : Q :=
  finiteSequences hQ (subvertexSet hZF hAC I G hG U)

/-- This is an actual quotient function graph, not an external list map. -/
noncomputable def tupleCopy (U : M) : Q :=
  tupleMap hQ (subcopyFunction hZF hAC I G hG U)
    (j U) (subvertexSet hZF hAC I G hG U)

theorem tupleCopy_bijection {U : M} (hU : Subset E U I) :
    IsBijection EQ (tupleCopy hZF hAC I G hG U)
      (j (finiteSequences hZF U)) (copiedTupleSet hZF hAC I G hG U) := by
  rw [InternalGroundFunctionPreservation.preserved_finiteSequences hZF hAC I U G hG]
  exact tupleMap_bijection hQ (subcopy_bijection hZF hAC I G hG hU)

theorem rel_tupleCopy (U : M) (s t : Q) :
    Rel EQ (tupleCopy hZF hAC I G hG U) s t ↔
      IsFiniteSequence EQ s (j U) ∧
      IsFiniteSequence EQ t (subvertexSet hZF hAC I G hG U) ∧
      TupleImage EQ (subcopyFunction hZF hAC I G hG U) s t :=
  rel_tupleMap hQ _ _ _ s t

/-- Every internally finite ground tuple has one actual copied tuple. -/
theorem exists_unique_copied_tuple {U s : M} (hU : Subset E U I)
    (hs : IsFiniteSequence E s U) :
    ∃! t : Q, Rel EQ (tupleCopy hZF hAC I G hG U) (j s) t := by
  have hf := (tupleCopy_bijection hZF hAC I G hG hU).1.1
  have hsS : EQ (j s) (j (finiteSequences hZF U)) :=
    (embedding_member hZF hAC I G hG s _).mpr ((mem_finiteSequences hZF U s).mpr hs)
  obtain ⟨t, hst⟩ := hf.2 (j s) hsS
  exact ⟨t, hst, fun t' hst' => hf.1.2 (j s) t' t hst' hst⟩

/-- The tuple graph is exactly the pointwise copy at all old indices.
Its old tuple may have an externally nonstandard finite length. -/
theorem copied_tuple_values {U s : M} (hU : Subset E U I)
    (hs : IsFiniteSequence E s U) {t : Q}
    (hst : Rel EQ (tupleCopy hZF hAC I G hG U) (j s) t) (k : M) (y : Q) :
    Rel EQ t (j k) y ↔ ∃ x : M, Rel E s k x ∧ y = vertex hZF hAC I G hG x := by
  have himage := ((rel_tupleCopy hZF hAC I G hG U (j s) t).mp hst).2.2
  rw [himage (j k) y]
  let J := initialEmbedding hZF hAC I G hG
  constructor
  · rintro ⟨z, hkz, hzy⟩
    obtain ⟨x, _, rfl, hy⟩ := (rel_subcopyFunction hZF hAC I G hG hU z y).mp hzy
    exact ⟨x, (J.rel_iff hZF hQ s k x).mp hkz, hy⟩
  · rintro ⟨x, hkx, hy⟩
    obtain ⟨n, _, hsn⟩ := hs
    have hxU := (rel_typed hZF hsn.1.1 hkx).2
    exact ⟨j x, (J.rel_iff hZF hQ s k x).mpr hkx,
      (rel_subcopyFunction hZF hAC I G hG hU _ _).mpr ⟨x, hxU, rfl, hy⟩⟩

/-- Every quotient subset, and in fact every quotient object Z, has an
actual ground pullback along the constructed copied-tuple bijection. -/
theorem exists_ground_tuple_pullback {U : M} (hUI : Subset E U I)
    (hUD : Subset E U (reservoir hZF)) (Z : Q) :
    ∃ Y : M, Subset E Y (finiteSequences hZF U) ∧
      ∀ s : M, IsFiniteSequence E s U → ∀ t : Q,
        Rel EQ (tupleCopy hZF hAC I G hG U) (j s) t → (E s Y ↔ EQ t Z) := by
  have hf := (tupleCopy_bijection hZF hAC I G hG hUI).1.1.1.2
  obtain ⟨Y, hY, hpull⟩ := InternalCopyPullback.exists_ground_pullback_functional
    hZF hAC (finiteSequences_subset_reservoir hZF hUD) G hG
    (tupleCopy hZF hAC I G hG U) Z hf
  exact ⟨Y, hY, fun s hs t hst => hpull s ((mem_finiteSequences hZF U s).mpr hs) t hst⟩

/-- The actual old pullback is unique among ground subsets of the tuple domain. -/
theorem ground_tuple_pullback_unique {U Y Y' : M} (hUI : Subset E U I) (Z : Q)
    (hY : Subset E Y (finiteSequences hZF U))
    (hY' : Subset E Y' (finiteSequences hZF U))
    (hpull : ∀ s : M, IsFiniteSequence E s U → ∀ t : Q,
      Rel EQ (tupleCopy hZF hAC I G hG U) (j s) t → (E s Y ↔ EQ t Z))
    (hpull' : ∀ s : M, IsFiniteSequence E s U → ∀ t : Q,
      Rel EQ (tupleCopy hZF hAC I G hG U) (j s) t → (E s Y' ↔ EQ t Z)) : Y = Y' := by
  apply hZF.extensionality
  intro s
  constructor
  · intro hs
    have hsS := (mem_finiteSequences hZF U s).mp (hY s hs)
    obtain ⟨t, hst, _⟩ := exists_unique_copied_tuple hZF hAC I G hG hUI hsS
    exact (hpull' s hsS t hst).mpr ((hpull s hsS t hst).mp hs)
  · intro hs
    have hsS := (mem_finiteSequences hZF U s).mp (hY' s hs)
    obtain ⟨t, hst, _⟩ := exists_unique_copied_tuple hZF hAC I G hG hUI hsS
    exact (hpull s hsS t hst).mpr ((hpull' s hsS t hst).mp hs)

end Interpretation
end Boffa.InternalCopiedTuples
