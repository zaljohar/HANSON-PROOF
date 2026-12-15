import Boffa.InitialEmbeddingTermCodes
import Boffa.InternalFormulaCodePreservation
import Boffa.InternalFiniteLabelRecovery

/-!
# Recovery of complete internal term programs with old seed labels

The actual range of a quotient program has an actual transitive closure.
All application ordinal labels belong to that closure. Standard ordinal
Separation supplies one old bound for those labels. Formula codes and finite
reference graphs are already old, and a ground pair-closed hull supplies a
single old instruction target. No-new-finite-sequences then recovers the
whole program, and initial-embedding reflection proves its ground validity.

The result applies to every checked ground seed set, in particular to omega
for parameter-position leaves. It does not recover an arbitrary tuple of
new leaf values or prove finite support.
-/

namespace Boffa.InternalTermCodePreservation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalFullNameDecisions InternalNoNewSubsets
  InternalGroundFunctionPreservation InternalFiniteSequences InternalFormulaCodes
  InternalOmega InternalOrdinals InternalUnboundedFunctions InternalTransitiveClosure
  InternalPairClosedHull InternalTermInstructions InternalFunctionUpdates GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

theorem orderedPair_components_mem (hZF : ZFModel E) {T p a b : M}
    (hT : Transitive E T) (hp : IsOrderedPair E p a b) (hpT : E p T) :
    E a T ∧ E b T := by
  have hpair : E (pair hZF a b) p := by
    rw [(isOrderedPair_iff hZF p a b).mp hp]
    exact (mem_orderedPair hZF _ a b).mpr (Or.inr rfl)
  have hpairT := hT p hpT _ hpair
  exact ⟨hT _ hpairT a ((mem_pair hZF a a b).mpr (Or.inl rfl)),
    hT _ hpairT b ((mem_pair hZF b a b).mpr (Or.inr rfl))⟩

theorem apply_ordinal_mem (hZF : ZFModel E) {T inst α e r : M}
    (hT : Transitive E T) (hi : Apply E inst α e r) (hiT : E inst T) : E α T := by
  have houter : IsOrderedPair E inst (numeral hZF 1)
      (orderedPair hZF α (orderedPair hZF e r)) :=
    (isOrderedPair_iff hZF _ _ _).mpr ((apply_iff_eq hZF inst α e r).mp hi)
  have hinnerT := (orderedPair_components_mem hZF hT houter hiT).2
  exact (orderedPair_components_mem hZF hT
    ((isOrderedPair_iff hZF _ α (orderedPair hZF e r)).mpr rfl) hinnerT).1

section Manuscript

variable (hZF : ZFModel E) (hAC : Choice E) (I B : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

local notation "F" => atomic hZF hAC I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "j" => embedding hZF hAC I G hG
local notation "J" => groundEmbedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG

/-- All instructions of an actual term program lie in one actual checked
ground target, even when its ordinal labels are unbounded in the reservoir. -/
theorem exists_old_instruction_bound (t n : Q)
    (ht : InternalTermInstructions.IsProgram EQ (j B) t n) :
    ∃ H : M, IsFunction EQ t n (j H) := by
  obtain ⟨R, htR⟩ := functionOn_bound hQ ht.2.1
  let T := transitiveClosure hQ R
  have hT : Transitive EQ T := transitiveClosure_transitive hQ R
  have hinstT : ∀ i inst : Q, Rel EQ t i inst → EQ inst T := by
    intro i inst hi
    exact subset_transitiveClosure hQ R inst (rel_typed hQ htR.1.1 hi).2
  obtain ⟨β, _, hbound⟩ :=
    InternalFiniteLabelRecovery.mixed_labels_bound hZF hAC I (empty hZF) G hG T
  let C := binaryUnion hZF (empty hZF) β
  let S := binaryUnion hZF B (binaryUnion hZF C
    (binaryUnion hZF (codes hZF) (finiteSequences hZF (omega hZF))))
  obtain ⟨H, hSH, hωH, hH⟩ := exists_pairClosed_hull hZF S
  have hBH : Subset E B H := by
    intro x hx
    exact hSH x ((mem_binaryUnion hZF x B _).mpr (Or.inl hx))
  have hCH : Subset E C H := by
    intro x hx
    exact hSH x ((mem_binaryUnion hZF x B _).mpr (Or.inr
      ((mem_binaryUnion hZF x C _).mpr (Or.inl hx))))
  have hcodesH : Subset E (codes hZF) H := by
    intro x hx
    exact hSH x ((mem_binaryUnion hZF x B _).mpr (Or.inr
      ((mem_binaryUnion hZF x C _).mpr (Or.inr
        ((mem_binaryUnion hZF x (codes hZF) _).mpr (Or.inl hx))))))
  have hseqH : Subset E (finiteSequences hZF (omega hZF)) H := by
    intro x hx
    exact hSH x ((mem_binaryUnion hZF x B _).mpr (Or.inr
      ((mem_binaryUnion hZF x C _).mpr (Or.inr
        ((mem_binaryUnion hZF x (codes hZF) _).mpr (Or.inr hx))))))
  have hpair : ∀ x y : Q, EQ x (j H) → EQ y (j H) →
      EQ (orderedPair hQ x y) (j H) := by
    intro x y hx hy
    obtain ⟨a, ha, rfl⟩ := InitialEmbedding.members J H x hx
    obtain ⟨b, hb, rfl⟩ := InitialEmbedding.members J H y hy
    rw [← InitialEmbedding.map_orderedPair J hZF hQ]
    exact (embedding_member hZF hAC I G hG _ H).mpr
      ((pairClosed_iff hZF H).mp hH a b ha hb)
  have htag : ∀ k : ℕ, EQ (numeral hQ k) (j H) := by
    intro k
    rw [← InitialEmbedding.map_numeral J hZF hQ]
    exact (embedding_member hZF hAC I G hG _ H).mpr
      (hωH _ (numeral_mem_omega hZF k))
  have hseqpres : j (finiteSequences hZF (omega hZF)) = finiteSequences hQ (omega hQ) := by
    rw [preserved_finiteSequences hZF hAC I (omega hZF) G hG]
    exact congrArg (finiteSequences hQ) (InitialEmbedding.map_omega J hZF hQ)
  have hinstH : ∀ i inst : Q, Rel EQ t i inst → EQ inst (j H) := by
    intro i inst hi
    rcases ht.2.2 i inst hi with ⟨x, hx, hxB⟩ | ⟨α, e, r, ha, hα, he, hr⟩
    · have hxH := (InitialEmbedding.subset_iff J B H).mpr hBH x hxB
      rw [(leaf_iff_eq hQ inst x).mp hx]
      exact hpair _ _ (htag 0) (hpair _ _ hxH hxH)
    · have hαT := apply_ordinal_mem hQ hT ha (hinstT i inst hi)
      have hαC := hbound α hαT (Or.inr hα)
      have hαH := (InitialEmbedding.subset_iff J C H).mpr hCH α hαC
      have heCodes : EQ e (j (codes hZF)) := by
        rw [InternalFormulaCodePreservation.preserved_codes hZF hAC I G hG]
        exact (mem_codes hQ e).mpr he
      have heH := (InitialEmbedding.subset_iff J (codes hZF) H).mpr hcodesH e heCodes
      have hnω := (mem_omega hQ n).mpr ht.1
      have hiω := omega_transitive hQ n hnω i (functionOn_typed hQ ht.2.1 hi)
      have hiSubω : Subset EQ i (omega hQ) := omega_transitive hQ i hiω
      have hrω : IsFiniteSequence EQ r (omega hQ) := by
        obtain ⟨m, hm, hrm⟩ := hr
        exact ⟨m, hm, ⟨partialFunction_mono hrm.1 (fun _ hx => hx) hiSubω, hrm.2⟩⟩
      have hrSeq : EQ r (j (finiteSequences hZF (omega hZF))) := by
        rw [hseqpres]
        exact (mem_finiteSequences hQ (omega hQ) r).mpr hrω
      have hrH := (InitialEmbedding.subset_iff J (finiteSequences hZF (omega hZF)) H).mpr
        hseqH r hrSeq
      rw [(apply_iff_eq hQ inst α e r).mp ha]
      exact hpair _ _ (htag 1) (hpair _ _ hαH (hpair _ _ heH hrH))
  refine ⟨H, ⟨?_, ht.2.1.2.1⟩, ht.2.1.2.2⟩
  intro z hz
  obtain ⟨i, hin, inst, hp⟩ := ht.2.1.1 z hz
  exact ⟨i, hin, inst, hinstH i inst ⟨z, hp, hz⟩, hp⟩

/-- Every actual term program over a checked seed set, including all internal
nonstandard finite lengths, is a valid checked ground program. -/
theorem no_new_programs (t n : Q)
    (ht : InternalTermInstructions.IsProgram EQ (j B) t n) :
    ∃ p m : M, t = j p ∧ n = j m ∧ InternalTermInstructions.IsProgram E B p m := by
  obtain ⟨H, htH⟩ := exists_old_instruction_bound hZF hAC I B G hG t n ht
  obtain ⟨p, _, htp⟩ := no_new_finite_sequences hZF hAC I H G hG t ⟨n, ht.1, htH⟩
  obtain ⟨m, _, hnm⟩ := InitialEmbedding.natural_preimage J hZF hQ ht.1
  change n = j m at hnm
  have hchecked := ht
  rw [htp, hnm] at hchecked
  exact ⟨p, m, htp, hnm, (InitialEmbedding.term_program_iff J hZF hQ B p m).mp hchecked⟩

theorem program_iff_old (t n : Q) :
    InternalTermInstructions.IsProgram EQ (j B) t n ↔
      ∃ p m : M, t = j p ∧ n = j m ∧ InternalTermInstructions.IsProgram E B p m := by
  constructor
  · exact no_new_programs hZF hAC I B G hG t n
  · rintro ⟨p, m, rfl, rfl, hp⟩
    exact (InitialEmbedding.term_program_iff J hZF hQ B p m).mpr hp

theorem exists_unique_ground_program (t n : Q)
    (ht : InternalTermInstructions.IsProgram EQ (j B) t n) :
    ∃! p : M, t = j p ∧ ∃ m : M, n = j m ∧ InternalTermInstructions.IsProgram E B p m := by
  obtain ⟨p, m, htp, hnm, hp⟩ := no_new_programs hZF hAC I B G hG t n ht
  exact ⟨p, ⟨htp, m, hnm, hp⟩,
    fun q hq => embedding_injective hZF hAC I G hG (hq.1.symm.trans htp)⟩

end Manuscript

/-- The parameter-position syntax uses omega as its leaf set. -/
theorem no_new_natural_programs (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (t n : Carrier (atomic hZF hAC I) G hG.filter)
    (ht : InternalTermInstructions.IsProgram (relation (atomic hZF hAC I) G hG.filter)
      (omega (InternalSetNameZF.manuscript_zfModel hZF hAC I G hG)) t n) :
    ∃ p m : M, t = embedding hZF hAC I G hG p ∧ n = embedding hZF hAC I G hG m ∧
      InternalTermInstructions.IsProgram E (omega hZF) p m := by
  have hω := InitialEmbedding.map_omega (groundEmbedding hZF hAC I G hG)
    hZF (InternalSetNameZF.manuscript_zfModel hZF hAC I G hG)
  change embedding hZF hAC I G hG (omega hZF) =
    omega (InternalSetNameZF.manuscript_zfModel hZF hAC I G hG) at hω
  apply no_new_programs hZF hAC I (omega hZF) G hG t n
  rw [hω]
  exact ht

end Boffa.InternalTermCodePreservation
