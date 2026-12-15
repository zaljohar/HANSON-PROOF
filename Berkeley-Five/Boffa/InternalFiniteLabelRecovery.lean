import Boffa.InternalGroundFunctionPreservation
import Boffa.InternalOrdinalPreservation

/-!
# Recovery of internally finite mixed old-data and ordinal-label sequences

The ordinal members of any actual quotient bound form an actual quotient
set by standard Separation. Their union's successor is an ordinal bound,
and ordinal preservation identifies that bound with an old ordinal. Values
which lie either in a fixed checked ground set C or among those ordinals
therefore all lie in the checked ground set C union beta.

Short-function preservation now recovers any internally finite sequence of
these labels as an actual ground sequence. Internally finite lengths may be
externally nonstandard. This is recovery of already represented flattened
label data; no internal satisfaction or term-evaluation theorem is assumed
or asserted here.
-/

namespace Boffa.InternalFiniteLabelRecovery

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalFiniteSequences InternalChoice
  InternalFullNameDecisions InternalNoNewSubsets InternalGroundFunctionPreservation
  GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

section Manuscript

variable (hZF : ZFModel E) (hAC : Choice E) (I C : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

local notation "F" => atomic hZF hAC I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "j" => embedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG

/-- An arbitrary actual quotient set supplies a single old bound for all
of its labels which are either old C-members or quotient ordinals. -/
theorem mixed_labels_bound (R : Q) :
    ∃ β : M, IsOrdinal E β ∧ ∀ y : Q, EQ y R →
      (EQ y (j C) ∨ IsOrdinal EQ y) → EQ y (j (binaryUnion hZF C β)) := by
  obtain ⟨O, hO⟩ := (hQ).separation 0 ordinalFormula Fin.elim0 R
  have hO' : ∀ y : Q, EQ y O ↔ EQ y R ∧ IsOrdinal EQ y := by
    intro y
    exact (hO y).trans (and_congr_right (fun _ => realize_ordinalFormula EQ _))
  have hOord : ∀ y : Q, EQ y O → IsOrdinal EQ y := fun y hy => ((hO' y).mp hy).2
  obtain ⟨B, hB, hbound⟩ := exists_ordinal_strict_bound hQ hOord
  obtain ⟨β, hβ, rfl⟩ :=
    InternalOrdinalPreservation.manuscript_ordinal_is_ground hZF hAC I G hG B hB
  refine ⟨β, hβ, ?_⟩
  intro y hy hlabel
  rcases hlabel with hyC | hyOrd
  · obtain ⟨c, hc, rfl⟩ := (member_embedding hZF hAC I G hG y C).mp hyC
    exact (embedding_member hZF hAC I G hG c _).mpr
      ((mem_binaryUnion hZF c C β).mpr (Or.inl hc))
  · have hyβ := hbound y ((hO' y).mpr ⟨hy, hyOrd⟩)
    obtain ⟨α, hα, rfl⟩ := (member_embedding hZF hAC I G hG y β).mp hyβ
    exact (embedding_member hZF hAC I G hG α _).mpr
      ((mem_binaryUnion hZF α C β).mpr (Or.inr hα))

/-- Every internally finite sequence of mixed old data and ordinal labels
is the check image of an actual ground sequence, with one actual ground
ordinal bounding its ordinal labels. No external finiteness is required. -/
theorem finite_labels_are_ground (f R : Q) (hfinite : IsFiniteSequence EQ f R)
    (hlabels : ∀ k y : Q, Rel EQ f k y → EQ y (j C) ∨ IsOrdinal EQ y) :
    ∃ β g : M, IsOrdinal E β ∧ IsFiniteSequence E g (binaryUnion hZF C β) ∧
      f = j g := by
  obtain ⟨β, hβ, hbound⟩ := mixed_labels_bound hZF hAC I C G hG R
  obtain ⟨n, hn, hfn⟩ := hfinite
  have hfn' : IsFunction EQ f n (j (binaryUnion hZF C β)) := by
    refine ⟨⟨?_, hfn.1.2⟩, hfn.2⟩
    intro z hz
    obtain ⟨k, hk, y, hy, hpair⟩ := hfn.1.1 z hz
    exact ⟨k, hk, y, hbound y hy (hlabels k y ⟨z, hpair, hz⟩), hpair⟩
  obtain ⟨g, hg, hfg⟩ := no_new_finite_sequences hZF hAC I
    (binaryUnion hZF C β) G hG f ⟨n, hn, hfn'⟩
  exact ⟨β, g, hβ, hg, hfg⟩

end Manuscript

end Boffa.InternalFiniteLabelRecovery
