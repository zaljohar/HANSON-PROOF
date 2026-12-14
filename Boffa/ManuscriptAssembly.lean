import Boffa.InternalForcingRecipe
import Boffa.InternalHierarchyZF
import Boffa.BoffaConsistency
import Boffa.LemmaTwo

namespace Boffa.ManuscriptAssembly

open MembershipLanguage InternalChoice InternalFullNameDecisions InternalCopiedGraph
  InternalNoNewSubsets InternalHierarchyZF InternalConstructibleClass
  InternalGenericInvariance InternalFunctionFormulas MembershipUltraproduct
  InternalWellOrdering GenericQuotient

variable {W : Type} {E : W → W → Prop} [Countable W]
variable (hz : ZFModel E) (hc : Choice E) (I R B L : W)
  (G : Set (Condition hz hc I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hz hc I) G)

local notation "F" => atomic hz hc I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "old" => embedding hz hc I G hG
local notation "A" => copiedGraph hz hc I G hG R B L
local notation "N" => Inner EQ A
local notation "EN" => innerMem EQ A

theorem inner_countable : Countable N := by
  letI : Countable (Name hz hc I) := inferInstance
  have hQ : Countable Q := (inferInstance : Countable (Quotient (nameSetoid F G hG.filter)))
  letI : Countable Q := hQ
  infer_instance

omit [Countable W] in
theorem inner_zf : ZFModel EN :=
  zfModel (InternalSetNameZF.manuscript_zfModel hz hc I G hG) A

noncomputable def pairInHierarchy {s : W} (hs : InHierarchy EQ A (old s)) : Fin 2 → N :=
  ScottCardinals.pairEnv ⟨old s,hs⟩
    ⟨A,seed_mem (InternalSetNameZF.manuscript_zfModel hz hc I G hG) A⟩

/-- Given the internal coding maps of the paper and the parameter-free graph
recipe, the generic copy has the required same-type pair. The resulting
countable model and its automorphism witness syntactic consistency of the
specified Boffa theory. -/
theorem relative_target_from_codes (hB : IsRelation E B I L)
    (d : Formula 4) (hd : ∀ b, Realize E d b ↔ b = canonicalGraphEnv I R B L)
    {s t : W} (hs : InHierarchy EQ A (old s)) (ht : InHierarchy EQ A (old t))
    (same : Same E (fun _ : Fin 1 => s) (fun _ => t))
    (φ : Formula 3) {X Y f g : N}
    (hx : Realize EN φ (extend X (pairInHierarchy hz hc I R B L G hG hs)))
    (hy : ∀ z, Realize EN φ (extend z (pairInHierarchy hz hc I R B L G hG ht)) ↔ z = Y)
    (hf : IsInjection EN f Y (InternalSets.power (inner_zf hz hc I R B L G hG) X))
    (hg : IsFunction EN g Y (InternalSets.power (inner_zf hz hc I R B L G hG) X))
    (onto : ∀ y, EN y (InternalSets.power (inner_zf hz hc I R B L G hG) X) → ∃ x, Rel EN g x y) :
    BoffaTheory.ConBoffa := by
  let a := pairInHierarchy hz hc I R B L G hG hs
  let b := pairInHierarchy hz hc I R B L G hG ht
  have he : Same EN a b := transfers_type hz hc I R B L G hG hB (recipe d) (recipe_spec hz hc I R B L d hd) hs ht same
  letI : Countable N := inner_countable hz hc I R B L G hG
  obtain ⟨K,hK,F',_,j,hZF,_,_,hShift⟩ :=
    ScottCardinals.shift (inner_zf hz hc I R B L G hG) a b he φ hx hy hf hg onto
  exact BoffaTheory.conBoffa_iff.mpr ⟨K,hK,F',j,hZF,hShift⟩

end Boffa.ManuscriptAssembly
