import Boffa
namespace FrozenPaper
open Boffa MembershipLanguage ScottCardinals
theorem frozenShift : RelationalLogic.Consistent Berkeley.theoryTwo →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (j : MembershipIso E E),
      ZFModel E ∧ ∃ x c p, Scott E x c ∧ IsPowerset E x p ∧ Scott E p (j.toEquiv c) :=
  Berkeley.main

open Berkeley InternalOmega InternalCardinals InternalCumulativeHierarchy InternalFunctionFormulas InternalFormulaCodes

theorem frozenRoute :
  ∀ {W : Type} [Countable W] {E : W → W → Prop} (hz : ZFModel E)
    (δ Δ S θ ξ D C κ U : W),
    E δ Δ → IsCardinal E δ → E (omega hz) δ → IsCardinal E Δ → Sequences E hz δ S →
    Ranks.RankCut hz δ δ (InternalSets.empty hz) θ →
    Ranks.RankCut hz δ δ (omega hz) ξ → E θ Δ → E (omega hz) θ →
    IsLevel E θ D → (∀ f, E f C ↔ IsFunction E f D (numeral hz 3)) →
    E ξ κ → E κ Δ → Derived E hz κ C U → BlocksReady E hz κ D U →
    ∃ p : Symmetric.Presentation E, ∀ G, ∀ hG : GroundPoset.Generic p.S G,
      Nonempty (Realization (p.system G hG) S D) :=
  Berkeley.construction

theorem frozenGround : RelationalLogic.Consistent Berkeley.theoryTwo →
    ∃ (W : Type) (_ : Countable W) (E : W → W → Prop) (hz : ZFModel E)
      (δ Δ S θ ξ D C κ U : W), Berkeley.Inputs E hz δ Δ S θ ξ D C κ U :=
  Berkeley.ground_inputs

end FrozenPaper

namespace FrozenPaper
open Boffa MembershipLanguage InternalFunctionFormulas InternalFunctions InternalSets InternalOmega
  InternalCardinals InternalCumulativeHierarchy InternalFormulaCodes Berkeley

-- A uniform comparison of the rank bounds and both resources in one W.
example (h : ConTwo) :
    ∃ (W : Type) (_ : Countable W) (E : W → W → Prop) (hz : ZFModel E)
      (δ Δ S θ ξ D C κ U : W), Inputs E hz δ Δ S θ ξ D C κ U ∧
        Subset E (product hz (omega hz) δ) D ∧ Subset E (product hz S (omega hz)) D ∧
        BlocksReady E hz κ D U := Berkeley.ready h

example {M : Type} {E : M → M → Prop} (hz : ZFModel E) {S F : M}
    (hm : Monochrome E hz S) (hf : Assignment E hz S F) : BoffaTheory.CountableShift :=
  Berkeley.lemma_one hz hm hf

example {M : Type} {E : M → M → Prop} (s : Berkeley.Symmetric.System E) : ZFModel s.R :=
  s.zfModel
end FrozenPaper
