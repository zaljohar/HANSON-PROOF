import Boffa

open Boffa

open MembershipLanguage ScottCardinals

theorem frozenShift : RelationalLogic.Consistent Berkeley.theoryTwo →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (j : MembershipIso E E),
      ZFModel E ∧ ∃ x c p, Scott E x c ∧ IsPowerset E x p ∧ Scott E p (j.toEquiv c) :=
  fun h => Berkeley.manuscript Berkeley.construction h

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
  by exact Berkeley.construction

theorem frozenGround : RelationalLogic.Consistent Berkeley.theoryTwo →
    ∃ (W : Type) (_ : Countable W) (E : W → W → Prop) (hz : ZFModel E)
      (δ Δ S θ ξ D C κ U : W), Berkeley.Inputs E hz δ Δ S θ ξ D C κ U :=
  fun h => Berkeley.ground_inputs h
