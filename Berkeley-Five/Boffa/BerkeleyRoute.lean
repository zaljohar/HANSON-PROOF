import Boffa.BerkeleyBlocks
import Boffa.BerkeleyBridge

/-! The precise construction statement used by the manuscript. Its proof
is Berkeley.construction in BerkeleyConstruction. -/
namespace Berkeley
open Boffa MembershipLanguage InternalOmega InternalCardinals InternalCumulativeHierarchy
  InternalFunctionFormulas InternalFormulaCodes BoffaTheory

/-- The construction is over a countable ground with the precise
parameters of §2. Only the ordinary cardinal data and derived measure are
passed to it. The two applications of elementarity take place in the ground. -/
def Construction : Prop :=
  ∀ {W : Type} [Countable W] {E : W → W → Prop} (hz : ZFModel E)
    (δ Δ S θ ξ D C κ U : W),
    E δ Δ → IsCardinal E δ → E (omega hz) δ → IsCardinal E Δ → Sequences E hz δ S →
    Ranks.RankCut hz δ δ (InternalSets.empty hz) θ →
    Ranks.RankCut hz δ δ (omega hz) ξ → E θ Δ → E (omega hz) θ →
    IsLevel E θ D → (∀ f, E f C ↔ IsFunction E f D (numeral hz 3)) →
    E ξ κ → E κ Δ → Derived E hz κ C U → BlocksReady E hz κ D U →
    ∃ p : Symmetric.Presentation E, ∀ G, ∀ hG : GroundPoset.Generic p.S G,
      Nonempty (Realization (p.system G hG) S D)

theorem manuscript (build : Construction) (h : ConTwo) : CountableShift := by
  obtain ⟨W,hW,E,hz,δ,Δ,S,θ,ξ,D,C,κ,U,i,_,hprod,blocks⟩ := ready h
  letI : Countable W := hW
  obtain ⟨p,mk⟩ := build hz δ Δ S θ ξ D C κ U i.lt i.small.1 i.small.2.1 i.large.1
    i.sequences i.theta i.bound i.theta_lt i.above i.level i.palettes i.lower i.upper i.measure blocks
  obtain ⟨G,hG,_,_,_⟩ := p.exists_extension p.top
  obtain ⟨r⟩ := mk G hG
  exact conclude (p.system G hG) i.colors hprod r

end Berkeley
