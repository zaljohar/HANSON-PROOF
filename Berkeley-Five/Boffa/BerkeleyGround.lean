import Boffa.BerkeleyRanks
import Boffa.BerkeleyTheory
import Boffa.BerkeleyLarger
import Boffa.BerkeleyVSmaller
import Boffa.BerkeleyVLevelLarger
import Boffa.BerkeleyPreservation

/-! The two applications of elementarity in the very same countable ground.
Nothing in this module uses the repository's forward consistency theorem. -/
namespace Berkeley
open Boffa MembershipLanguage InternalFunctionFormulas InternalOmega InternalOrdinals
  InternalCumulativeHierarchy InternalFormulaCodes

variable {W : Type} {E : W → W → Prop}

theorem ground_colors (hz : ZFModel E) {δ S : W}
    (hb : IsBerkeley E hz δ) (hs : Sequences E hz δ S) : Monochrome E hz S := by
  intro h m hm hf
  exact smaller_level hz hb hs (widen hf (omega_transitive hz m hm))

def Measures (E : W → W → Prop) (hz : ZFModel E) (Δ : W) : Prop :=
  ∀ θ ξ, E θ Δ → E ξ Δ → E (omega hz) θ →
  ∃ D C κ U, IsLevel E θ D ∧
    (∀ f, E f C ↔ IsFunction E f D (numeral hz 3)) ∧
    E ξ κ ∧ E κ Δ ∧ Derived E hz κ C U

theorem ground_measures (hz : ZFModel E) {Δ : W} (hb : IsBerkeley E hz Δ) :
    Measures E hz Δ := by
  intro θ ξ hθ hξ hw
  have hd := isLevel_level hz θ (isOrdinal_of_mem hb.1.1 hθ)
  obtain ⟨C,hC⟩ := colors_exist hz (level hz θ (isOrdinal_of_mem hb.1.1 hθ))
  obtain ⟨κ,U,hκ,hκ',hu⟩ := larger_level hz hb hξ hθ hw hd hC
  exact ⟨_,C,κ,U,hd,hC,hκ,hκ',hu⟩

theorem ground (h : ConTwo) :
    ∃ (W : Type) (_ : Countable W) (E : W → W → Prop) (hz : ZFModel E) (δ Δ S : W),
      E δ Δ ∧ IsBerkeley E hz δ ∧ IsBerkeley E hz Δ ∧
      Sequences E hz δ S ∧ Monochrome E hz S ∧ Measures E hz Δ := by
  obtain ⟨W,hW,E,hz,δ,Δ,hlt,hδ,hΔ⟩ := conTwo_iff.mp h
  obtain ⟨S,hs⟩ := sequences_exist hz δ
  exact ⟨W,hW,E,hz,δ,Δ,S,hlt,hδ,hΔ,hs,ground_colors hz hδ hs,ground_measures hz hΔ⟩

open Ranks InternalSets

/-- The two rank cuts are represented by the ordered blocks for
δ + ω·(2+δ), with one additional ω block in the second cut. -/
structure Inputs (E : W → W → Prop) (hz : ZFModel E)
    (δ Δ S θ ξ D C κ U : W) : Prop where
  lt : E δ Δ
  small : IsBerkeley E hz δ
  large : IsBerkeley E hz Δ
  sequences : Sequences E hz δ S
  colors : Monochrome E hz S
  theta : RankCut hz δ δ (empty hz) θ
  bound : RankCut hz δ δ (omega hz) ξ
  theta_lt : E θ Δ
  above : E (omega hz) θ
  level : IsLevel E θ D
  palettes : ∀ f, E f C ↔ IsFunction E f D (numeral hz 3)
  lower : E ξ κ
  upper : E κ Δ
  measure : Derived E hz κ C U

/-- Both combinatorial resources and the precise rank parameters of §2. -/
theorem ground_inputs (h : ConTwo) :
    ∃ (W : Type) (_ : Countable W) (E : W → W → Prop) (hz : ZFModel E)
      (δ Δ S θ ξ D C κ U : W), Inputs E hz δ Δ S θ ξ D C κ U := by
  obtain ⟨W,hW,E,hz,δ,Δ,S,hlt,hδ,hΔ,hs,hm,measures⟩ := ground h
  have hw := hδ.1.1.1 _ hδ.2.1
  obtain ⟨θ,ht,_⟩ := rankCut_exists hz δ δ (empty hz) hδ.1.1
  obtain ⟨ξ,⟨hb,hξ⟩,_⟩ := theta_plus_omega_lt hz hδ.1.1 hw hΔ.1 hlt
  have hθ := rankCut_bound hz hδ.1.1 hw hΔ.1 hlt ht
  have hω := omega_mem_rankCut hz hδ.1 hδ.2.1 ht
  obtain ⟨D,C,κ,U,hd,hc,hκ,hκ',hu⟩ := measures θ ξ hθ hξ hω
  exact ⟨W,hW,E,hz,δ,Δ,S,θ,ξ,D,C,κ,U,hlt,hδ,hΔ,hs,hm,ht,hb,hθ,hω,hd,hc,hκ,hκ',hu⟩

end Berkeley
