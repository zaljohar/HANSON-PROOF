import Boffa.BerkeleyGround
import Boffa.BerkeleyIteration

/-! Direct decisions from consistency in the *same* possibly nonstandard
ground as the coloring principle. No assumptions on the existence of
a symmetric realization enter this statement. -/
namespace Berkeley
open Boffa MembershipLanguage InternalFunctionFormulas InternalOmega InternalOrdinals
  InternalCumulativeHierarchy InternalFiniteSequences InternalUltrafilterTrees
  InternalTreePureDecision InternalFunctions

variable {W : Type} {E : W → W → Prop}

/-- The regular-open decision property for every internal block length n+1. -/
def BlocksReady (E : W → W → Prop) (hz : ZFModel E) (κ D U : W) : Prop :=
  ∀ n, E n (omega hz) →
    ∃ X V, Tensor.Iteration hz κ U n X V ∧ Tensor.Good hz D X V ∧
      ∀ t T f B, IsTree E X V (finiteSequences hz X) t T → IsFunction E f D B →
        (∀ d r, E d D → Rel E f d r → RegularCode hz X V (finiteSequences hz X) r) →
        ∃ Q Y, IsTree E X V (finiteSequences hz X) t Q ∧ Subset E Q T ∧
          Decides hz X V (finiteSequences hz X) D f t Q Y

theorem ready (h : ConTwo) :
    ∃ (W : Type) (_ : Countable W) (E : W → W → Prop) (hz : ZFModel E)
      (δ Δ S θ ξ D C κ U : W), Inputs E hz δ Δ S θ ξ D C κ U ∧
        Subset E (product hz (omega hz) δ) D ∧ Subset E (product hz S (omega hz)) D ∧
        BlocksReady E hz κ D U := by
  obtain ⟨W,hW,E,hz,δ,Δ,S,θ,ξ,D,C,κ,U,i⟩ := ground_inputs h
  have hprod := Ranks.rankCut_domains hz i.small.1 i.small.2.1 i.theta i.level
    (S := S) (fun s hs => ((i.sequences s).mp hs).1)
  have hD : Subset E (omega hz) D := fun n hn =>
    isLevel_contains_index hz i.level n (i.level.1.1 _ i.above n hn)
  exact ⟨W,hW,E,hz,δ,Δ,S,θ,ξ,D,C,κ,U,i,hprod.1,hprod.2,
    fun _ hn => Tensor.block_decision hz i.palettes i.measure hD hn⟩

end Berkeley
