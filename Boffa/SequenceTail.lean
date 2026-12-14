import Boffa.SequenceCompactness
import Boffa.InternalOmegaSquared

namespace Boffa.SequenceCompactness
open MembershipLanguage InternalFunctionFormulas InternalFunctions InternalChoice InternalSets
  InternalOmega InternalOmegaSquared MembershipUltraproduct
universe u
variable {M : Type u} {E : M → M → Prop}

def Increasing (E : M → M → Prop) (s : M) : Prop :=
  ∀ i j x y, Rel E s i x → Rel E s j y → E i j → E x y

def inc : Formula 1 := .all (.all (.all (.all (.implies (relAt 4 3 1)
  (.implies (relAt 4 2 0) (.implies (.member 3 2) (.member 1 0)))))))

def tailPair : Formula 2 := .exists_ (.and (omegaSetFormula.rename (unaryVars 0))
  (.and (functionFormula.rename (ternaryVars 1 0 0))
    (.and (functionFormula.rename (ternaryVars 2 0 0))
      (.and (inc.rename (unaryVars 1)) (.all (.implies (.member 0 1)
        (.all (.implies (successorAt 0 1) (.all (.iff (relAt 5 2 0) (relAt 4 1 0)))))))))))

theorem inc_spec (E : M → M → Prop) (a : Fin 1 → M) :
    Realize E inc a ↔ Increasing E (a 0) := by
  simp only [inc,Realize,realize_relAt]
  rfl

theorem tail_spec (E : M → M → Prop) (a : Fin 2 → M) :
    Realize E tailPair a ↔ ∃ w, IsOmegaSet E w ∧ IsFunction E (a 0) w w ∧
      IsFunction E (a 1) w w ∧ Increasing E (a 0) ∧
      ∀ i, E i w → ∀ j, IsSuccessor E j i → ∀ y, Rel E (a 1) i y ↔ Rel E (a 0) j y := by
  simp only [tailPair,realize_exists,realize_and,realize_rename,realize_omegaSetFormula,
    realize_functionFormula,inc_spec,Realize,realize_successorAt,realize_iff,realize_relAt]
  rfl

theorem sequence_of_finite (h : FiniteAgreement.{u} tailPair) :
    ∃ (W : Type u) (_ : Countable W) (E : W → W → Prop) (s t : W) (hz : ZFModel E),
      Choice E ∧ IsFunction E s (omega hz) (omega hz) ∧
      IsFunction E t (omega hz) (omega hz) ∧ Increasing E s ∧
      (∀ i, E i (omega hz) → ∀ y, Rel E t i y ↔ Rel E s (succ hz i) y) ∧
      Same E (fun _ : Fin 1 => s) (fun _ => t) := by
  obtain ⟨W,hW,E,a,hz,hc,hr,ht⟩ := compact h
  obtain ⟨w,hw,hs,hu,hi,hp⟩ := (tail_spec E a).mp hr
  rw [(omegaSet_iff_eq hz w).mp hw] at hs hu hp
  exact ⟨W,hW,E,a 0,a 1,hz,hc,hs,hu,hi,fun i h' =>
    hp i h' _ ((isSuccessor_iff hz _ _).mpr rfl),ht⟩

end Boffa.SequenceCompactness
