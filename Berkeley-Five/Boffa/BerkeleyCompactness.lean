import Boffa.BoffaConsistency
import Boffa.BerkeleyHenkinCompact
import Boffa.BerkeleyDiagram

/-! Section 1. The Henkin model realizes all the instances of agreement. -/
namespace Berkeley
open Boffa ScottCardinals BoffaTheory
open MembershipLanguage BackAndForth MembershipUltraproduct ZFSentences Filter
universe u

def stepFormula : Formula 2 :=
  .exists_ <| .exists_ <|
    .and (scottFormula.rename (InternalFunctionFormulas.binaryVars 1 2)) <|
    .and (powerFormula.rename (InternalFunctionFormulas.binaryVars 1 0))
      (scottFormula.rename (InternalFunctionFormulas.binaryVars 0 3))

def Step {M : Type u} (E : M → M → Prop) (c d : M) : Prop :=
  ∃ x p, Scott E x c ∧ IsPowerset E x p ∧ Scott E p d

theorem step_spec {M : Type u} {E : M → M → Prop} (a : Fin 2 → M) :
    Realize E stepFormula a ↔ Step E (a 0) (a 1) := by
  simp only [stepFormula, realize_exists, realize_and, realize_rename, scott_spec, power_spec]
  rfl

/-- Compactness followed by back-and-forth, retaining the two designated
elements through the elementary extension. -/
theorem shift_of_agreement (h : FiniteAgreement.{0} stepFormula) : CountableShift := by
  obtain ⟨M,hM,E,a,hz,hr,ht⟩ := compact h
  letI : Countable M := hM
  letI : Nonempty M := ⟨a 0⟩
  obtain ⟨K,hK,F,i,j,hi,hj⟩ :=
    Diagram.extension E (fun _ : Fin 1 => a 0) (fun _ => a 1) ht
  obtain ⟨x,p,hx,hp,hd⟩ := (step_spec _).mp ((hi.2 stepFormula a).mpr hr)
  have he : j.toEquiv (i (a 0)) = i (a 1) := hj 0
  refine ⟨K,hK,F,j,ZFSentences.transfer hi hz,x,i (a 0),p,hx,hp,?_⟩
  rw [he]
  exact hd

end Berkeley
