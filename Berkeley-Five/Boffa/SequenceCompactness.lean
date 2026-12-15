import Boffa.ZFSentences

namespace Boffa.SequenceCompactness
open MembershipLanguage InternalChoice BackAndForth MembershipUltraproduct ZFSentences Filter
universe u

/-- Finite satisfiability uses a single pair for all tests on each finite list.
The binary formula specifies the intended sequence/tail relation. -/
def FiniteAgreement (rel : Formula 2) : Prop :=
  ∀ (φ : ℕ → Formula 1) (n : ℕ), ∃ (M : Type u) (E : M → M → Prop) (a : Fin 2 → M),
    ZFModel E ∧ Choice E ∧ Realize E rel a ∧
    ∀ k < n, Realize E (φ k) (fun _ => a 0) ↔ Realize E (φ k) (fun _ => a 1)

theorem compact {rel : Formula 2} (h : FiniteAgreement.{u} rel) :
    ∃ (M : Type u) (_ : Countable M) (E : M → M → Prop) (a : Fin 2 → M),
      ZFModel E ∧ Choice E ∧ Realize E rel a ∧
      Same E (fun _ : Fin 1 => a 0) (fun _ => a 1) := by
  classical
  letI : Nonempty (Formula 1) := ⟨.falsum⟩
  obtain ⟨φ,he⟩ := exists_surjective_nat (Formula 1)
  choose A E a hz hc hr ht using h φ
  letI : ∀ i, Nonempty (A i) := fun i => ⟨a i 0⟩
  let D := mem E
  let b : Fin 2 → Space A := fun j => point (fun i => a i j)
  letI : Inhabited (Space A) := ⟨b 0⟩
  let p : State D := ⟨1,fun _ _ => b 0,fun _ => Iff.rfl⟩
  let e : ULift.{u} (Fin 2) → Space A := fun i => b i.down
  obtain ⟨l,_,hl,hb,_⟩ := streams (D := D) (fun hh z => extend_same E hh z) e p
  let c : Fin 2 → Set.range l := fun j => ⟨b j,hb ⟨j⟩⟩
  let F := restricted D l
  have pass : ∀ ψ : Formula 0, (∀ i, Realize (E i) ψ Fin.elim0) → Realize F ψ Fin.elim0 := by
    intro ψ hh
    apply (elementary hl ψ Fin.elim0).mpr
    have eq : (fun j : Fin 0 => (Fin.elim0 j : Set.range l).val) =
        (fun j => point (A := A) (Fin.elim0 j)) := funext (fun j => Fin.elim0 j)
    rw [eq]
    apply (los E ψ Fin.elim0).mpr
    apply Eventually.of_forall
    intro i
    rw [show (fun j : Fin 0 => (Fin.elim0 j : ∀ i, A i) i) =
      (Fin.elim0 : Fin 0 → A i) from funext (fun j => Fin.elim0 j)]
    exact hh i
  refine ⟨Set.range l,(Set.countable_range l).to_subtype,F,c,
    models.mpr (fun ψ hψ => pass ψ (fun i => models.mp (hz i) ψ hψ)),
    (realize_choiceSentence F).mp (pass _ (fun i => (realize_choiceSentence _).mpr (hc i))),?_,?_⟩
  · exact (elementary hl rel c).mpr ((los E rel (fun j i => a i j)).mpr (Eventually.of_forall hr))
  · intro ψ
    obtain ⟨k,rfl⟩ := he ψ
    have step (j : Fin 2) : Realize F (φ k) (fun _ => c j) ↔
        ∀ᶠ i in U, Realize (E i) (φ k) (fun _ => a i j) :=
      (elementary hl _ _).trans (los E (φ k) (fun _ i => a i j))
    exact (step 0).trans ((eventually_congr
      ((show ∀ᶠ i in U, k < i from Nat.hyperfilter_le_atTop (eventually_ge_atTop (k+1))).mono
        (fun i hi => ht i k hi))).trans (step 1).symm)

end Boffa.SequenceCompactness
