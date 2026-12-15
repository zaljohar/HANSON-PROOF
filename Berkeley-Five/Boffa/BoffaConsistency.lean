import Boffa.BoffaTheory
import Boffa.HenkinModel

namespace Boffa.BoffaTheory

open RelationalLogic
open MembershipLanguage (ZFModel MembershipIso)
open InternalChoice (Choice choiceSentence)
open ScottCardinals (ShiftModel)

def ConZF : Prop := Consistent (zf ())
def ConZFC : Prop := Consistent zfc
def ConBoffa : Prop := Consistent theory

def CountableZF : Prop :=
  ∃ (M : Type) (_ : Countable M) (E : M → M → Prop), ZFModel E

def CountableZFC : Prop :=
  ∃ (M : Type) (_ : Countable M) (E : M → M → Prop), ZFModel E ∧ Choice E

def CountableShift : Prop :=
  ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (j : MembershipIso E E),
    ZFModel E ∧ ShiftModel E j

theorem zf_constant_free {R : Type*} (r : R) : ∀ p ∈ zf r, constants p = ∅ := by
  rintro p ⟨q,_,rfl⟩
  exact constants_pure r q

theorem zfc_constant_free : ∀ p ∈ zfc, constants p = ∅ := by
  rintro p (hp|hp)
  · exact zf_constant_free () p hp
  · cases hp
    exact constants_pure () choiceSentence

theorem theory_constant_free : ∀ p ∈ theory, constants p = ∅ := by
  rintro p (hp|hp)
  · exact zf_constant_free false p hp
  · cases hp
    exact constants_aut

theorem conZF_iff : ConZF ↔ CountableZF := by
  constructor
  · intro h
    obtain ⟨M,hM,D,c,hc⟩ := countable_model (zf_constant_free ()) h
    exact ⟨M,hM,D (), (zf_spec D c).mp hc⟩
  · rintro ⟨M,_,E,hE⟩
    obtain ⟨x,_⟩ := hE.empty_set
    exact consistent_of_model (fun _ => E) (fun _ => x) ((zf_spec _ _).mpr hE)

theorem conZFC_iff : ConZFC ↔ CountableZFC := by
  constructor
  · intro h
    obtain ⟨M,hM,D,c,hc⟩ := countable_model zfc_constant_free h
    exact ⟨M,hM,D (), (zfc_spec (D ()) c).mp hc⟩
  · rintro ⟨M,_,E,hE,hC⟩
    obtain ⟨x,_⟩ := hE.empty_set
    exact consistent_of_model (fun _ => E) (fun _ => x) ((zfc_spec _ _).mpr ⟨hE,hC⟩)

theorem conBoffa_iff : ConBoffa ↔ CountableShift := by
  constructor
  · intro h
    obtain ⟨M,hM,D,c,hc⟩ := countable_model theory_constant_free h
    obtain ⟨hZF,j,_,hj⟩ := (models D c).mp hc
    exact ⟨M,hM,D false,j,hZF,hj⟩
  · rintro ⟨M,_,E,j,hE,hj⟩
    obtain ⟨x,_⟩ := hE.empty_set
    let c : ℕ → M := fun _ => x
    exact consistent_of_model (expand E j) c ((models _ c).mpr ⟨hE,j,rfl,hj⟩)

/-- The syntactic converse follows by mapping each pure ZF proof into the
expanded theory. It uses no completeness or set-theoretic assumption. -/
theorem conZF_of_conBoffa (hc : ConBoffa) : ConZF := by
  intro hcZF
  apply hc
  apply (hcZF.map (fun _ => false)).mono
  rintro p ⟨q,⟨s,hs,rfl⟩,rfl⟩
  exact Or.inl ⟨s,hs,(map_pure (fun _ => false) () s).symm⟩

/-- The remaining forward consistency implication is equivalent to building
one countable membership structure and the shifting automorphism. -/
theorem forward_iff : (ConZF → ConBoffa) ↔ (CountableZF → CountableShift) := by
  rw [conZF_iff,conBoffa_iff]

end Boffa.BoffaTheory
