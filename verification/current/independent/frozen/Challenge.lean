import Boffa

open Boffa

-- Identity needed by the newer comparator’s list of core constants.
def eagerReduce {α : Sort u} (a : α) : α := a
def String.ofList (xs : List Char) : String := String.mk xs

theorem frozenForward : BoffaTheory.ConZF → BoffaTheory.ConBoffa :=
  BoffaTheory.conBoffa_of_conZF

theorem frozenConverse : BoffaTheory.ConBoffa → BoffaTheory.ConZF :=
  BoffaTheory.conZF_of_conBoffa

theorem frozenShift : BoffaTheory.CountableZF →
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop)
      (j : MembershipLanguage.MembershipIso E E),
      MembershipLanguage.ZFModel E ∧
        ∃ x c p, ScottCardinals.Scott E x c ∧ MembershipLanguage.IsPowerset E x p ∧
          ScottCardinals.Scott E p (j.toEquiv c) :=
  BoffaTheory.countableShift_of_countableZF
