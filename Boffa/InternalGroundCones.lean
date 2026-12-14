import Boffa.GroundPoset
import Boffa.InternalWellOrdering

/-! Actual ground cone carriers and their ground-coded order isomorphisms. -/
namespace Boffa.InternalGroundCones

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalWellOrdering GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop}

def IsCone (E : M → M → Prop) (P r p C : M) : Prop :=
  ∀ q, E q C ↔ E q P ∧ Rel E r q p

theorem exists_cone (hz : ZFModel E) (P r p : M) : ∃ C, IsCone E P r p C := by
  obtain ⟨C,hC⟩ := hz.separation 2 (relAt 1 0 2) (extend r (extend p Fin.elim0)) P
  refine ⟨C,?_⟩
  intro q
  rw [hC q,realize_relAt]
  rfl

structure IsConeIso (E : M → M → Prop) (r C D f : M) : Prop where
  bijective : IsBijection E f C D
  order : ∀ p p' q q', Rel E f p q → Rel E f p' q' →
    (Rel E r p p' ↔ Rel E r q q')

theorem exists_inverse (hz : ZFModel E) {r C D f : M}
    (h : IsConeIso E r C D f) :
    ∃ g, IsConeIso E r D C g ∧ ∀ p q, Rel E g q p ↔ Rel E f p q := by
  refine ⟨inverse hz f C D,⟨inverse_bijection hz h.bijective,?_⟩,?_⟩
  · intro q q' p p' hp hp'
    exact (h.order p p' q q' ((rel_inverse hz h.bijective.1.1.1.1 q p).mp hp)
      ((rel_inverse hz h.bijective.1.1.1.1 q' p').mp hp')).symm
  · exact fun p q => rel_inverse hz h.bijective.1.1.1.1 q p

end Boffa.InternalGroundCones
