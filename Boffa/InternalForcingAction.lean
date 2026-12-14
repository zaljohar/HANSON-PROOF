import Boffa.ForcingSymmetry
import Boffa.InternalConditionAction
import Boffa.InternalSetNameForcing
import Boffa.InternalCheckNames
import Boffa.GroundGenericTransport

namespace Boffa.InternalNameAssignments
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalGlobalNameActionSpec InternalInduction InternalTransitiveClosure
  GroundPoset InternalSetNameForcing

universe u
variable {M : Type u} {E : M → M → Prop} {P F r : M} {π : M ≃ M}

def fixesCheckFormula : Formula 4 :=
  .all ((InternalCheckNames.checkAt 1 0 2).implies (valueAt 0 0 3 4))

theorem fixes_check (hZF : ZFModel E) (hf : ConditionPermutation (E := E) P F π)
    {t : M} (ht : E t P) (hfix : π t = t) (x : M) :
    act hZF P F (InternalCheckNames.check hZF t x) = InternalCheckNames.check hZF t x := by
  let c := InternalCheckNames.check hZF t
  have hn : ∀ y, IsName E P (c y) := InternalCheckNames.check_isName hZF ht
  let v := extend t (params2 P F)
  have spec : ∀ y, Realize E fixesCheckFormula (extend y v) ↔ act hZF P F (c y) = c y := by
    intro y
    simp only [fixesCheckFormula, Realize, InternalCheckNames.realize_checkAt, realize_valueAt]
    change (∀ z, InternalCheckNames.IsCheck E t y z → Value E P F z z) ↔ _
    constructor
    · intro h
      exact unique hZF (value_act hZF F (hn y)) (h _ (InternalCheckNames.isCheck_check hZF t y))
    · intro h z hz
      have he : z = c y := (InternalCheckNames.isCheck_iff_eq hZF t y z).mp hz
      subst z
      have hv := value_act hZF F (hn y)
      rw [h] at hv
      exact hv
  let D := transitiveClosure hZF (singleton hZF x)
  apply (spec x).mp
  refine transitive_bound_induction hZF D
    (fun a b ha hb => transitiveClosure_transitive hZF _ a ha b hb)
    fixesCheckFormula v ?_ x (mem_transitiveClosure_singleton hZF x)
  intro y _ ih
  apply (spec y).mpr
  apply name_ext hZF ((action hZF hf).1 _ (hn y)) (hn y)
  intro a p
  rw [(action hZF hf).2 _ (hn y)]
  have eq : ∀ b q, Rel E (c y) b q → act hZF P F b = b ∧ π q = q := by
    intro b q h
    obtain ⟨rfl,z,hz,rfl⟩ := (InternalCheckNames.rel_check hZF t y b q).mp h
    exact ⟨(spec z).mp (ih z hz),hfix⟩
  constructor
  · rintro ⟨b,q,hb,rfl,rfl⟩
    rw [(eq b q hb).1,(eq b q hb).2]
    exact hb
  · intro h
    exact ⟨a,p,h,(eq a p h).1.symm,(eq a p h).2.symm⟩

noncomputable def nameEquiv (hZF : ZFModel E) (s : Symmetry E P r F π) :
    Name E P ≃ Name E P where
  toFun a := ⟨_,(action hZF s.perm).1 a.val a.property⟩
  invFun a := ⟨_,(action hZF (s.reverse hZF).perm).1 a.val a.property⟩
  left_inv a := Subtype.ext (left_inverse hZF s.perm (s.reverse hZF).perm a.property)
  right_inv a := Subtype.ext (left_inverse hZF (s.reverse hZF).perm s.perm a.property)

variable (S : Poset E) (order : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q)

def condEquiv (s : Symmetry E S.carrier r F π) : Condition S ≃ Condition S where
  toFun p := ⟨π p.val,s.perm.1 _ p.property⟩
  invFun p := ⟨π.symm p.val,s.back _ p.property⟩
  left_inv p := Subtype.ext (π.symm_apply_apply p.val)
  right_inv p := Subtype.ext (π.apply_symm_apply p.val)

def condOrder (ho : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (s : Symmetry E S.carrier r F π) : Condition S ≃o Condition S where
  toEquiv := condEquiv S s
  map_rel_iff' := by
    intro p q
    exact (ho (condEquiv S s p) (condEquiv S s q)).symm.trans
      ((s.le _ _ p.property q.property).trans (ho p q))

def definable (ho : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (s : Symmetry E S.carrier r F π) :
    GroundGenericTransport.DefinableMap (condOrder S ho s) where
  arity := 2
  graph := (Formula.member 1 2).and (relAt 3 0 1)
  params := params2 S.carrier F
  graph_iff := by
    intro p y
    rw [realize_and,realize_relAt]
    change E y S.carrier ∧ Rel E F p.val y ↔ y = π p.val
    constructor
    · exact fun h => (s.perm.2 _ _ p.property h.1).mp h.2
    · rintro rfl
      have ht := s.perm.1 _ p.property
      exact ⟨ht,(s.perm.2 _ _ p.property ht).mpr rfl⟩

noncomputable def forcingAction (hZF : ZFModel E)
    (ho : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q)
    (s : Symmetry E S.carrier r F π) :
    ForcingSymmetry.Symmetry (atomic hZF S r ho) where
  condition := condOrder S ho s
  names := nameEquiv hZF s
  eqv_iff p a b := eqv_iff hZF s a.property b.property p.val
  member_iff p a b := by
    rw [atomic_member_iff,atomic_member_iff]
    exact member_iff hZF s p.property a.property b.property

end Boffa.InternalNameAssignments
