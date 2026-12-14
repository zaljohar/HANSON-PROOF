import Boffa.InternalGlobalNameAction

namespace Boffa.InternalNameAssignments
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalNameInduction InternalUnboundedFunctions
  InternalNameActionInverse InternalGlobalNameActionSpec InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def reverseGraph (hZF : ZFModel E) (P F : M) : M :=
  graph hZF (n := 1) (relAt 2 1 0) (extend F Fin.elim0) P P

theorem reverse_represents (hZF : ZFModel E) {P F : M} {π : M ≃ M}
    (hf : ConditionPermutation (E := E) P F π)
    (back : ∀ p, E p P → E (π.symm p) P) :
    ConditionPermutation (E := E) P (reverseGraph hZF P F) π.symm := by
  refine ⟨back,?_⟩
  intro p q hp hq
  rw [reverseGraph,rel_graph,realize_relAt]
  change E p P ∧ E q P ∧ Rel E F q p ↔ q = π.symm p
  rw [hf.2 q p hq hp]
  constructor
  · rintro ⟨_,_,rfl⟩
    exact (π.symm_apply_apply q).symm
  · rintro rfl
    exact ⟨hp,hq,(π.apply_symm_apply p).symm⟩

def composeFormula : Formula 5 :=
  .all (.all (.all (((valueAt 3 2 4 5).and
    ((valueAt 2 1 4 6).and (valueAt 3 0 4 7))).implies (.equal 1 0))))

theorem act_compose (hZF : ZFModel E) {P F G H : M} {π σ : M ≃ M}
    (hf : ConditionPermutation (E := E) P F π)
    (hg : ConditionPermutation (E := E) P G σ)
    (hh : ConditionPermutation (E := E) P H (π.trans σ))
    {x : M} (hx : IsName E P x) :
    act hZF P G (act hZF P F x) = act hZF P H x := by
  have f := action hZF hf
  have g := action hZF hg
  have h := action hZF hh
  let Q := fun t => ∀ y z w, Value E P F t y ∧ Value E P G y z ∧ Value E P H t w → z = w
  suffices q : Q x from q _ _ _ ⟨value_act hZF F hx,
    value_act hZF G (f.1 x hx),value_act hZF H hx⟩
  refine child_induction hZF composeFormula (extend P (extend F (params2 G H))) Q ?_ ?_ x
  · intro t
    simp only [composeFormula, Realize, realize_and, realize_valueAt]
    rfl
  intro t ih y z w hv
  have ht : IsName E P t := by
    obtain ⟨D,K,hk,hr⟩ := hv.1
    exact ⟨D,functionOn_typed hZF hk.2.1 hr,hk.1⟩
  have hy := unique hZF hv.1 (value_act hZF F ht)
  subst y
  rw [unique hZF hv.2.1 (value_act hZF G (f.1 t ht)),unique hZF hv.2.2 (value_act hZF H ht)]
  have ih' : ∀ b q, Rel E t b q → act hZF P G (act hZF P F b) = act hZF P H b := by
    intro b q hb
    have hn := (name_child hZF ht hb).1
    exact ih b q hb _ _ _ ⟨value_act hZF F hn,value_act hZF G (f.1 b hn),value_act hZF H hn⟩
  apply name_ext hZF (g.1 _ (f.1 t ht)) (h.1 t ht)
  intro a p
  rw [g.2 _ (f.1 t ht), h.2 _ ht]
  constructor
  · rintro ⟨c,r,hc,rfl,rfl⟩
    obtain ⟨b,q,hb,rfl,rfl⟩ := (f.2 t ht c r).mp hc
    exact ⟨b,q,hb,ih' b q hb,rfl⟩
  · rintro ⟨b,q,hb,rfl,rfl⟩
    exact ⟨_,_,action_maps_child f ht hb,(ih' b q hb).symm,rfl⟩

end Boffa.InternalNameAssignments
