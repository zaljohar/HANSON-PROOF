import Boffa.InternalNameRecursion

namespace Boffa.InternalNameAssignments
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalNameInduction InternalUnboundedFunctions
  InternalNameActionInverse InternalGlobalNameActionSpec InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def act (hZF : ZFModel E) (P F x : M) : M := by
  classical
  exact if hx : IsName E P x then Classical.choose (exists_unique_value hZF F hx) else x

theorem value_act (hZF : ZFModel E) {P x : M} (F : M) (hx : IsName E P x) :
    Value E P F x (act hZF P F x) := by
  rw [act, dif_pos hx]
  exact (Classical.choose_spec (exists_unique_value hZF F hx)).1

theorem action (hZF : ZFModel E) {P F : M} {π : M ≃ M}
    (hf : ConditionPermutation (E := E) P F π) :
    ActionEquation (E := E) P π (act hZF P F) := by
  constructor
  · intro x hx
    obtain ⟨_,_,h,hr⟩ := value_act hZF F hx
    exact (h.2.2 _ _ hr).1
  intro x hx a p
  obtain ⟨D,H,h,hr⟩ := value_act hZF F hx
  rw [(h.2.2 _ _ hr).2 a p]
  constructor
  · rintro ⟨hp,b,q,hb,ha,hq⟩
    exact ⟨b,q,hb,unique hZF ⟨D,H,h,ha⟩ (value_act hZF F (name_child hZF hx hb).1),
      (hf.2 q p (name_child hZF hx hb).2 hp).mp hq⟩
  · rintro ⟨b,q,hb,rfl,rfl⟩
    obtain ⟨hbD,hq⟩ := child_mem_closed hZF h.1 (functionOn_typed hZF h.2.1 hr) hb
    obtain ⟨c,hc⟩ := h.2.1.2.2 b hbD
    have he := unique hZF (show Value E P F b c from ⟨D,H,h,hc⟩)
      (value_act hZF F (name_child hZF hx hb).1)
    exact ⟨hf.1 q hq,b,q,hb,he ▸ hc,(hf.2 q _ hq (hf.1 q hq)).mpr rfl⟩

def valueAt {n : ℕ} (x y P F : Fin n) : Formula n :=
  valueFormula.rename (extend x (extend y (extend P (extend F Fin.elim0))))

theorem realize_valueAt {n : ℕ} (x y P F : Fin n) (v : Fin n → M) :
    Realize E (valueAt x y P F) v ↔ Value E (v P) (v F) (v x) (v y) := by
  rw [valueAt,realize_rename,realize_value]
  rfl

def inverseFormula : Formula 4 :=
  .all (.all (((valueAt 2 1 3 4).and (valueAt 1 0 3 5)).implies (.equal 0 2)))

theorem left_inverse (hZF : ZFModel E) {P F G : M} {π : M ≃ M}
    (hf : ConditionPermutation (E := E) P F π)
    (hg : ConditionPermutation (E := E) P G π.symm)
    {x : M} (hx : IsName E P x) : act hZF P G (act hZF P F x) = x := by
  have f := action hZF hf
  have g := action hZF hg
  let Q := fun t => ∀ y z, Value E P F t y ∧ Value E P G y z → z = t
  suffices h : Q x from h _ _ ⟨value_act hZF F hx,value_act hZF G (f.1 x hx)⟩
  refine child_induction hZF inverseFormula (extend P (params2 F G)) Q ?_ ?_ x
  · intro t
    simp only [inverseFormula, Realize, realize_and, realize_valueAt]
    rfl
  intro t ih y z hv
  have ht : IsName E P t := by
    obtain ⟨D,H,h,hr⟩ := hv.1
    exact ⟨D,functionOn_typed hZF h.2.1 hr,h.1⟩
  have hy := unique hZF hv.1 (value_act hZF F ht)
  subst y
  have hz := unique hZF hv.2 (value_act hZF G (f.1 t ht))
  subst z
  have ih' : ∀ b q, Rel E t b q → act hZF P G (act hZF P F b) = b := by
    intro b q hb
    have hn := (name_child hZF ht hb).1
    exact ih b q hb _ _ ⟨value_act hZF F hn,value_act hZF G (f.1 b hn)⟩
  apply name_ext hZF (g.1 _ (f.1 t ht)) ht
  intro a p
  rw [g.2 _ (f.1 t ht)]
  constructor
  · rintro ⟨c,r,hc,rfl,rfl⟩
    obtain ⟨b,q,hb,rfl,rfl⟩ := (f.2 t ht c r).mp hc
    rw [ih' b q hb, π.symm_apply_apply]
    exact hb
  · intro ha
    exact ⟨_,_,action_maps_child f ht ha,(ih' a p ha).symm,(π.symm_apply_apply p).symm⟩

theorem inverse_action (hZF : ZFModel E) {P F G : M} {π : M ≃ M}
    (hf : ConditionPermutation (E := E) P F π)
    (hg : ConditionPermutation (E := E) P G π.symm) :
    InverseActionEquation (E := E) P π (act hZF P F) (act hZF P G) :=
  ⟨action hZF hf,action hZF hg,fun _ hx => left_inverse hZF hf hg hx,
    fun _ hx => left_inverse hZF hg hf hx⟩

end Boffa.InternalNameAssignments
