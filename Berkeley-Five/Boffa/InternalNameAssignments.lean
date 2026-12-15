import Boffa.InternalNameInduction
import Boffa.InternalGlobalNameActionSpec

namespace Boffa.InternalNameAssignments
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalNameInduction InternalUnboundedFunctions
  InternalNameActionStep InternalNameActionInverse InternalGlobalNameActionSpec
  InternalFunctionUpdates

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Enforce typing on the output condition, since Represents only controls
the graph on the specified rectangle. -/
def Rule (E : M → M → Prop) (P F H x y : M) : Prop :=
  IsName E P y ∧ ∀ a p, Rel E y a p ↔ E p P ∧
    ∃ b q, Rel E x b q ∧ Rel E H b a ∧ Rel E F q p

def Assignment (E : M → M → Prop) (P F D H : M) : Prop :=
  ClosedNames E P D ∧ IsFunctionOn E H D ∧
  ∀ x y, Rel E H x y → Rule E P F H x y

def Value (E : M → M → Prop) (P F x y : M) : Prop :=
  ∃ D H, Assignment E P F D H ∧ Rel E H x y

-- [x,y,P,F], then [H,D,x,y,P,F], then [v,u,H,D,x,y,P,F].
def valueFormula : Formula 4 :=
  ((closedNamesAt 4 1).and ((functionOnAt 0 1).and
    ((Formula.all (.all ((relAt 2 1 0).implies
      ((nameAt 6 0).and (.all (.all ((relAt 2 1 0).iff
        ((Formula.member 0 8).and
          ((relAt 5 1 0).and ((relAt 6 1 3).and (relAt 11 0 2))).exists_.exists_)))))))).and
      (relAt 0 2 3)))).exists_.exists_

theorem realize_value (v : Fin 4 → M) :
    Realize E valueFormula v ↔ Value E (v 2) (v 3) (v 0) (v 1) := by
  simp only [valueFormula, realize_exists, realize_and, realize_closedNamesAt,
    realize_functionOnAt, Realize, realize_relAt, realize_nameAt, realize_iff,
    Value, Assignment, Rule]
  constructor
  · rintro ⟨D,H,hD,hH,hr,h⟩
    exact ⟨D,H,⟨hD,hH,hr⟩,h⟩
  · rintro ⟨D,H,⟨hD,hH,hr⟩,h⟩
    exact ⟨D,H,hD,hH,hr,h⟩

theorem name_ext (hZF : ZFModel E) {P y z : M}
    (hy : IsName E P y) (hz : IsName E P z)
    (h : ∀ a p, Rel E y a p ↔ Rel E z a p) : y = z := by
  obtain ⟨_,hy,hD⟩ := hy
  obtain ⟨_,hz,hC⟩ := hz
  exact graph_ext hZF (hD _ hy) (hC _ hz) h

theorem rule_congr {P F H K x y : M}
    (h : Rule E P F H x y)
    (eq : ∀ b q, Rel E x b q → ∀ a, Rel E H b a ↔ Rel E K b a) :
    Rule E P F K x y := by
  refine ⟨h.1, fun a p => (h.2 a p).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · rintro ⟨b,q,hb,ha,hp⟩
    exact ⟨b,q,hb,(eq b q hb a).mp ha,hp⟩
  · rintro ⟨b,q,hb,ha,hp⟩
    exact ⟨b,q,hb,(eq b q hb a).mpr ha,hp⟩

def agreeFormula : Formula 3 :=
  .all (.all (((relAt 3 2 1).and (relAt 4 2 0)).implies (.equal 1 0)))

theorem agree (hZF : ZFModel E) {P F D C H K : M}
    (h : Assignment E P F D H) (k : Assignment E P F C K) (x : M) :
    ∀ y z, Rel E H x y ∧ Rel E K x z → y = z := by
  refine child_induction hZF agreeFormula (params2 H K)
    (fun t => ∀ y z, Rel E H t y ∧ Rel E K t z → y = z) ?_ ?_ x
  · intro t
    simp only [agreeFormula, Realize, realize_and, realize_relAt]
    rfl
  intro t ih y z hyz
  have ht := functionOn_typed hZF h.2.1 hyz.1
  have ht' := functionOn_typed hZF k.2.1 hyz.2
  have eq : ∀ b q, Rel E t b q → ∀ a, Rel E H b a ↔ Rel E K b a := by
    intro b q hb a
    obtain ⟨u,hu⟩ := h.2.1.2.2 b (child_mem_closed hZF h.1 ht hb).1
    obtain ⟨v,hv⟩ := k.2.1.2.2 b (child_mem_closed hZF k.1 ht' hb).1
    exact ⟨fun ha => (ih b q hb a v ⟨ha,hv⟩).symm ▸ hv,
      fun ha => (ih b q hb u a ⟨hu,ha⟩) ▸ hu⟩
  have ry := rule_congr (h.2.2 t y hyz.1) eq
  have rz := k.2.2 t z hyz.2
  exact name_ext hZF ry.1 rz.1 (fun a p => (ry.2 a p).trans (rz.2 a p).symm)

theorem unique (hZF : ZFModel E) {P F x y z : M}
    (hy : Value E P F x y) (hz : Value E P F x z) : y = z := by
  obtain ⟨_,_,h,hy⟩ := hy
  obtain ⟨_,_,k,hz⟩ := hz
  exact agree hZF h k x y z ⟨hy,hz⟩

end Boffa.InternalNameAssignments
