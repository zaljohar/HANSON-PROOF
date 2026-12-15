import Boffa.InternalForcingAction
import Boffa.InternalFullNameDecisions
import Boffa.InternalBinaryClosure

namespace Boffa.InternalManuscriptAction
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalNameAssignments InternalConditionAction InternalFullNameDecisions
  InternalWellOrdering InternalChoice InternalRankReservoir InternalTripleForcing
  InternalBitNames InternalForcingCardinals InternalBinaryClosure InternalOmega

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
local notation "K" => kappa hZF hAC
local notation "Coords" => coordinates hZF I K
local notation "S" => InternalManuscriptDecisions.forcing hZF hAC I
local notation "P" => GroundPoset.Poset.carrier (InternalManuscriptDecisions.forcing hZF hAC I)

structure Lift (C F : M) (π : M ≃ M) : Prop where
  coord : IsBijection E C Coords Coords
  sym : Symmetry E P (orderGraph hZF hAC I) F π
  moves : ∀ p, E p P → π p = move hZF Coords (booleans hZF) C p

theorem exists_lift {C : M} (hc : IsBijection E C Coords Coords) :
    ∃ F, ∃ π : M ≃ M, Lift hZF hAC I C F π := by
  have ho : ∀ p q, E p P → E q P → (Rel E (orderGraph hZF hAC I) p q ↔ Subset E q p) :=
    fun p q hp hq => order_representation hZF hAC I ⟨p,hp⟩ ⟨q,hq⟩
  obtain ⟨F,π,s,h⟩ := InternalConditionAction.exists_lift hZF hc
    (InternalManuscriptDecisions.condition_iff hZF hAC I) ho
  exact ⟨F,π,hc,s,h⟩

variable {hZF hAC I} {C F : M} {π : M ≃ M}

theorem Lift.bit (l : Lift hZF hAC I C F π) {p x y : M}
    (hp : E p P) (hc : Rel E C x y) (b : M) :
    Rel E (π p) y b ↔ Rel E p x b := by
  rw [l.moves p hp]
  exact move_at hZF l.coord
    ((InternalManuscriptDecisions.condition_iff hZF hAC I p).mp hp).1.1 hc b

theorem Lift.empty (l : Lift hZF hAC I C F π) : π (InternalSets.empty hZF) = InternalSets.empty hZF := by
  rw [l.moves _ (empty_condition hZF hAC I)]
  have hr := (isPartialFunction_empty hZF Coords (booleans hZF)).1
  have hr' : IsRelation E (move hZF Coords (booleans hZF) C (InternalSets.empty hZF)) Coords
      (booleans hZF) := InternalRelationOperations.compose_relation hZF _ _ _ _
  apply graph_ext hZF hr' hr
  intro y b
  rw [moved hZF l.coord hr]
  constructor
  · rintro ⟨x,_,hb⟩
    exact (not_rel_empty hZF _ _ hb).elim
  · intro hb
    exact (not_rel_empty hZF _ _ hb).elim

theorem Lift.check (l : Lift hZF hAC I C F π) (x : M) :
    act hZF P F (checkName hZF hAC I x).val = (checkName hZF hAC I x).val :=
  fixes_check hZF l.sym.perm (empty_condition hZF hAC I) l.empty x

noncomputable def Lift.action (l : Lift hZF hAC I C F π) :
    ForcingSymmetry.Symmetry (atomic hZF hAC I) :=
  forcingAction S hZF (order_representation hZF hAC I) l.sym

theorem Lift.forcing (l : Lift hZF hAC I C F π) (p : Condition hZF hAC I)
    {n : ℕ} (φ : Formula n) (v : Fin n → Name hZF hAC I) :
    ForcingSemantics.Forces (atomic hZF hAC I) (l.action.condition p) φ
      (fun i => l.action.names (v i)) ↔ ForcingSemantics.Forces (atomic hZF hAC I) p φ v :=
  ForcingSymmetry.forces_iff l.action p φ v

/-- If every used coordinate that lands back in the domain is fixed, the
actual binary union works at the manuscript cardinal. -/
theorem Lift.common (l : Lift hZF hAC I C F π) (p : Condition hZF hAC I)
    (disp : ∀ x y b c, Rel E C x y → Rel E p.val x b → Rel E p.val y c → x = y) :
    ∃ q : Condition hZF hAC I, q.val = binaryUnion hZF p.val (π p.val) ∧
      q ≤ p ∧ q ≤ l.action.condition p := by
  obtain ⟨s,e,hw⟩ := exists_exact_witnesses hZF hAC
  have ht : E (booleans hZF) K := by
    rw [booleans_eq_succ_one,one_eq_succ_zero]
    exact hw.1.2.1.1.1 _ hw.1.2.2.1 _
      (hw.2.1 _ (succ_mem_omega hZF (succ_mem_omega hZF (empty_mem_omega hZF))))
  have hp := (InternalManuscriptDecisions.condition_iff hZF hAC I p.val).mp p.property
  have hagree : Agree E p.val (π p.val) := by
    intro y b c hb hc
    rw [l.moves _ p.property,moved hZF l.coord hp.1.1] at hc
    obtain ⟨x,hx,hc⟩ := hc
    exact hp.1.2 y b c hb (disp x y c b hx hc hb ▸ hc)
  exact exists_binaryUnion_condition hZF hw.1.2.2.1 ht (witnesses_common_bound hZF hw)
    hw.2.2.1 (A := Coords) (B := booleans hZF) p (l.action.condition p) hagree

end Boffa.InternalManuscriptAction
