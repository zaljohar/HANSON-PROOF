import Boffa.InternalDisplacement
import Boffa.InternalFamilyClosure

namespace Boffa.InternalWeakHomogeneity

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalFreshRows InternalTripleForcing InternalRelationOperations
  InternalWellOrdering InternalRankReservoir InternalFullNameDecisions
  InternalManuscriptAction InternalFiberSwap InternalFreshLabels InternalCardinals
  InternalForcingCardinals InternalOmega InternalFamilyClosure InternalBitNames InternalBinaryClosure InternalConditionAction

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E) (hc : Choice E) (I : M)
local notation "K" => kappa hz hc
local notation "Coords" => coordinates hz I K

theorem condition_labels (p : Condition hz hc I) :
    ∃ D, Subset E D K ∧ Injects E D (mu hz hc) ∧
      ∀ x i ξ d, Rel E p.val (triple hz x i ξ) d → E i D := by
  obtain ⟨s,e,hw⟩ := exists_exact_witnesses hz hc
  have hp := (InternalManuscriptDecisions.condition_iff hz hc I p.val).mp p.property
  have hd := isDomain_domain hz hp.1.1
  have hin : Injects E (domain hz p.val Coords) (mu hz hc) :=
    condition_domain_injects_common hz (A := Coords) (B := booleans hz)
      p.property (witnesses_common_bound hz hw)
  obtain ⟨D,hD,ds⟩ := project hz hc hin K middleFormula Fin.elim0 (by
    intro c i j _ hi hj
    obtain ⟨x,u,hx⟩ := (middle_spec hz i c).mp hi
    obtain ⟨y,v,hy⟩ := (middle_spec hz j c).mp hj
    exact ((triple_eq_iff hz x i u y j v).mp (hx.symm.trans hy)).2.1)
  refine ⟨D,fun i hi => ((ds i).mp hi).1,hD,?_⟩
  intro x i ξ d hd'
  have hmem := (rel_typed hz hp.1.1 hd').1
  obtain ⟨y,_,j,hj,v,_,he⟩ := (mem_coordinates hz _ I K).mp hmem
  have eq := ((triple_eq_iff hz _ _ _ _ _ _).mp he).2.1
  exact (ds i).mpr ⟨eq.symm ▸ hj,_,(hd _).mpr ⟨d,hd'⟩,(middle_spec hz _ _).mpr ⟨x,ξ,rfl⟩⟩

include hz in
theorem identity_graph :
    ∃ g, IsBijection E g I I ∧ ∀ x, E x I → Rel E g x x := by
  let φ : Formula 2 := .equal 0 1
  let g := graph hz φ Fin.elim0 I I
  have spec (x y : M) : Rel E g x y ↔ E x I ∧ E y I ∧ x = y := by
    rw [rel_graph]
    rfl
  have h : IsInjection E g I I := graph_injection hz φ Fin.elim0 I I
    (fun x y z _ _ _ (h : x = y) (h' : x = z) => h.symm.trans h')
    (fun x hx => ⟨x,hx,rfl⟩)
    (fun x y z _ _ _ (h : x = z) (h' : y = z) => h.trans h'.symm)
  have hi x hx := (spec x x).mpr ⟨hx,hx,rfl⟩
  exact ⟨g,⟨h,fun x hx => ⟨x,hi x hx⟩⟩,hi⟩

/-- Moving only the row labels can make any two conditions compatible while
preserving the copied graph and every old element under generic transport. -/
theorem move_to_compatible (p q : Condition hz hc I) (R B : M) :
    ∃ C F, ∃ π : M ≃ M, ∃ l : Lift hz hc I C F π,
      GraphMotion hz hc I C R B id ∧ ∃ r : Condition hz hc I,
      r ≤ l.action.condition p ∧ r ≤ q := by
  obtain ⟨s,e,hw⟩ := exists_exact_witnesses hz hc
  obtain ⟨P,hPK,hPin,hP⟩ := condition_labels hz hc I p
  obtain ⟨Q,hQK,hQin,hQ⟩ := condition_labels hz hc I q
  let S := binaryUnion hz P Q
  have hS : Subset E S K := fun i hi =>
    ((mem_binaryUnion hz i P Q).mp hi).elim (hPK i) (hQK i)
  obtain ⟨T,H,ht,hH⟩ := fresh_injection hz hc hw
    (union_bound hz hc hPin hQin hw.2.1 ⟨s,hw.2.2.1⟩)
  have partners : Partners E K H S :=
    ⟨hS,hH.1.2,fun i j hij =>
      let h' := rel_typed hz hH.1.1.1 hij
      ⟨h'.1,(ht j).mp h'.2⟩,hH.1.1.2,hH.2⟩
  obtain ⟨g,hg,hid⟩ := identity_graph hz I
  obtain ⟨C,hC,pre,push⟩ := coordinates_bijection partners hz hg (empty hz)
  obtain ⟨F,π,l⟩ := exists_lift hz hc I hC
  have motion : GraphMotion hz hc I C R B id := by
    refine ⟨fun _ h => h,fun x hx => ⟨x,hx,rfl⟩,?_,fun _ _ _ _ => Iff.rfl,
      fun _ _ _ => Iff.rfl⟩
    intro x hx
    constructor
    · intro i hi
      obtain ⟨j,hj,hij⟩ := swap_total partners (empty hz) x hi
      exact ⟨j,hj,fun ξ hξ => push x x i j ξ (hid x hx) hi hj hξ hij⟩
    · intro j hj
      obtain ⟨i,hi,hji⟩ := swap_total partners (empty hz) x hj
      exact ⟨i,hi,fun ξ hξ => push x x i j ξ (hid x hx) hi hj hξ (swap_symm hji)⟩
  have hp := (InternalManuscriptDecisions.condition_iff hz hc I p.val).mp p.property
  have agree : InternalBinaryClosure.Agree E (l.action.condition p).val q.val := by
    intro y d b hd hb
    change Rel E (π p.val) y d at hd
    rw [l.moves _ p.property,moved hz l.coord hp.1.1] at hd
    obtain ⟨x,hxy,hx⟩ := hd
    obtain ⟨a,a',i,j,ξ,rfl,rfl,_,hswap⟩ := pre x y hxy
    obtain ⟨⟨k,w,hkw,_⟩,_⟩ := overlap partners
      ((mem_binaryUnion hz _ _ _).mpr (Or.inl (hP a i ξ d hx)))
      ((mem_binaryUnion hz _ _ _).mpr (Or.inr (hQ a' j ξ b hb))) hswap
    exact (not_rel_empty hz _ _ hkw).elim
  have ht' : E (booleans hz) K := by
    rw [booleans_eq_succ_one,one_eq_succ_zero]
    exact hw.1.2.1.1.1 _ hw.1.2.2.1 _ (hw.2.1 _ (succ_mem_omega hz
      (succ_mem_omega hz (empty_mem_omega hz))))
  obtain ⟨r,_,hrp,hrq⟩ := InternalBinaryClosure.exists_binaryUnion_condition hz
    hw.1.2.2.1 ht' (witnesses_common_bound hz hw) hw.2.2.1
    (A := Coords) (B := booleans hz) (l.action.condition p) q agree
  exact ⟨C,F,π,l,motion,r,hrp,hrq⟩

end Boffa.InternalWeakHomogeneity
