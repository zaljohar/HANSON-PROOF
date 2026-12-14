import Boffa.InternalNameAssignments

namespace Boffa.InternalNameAssignments
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalNameInduction InternalUnboundedFunctions InternalRelationOperations
  InternalNameActionStep InternalFunctionUpdates

universe u
variable {M : Type u} {E : M → M → Prop}

def goodFormula : Formula 3 :=
  (valueFormula.rename (extend 1 (extend 0 (extend 2 (extend 3 Fin.elim0))))).exists_

theorem good_spec (P F x : M) :
    Realize E goodFormula (extend x (params2 P F)) ↔ ∃ y, Value E P F x y := by
  simp only [goodFormula, realize_exists, realize_rename, realize_value]
  rfl

theorem graph_on (hZF : ZFModel E) (P F B : M)
    (total : ∀ x, E x B → ∃ y, Value E P F x y) :
    ∃ H, IsFunctionOn E H B ∧
      ∀ x y, Rel E H x y ↔ E x B ∧ Value E P F x y := by
  let v := params2 P F
  have hs : ∀ x y, Realize E valueFormula (extend x (extend y v)) ↔
      Value E P F x y := fun _ _ => realize_value _
  have ht : ∀ x, E x B → ∃! y,
      Realize E valueFormula (extend x (extend y v)) := by
    intro x hx
    obtain ⟨y,hy⟩ := total x hx
    exact ⟨y,(hs x y).mpr hy,fun z hz => unique hZF ((hs x z).mp hz) hy⟩
  obtain ⟨R,hR⟩ := hZF.replacement 2 valueFormula v B ht
  refine ⟨graph hZF valueFormula v B R, functionOn_of_function (B := R) ?_, ?_⟩
  · apply graph_function hZF
    · intro x y z _ _ _ hy hz
      exact unique hZF ((hs x y).mp hy) ((hs x z).mp hz)
    · intro x hx
      obtain ⟨y,hy,_⟩ := ht x hx
      exact ⟨y,(hR y).mpr ⟨x,hx,hy⟩,hy⟩
  · intro x y
    rw [rel_graph, hs]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h =>
      ⟨h.1,(hR y).mpr ⟨x,h.1,(hs x y).mpr h.2⟩,h.2⟩⟩

theorem maximal (hZF : ZFModel E) {P D : M} (F : M) (hd : ClosedNames E P D) :
    ∃ B H, Assignment E P F B H ∧
      ∀ x, E x B ↔ E x D ∧ ∃ y, Value E P F x y := by
  obtain ⟨B,hb⟩ := hZF.separation 2 goodFormula (params2 P F) D
  have hb' : ∀ x, E x B ↔ E x D ∧ ∃ y, Value E P F x y := by
    intro x
    rw [hb,good_spec]
  have hc : ClosedNames E P B := by
    intro x hx z hz
    obtain ⟨hxD,y,C,K,hk,hxy⟩ := (hb' x).mp hx
    obtain ⟨b,hbD,q,hq,hp⟩ := hd x hxD z hz
    have hbC := (child_mem_closed hZF hk.1 (functionOn_typed hZF hk.2.1 hxy)
      (show Rel E x b q from ⟨z,hp,hz⟩)).1
    obtain ⟨a,ha⟩ := hk.2.1.2.2 b hbC
    exact ⟨b,(hb' b).mpr ⟨hbD,a,C,K,hk,ha⟩,q,hq,hp⟩
  obtain ⟨H,hH,hr⟩ := graph_on hZF P F B (fun x hx => ((hb' x).mp hx).2)
  refine ⟨B,H,⟨hc,hH,?_⟩,hb'⟩
  intro x y hxy
  obtain ⟨hx,C,K,hk,hkxy⟩ := (hr x y).mp hxy
  apply rule_congr (hk.2.2 x y hkxy)
  intro b q hq a
  have hbB := (child_mem_closed hZF hc hx hq).1
  obtain ⟨u,hu⟩ := hk.2.1.2.2 b
    (child_mem_closed hZF hk.1 (functionOn_typed hZF hk.2.1 hkxy) hq).1
  rw [hr]
  exact ⟨fun ha => ⟨hbB,C,K,hk,ha⟩, fun ha =>
    (unique hZF (show Value E P F b u from ⟨C,K,hk,hu⟩) ha.2) ▸ hu⟩

theorem extend_assignment (hZF : ZFModel E) {P F B H x : M}
    (h : Assignment E P F B H) (hx : ¬ E x B) (hr : IsRelation E x B P) :
    ∃ y, Value E P F x y := by
  obtain ⟨R,hR⟩ := functionOn_bound hZF h.2.1
  let y := actionStep hZF x H F R P
  have hy : IsName E P y := by
    apply (name_iff_children hZF P y).mpr
    intro z hz
    obtain ⟨a,_,p,hp,hpair⟩ := actionStep_typed hZF x H F R P z hz
    obtain ⟨_,_,b,q,_,ha,_⟩ := (actionStep_spec hZF x H F R P a p).mp ⟨z,hpair,hz⟩
    exact ⟨a,(h.2.2 b a ha).1,p,hp,hpair⟩
  have ry : Rule E P F H x y := by
    refine ⟨hy,?_⟩
    intro a p
    rw [show y = actionStep hZF x H F R P from rfl, actionStep_spec]
    constructor
    · exact fun hh => hh.2
    · rintro ⟨hp,b,q,hb,ha,hq⟩
      exact ⟨(rel_typed hZF hR.1.1 ha).2,hp,b,q,hb,ha,hq⟩
  let K := update hZF H x y
  have eq : ∀ b, E b B → ∀ a, Rel E H b a ↔ Rel E K b a := by
    intro b hb a
    rw [show K = update hZF H x y from rfl, rel_update]
    exact ⟨Or.inl, fun ha => ha.elim id (fun e => (hx (e.1 ▸ hb)).elim)⟩
  refine ⟨y,insert hZF x B,K,⟨closedNames_insert hZF h.1 hr,
    functionOn_update hZF h.2.1 hx,?_⟩,rel_update_at hZF H x y⟩
  intro u v huv
  rcases (rel_update hZF H x y u v).mp huv with h₀ | ⟨rfl,rfl⟩
  · exact rule_congr (h.2.2 u v h₀) (fun b _ hb =>
      eq b (child_mem_closed hZF h.1 (functionOn_typed hZF h.2.1 h₀) hb).1)
  · exact rule_congr ry (fun b _ hb => eq b (rel_typed hZF hr hb).1)

def coveredFormula : Formula 3 := (Formula.member 0 1).implies (.member 0 2)

theorem exists_assignment (hZF : ZFModel E) {P D : M} (F : M)
    (hd : ClosedNames E P D) : ∃ H, Assignment E P F D H := by
  obtain ⟨B,H,h,hb⟩ := maximal hZF F hd
  have cover : ∀ x, E x D → E x B := by
    apply child_induction hZF coveredFormula (params2 D B) (fun x => E x D → E x B)
    · intro x
      exact Iff.rfl
    intro x ih hx
    by_cases hxB : E x B
    · exact hxB
    apply (hb x).mpr
    refine ⟨hx,extend_assignment hZF h hxB ?_⟩
    intro z hz
    obtain ⟨b,hbD,q,hq,hp⟩ := hd x hx z hz
    exact ⟨b,ih b q ⟨z,hp,hz⟩ hbD,q,hq,hp⟩
  have e := hZF.extensionality D B (fun x => ⟨cover x,fun hx => ((hb x).mp hx).1⟩)
  exact ⟨H,e.symm ▸ h⟩

theorem exists_unique_value (hZF : ZFModel E) {P x : M} (F : M)
    (hx : IsName E P x) : ∃! y, Value E P F x y := by
  obtain ⟨D,hx,hd⟩ := hx
  obtain ⟨H,h⟩ := exists_assignment hZF F hd
  obtain ⟨y,hy⟩ := h.2.1.2.2 x hx
  have v : Value E P F x y := ⟨D,H,h,hy⟩
  exact ⟨y,v,fun _ hz => unique hZF hz v⟩

end Boffa.InternalNameAssignments
