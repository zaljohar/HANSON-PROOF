import Boffa.InternalActionLaws
import Boffa.InternalGroundWitnessImage
import Boffa.InternalAtomicForcing

namespace Boffa.InternalNameAssignments
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalUnboundedFunctions InternalGlobalNameActionSpec
  InternalRelationOperations InternalNameRelations InternalGroundWitnessImage
  InternalSetNameForcingFormulas InternalSetNameForcing

universe u
variable {M : Type u} {E : M → M → Prop} {P F r : M} {π : M ≃ M}

/-- Only conditions in P have to respect the represented order. -/
structure Symmetry (E : M → M → Prop) (P r F : M) (π : M ≃ M) : Prop where
  perm : ConditionPermutation (E := E) P F π
  back : ∀ p, E p P → E (π.symm p) P
  le : ∀ p q, E p P → E q P → (Rel E r (π p) (π q) ↔ Rel E r p q)

theorem Symmetry.reverse (hZF : ZFModel E) (s : Symmetry E P r F π) :
    Symmetry E P r (reverseGraph hZF P F) π.symm := by
  refine ⟨reverse_represents hZF s.perm s.back,s.perm.1,?_⟩
  intro p q hp hq
  have h := s.le _ _ (s.back _ hp) (s.back _ hq)
  rw [π.apply_symm_apply,π.apply_symm_apply] at h
  exact h.symm

theorem raw_forward (hZF : ZFModel E) (s : Symmetry E P r F π)
    {Q T : M → M → M → Prop}
    (push : ∀ p a b, Q p a b → T (π p) (act hZF P F a) (act hZF P F b))
    {p a b : M} (hp : E p P) (hb : IsName E P b)
    (h : RawMemberOf E P r Q p a b) :
    RawMemberOf E P r T (π p) (act hZF P F a) (act hZF P F b) := by
  intro q hq hqp
  have hq' := s.back q hq
  have le := s.le _ _ hq' hp
  rw [π.apply_symm_apply] at le
  obtain ⟨t,ht,htq,c,u,hu,hc,htu,hQ⟩ := h _ hq' (le.mp hqp)
  have l := (s.le _ _ ht hq').mpr htq
  rw [π.apply_symm_apply] at l
  exact ⟨π t,s.perm.1 _ ht,l,_,π u,s.perm.1 _ hu,
    action_maps_child (action hZF s.perm) hb hc,(s.le _ _ ht hu).mpr htu,push _ _ _ hQ⟩

theorem subset_forward (hZF : ZFModel E) (s : Symmetry E P r F π)
    {Q T : M → M → M → Prop}
    (push : ∀ p a b, Q p a b → T (π p) (act hZF P F a) (act hZF P F b))
    {p a b : M} (hp : E p P) (ha : IsName E P a) (hb : IsName E P b)
    (h : RawSubsetOf E P r Q p a b) :
    RawSubsetOf E P r T (π p) (act hZF P F a) (act hZF P F b) := by
  intro c u _ hc q hq hqp hqu
  obtain ⟨d,v,hd,rfl,rfl⟩ := ((action hZF s.perm).2 _ ha c u).mp hc
  have hq' := s.back q hq
  have l := s.le _ _ hq' hp
  have hv := (name_child hZF ha hd).2
  have l' := s.le _ _ hq' hv
  rw [π.apply_symm_apply] at l l'
  have h' := raw_forward hZF s push hq' hb
    (h d v hv hd _ hq' (l.mp hqp) (l'.mp hqu))
  rw [π.apply_symm_apply] at h'
  exact h'

/-- Each witness has its own actual domain. Its image may need a different
closed domain. The action graph only needs to cover the original family. -/
theorem transport_witness (hZF : ZFModel E) (s : Symmetry E P r F π)
    {D R : M} (hd : ClosedNames E P D) (hr : IsPostfixed E P D r R) :
    ∃ C S, ClosedNames E P C ∧ IsPostfixed E P C r S ∧
      ∀ p a b, TripleRel E S p a b ↔
        ∃ q x y, TripleRel E R q x y ∧ p = π q ∧
          a = act hZF P F x ∧ b = act hZF P F y := by
  obtain ⟨H,h⟩ := exists_assignment hZF F hd
  have ran := isRange_fullRange hZF h.2.1
  obtain ⟨C,hsub,hc⟩ := exists_common_closedNames hZF
    (P := P) (A := fullRange hZF h.2.1) (by
      intro y hy
      obtain ⟨x,hx⟩ := (ran y).mp hy
      exact (h.2.2 x y hx).1)
  let S := imageGraph hZF P C R F H
  have he : ∀ x a, Rel E H x a → a = act hZF P F x := by
    intro x a ha
    exact unique hZF ⟨D,H,h,ha⟩ (value_act hZF F ⟨D,functionOn_typed hZF h.2.1 ha,hd⟩)
  have hm : ∀ x, E x D → E (act hZF P F x) C ∧ Rel E H x (act hZF P F x) := by
    intro x hx
    obtain ⟨a,ha⟩ := h.2.1.2.2 x hx
    rw [← he x a ha]
    exact ⟨hsub a ((ran a).mpr ⟨x,ha⟩),ha⟩
  have spec : ∀ p a b, TripleRel E S p a b ↔
      ∃ q x y, TripleRel E R q x y ∧ p = π q ∧
        a = act hZF P F x ∧ b = act hZF P F y := by
    intro p a b
    rw [show S = imageGraph hZF P C R F H from rfl,imageGraph_spec]
    constructor
    · rintro ⟨hp,_,_,q,x,y,ht,hq,hx,hy⟩
      exact ⟨q,x,y,ht,(s.perm.2 q p (triple_typed hZF hr.1 ht).1 hp).mp hq,
        he x a hx,he y b hy⟩
    · rintro ⟨q,x,y,ht,rfl,rfl,rfl⟩
      obtain ⟨hq,hx,hy⟩ := triple_typed hZF hr.1 ht
      have hp := s.perm.1 q hq
      exact ⟨hp,(hm x hx).1,(hm y hy).1,q,x,y,ht,(s.perm.2 q _ hq hp).mpr rfl,
        (hm x hx).2,(hm y hy).2⟩
  refine ⟨C,S,hc,⟨imageGraph_typed hZF P C R F H,?_⟩,spec⟩
  intro p a b _ _ _ ht
  obtain ⟨q,x,y,hq,rfl,rfl,rfl⟩ := (spec p a b).mp ht
  obtain ⟨hp,hx,hy⟩ := triple_typed hZF hr.1 hq
  have push : ∀ t i j, TripleRel E R t i j →
      TripleRel E S (π t) (act hZF P F i) (act hZF P F j) :=
    fun t i j hij => (spec _ _ _).mpr ⟨t,i,j,hij,rfl,rfl,rfl⟩
  have hh := hr.2 q x y hp hx hy hq
  exact ⟨subset_forward hZF s push hp ⟨D,hx,hd⟩ ⟨D,hy,hd⟩ hh.1,
    subset_forward hZF s push hp ⟨D,hy,hd⟩ ⟨D,hx,hd⟩ hh.2⟩

theorem eqv_forward (hZF : ZFModel E) (s : Symmetry E P r F π)
    (p a b : M) (h : Eqv E P r p a b) :
    Eqv E P r (π p) (act hZF P F a) (act hZF P F b) := by
  obtain ⟨D,R,hd,_,_,hr,ht⟩ := h
  obtain ⟨C,S,hc,hs,spec⟩ := transport_witness hZF s hd hr
  exact eqv_of_postfixed hZF hc hs ((spec _ _ _).mpr ⟨p,a,b,ht,rfl,rfl,rfl⟩)

theorem eqv_iff (hZF : ZFModel E) (s : Symmetry E P r F π)
    {a b : M} (ha : IsName E P a) (hb : IsName E P b) (p : M) :
    Eqv E P r (π p) (act hZF P F a) (act hZF P F b) ↔ Eqv E P r p a b := by
  refine ⟨fun h => ?_,eqv_forward hZF s p a b⟩
  have t := s.reverse hZF
  have l := eqv_forward hZF t _ _ _ h
  rw [π.symm_apply_apply,left_inverse hZF s.perm t.perm ha,
    left_inverse hZF s.perm t.perm hb] at l
  exact l

theorem member_iff (hZF : ZFModel E) (s : Symmetry E P r F π)
    {p a b : M} (hp : E p P) (ha : IsName E P a) (hb : IsName E P b) :
    Member E P r (π p) (act hZF P F a) (act hZF P F b) ↔ Member E P r p a b := by
  refine ⟨fun h => ?_,raw_forward hZF s (eqv_forward hZF s) hp hb⟩
  have t := s.reverse hZF
  have l := raw_forward hZF t (eqv_forward hZF t) (s.perm.1 p hp)
    ((action hZF s.perm).1 b hb) h
  rw [π.symm_apply_apply,left_inverse hZF s.perm t.perm ha,
    left_inverse hZF s.perm t.perm hb] at l
  exact l

end Boffa.InternalNameAssignments
