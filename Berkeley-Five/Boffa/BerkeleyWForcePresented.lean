import Boffa.BerkeleyWForceSupport
import Boffa.BerkeleyLocalDecision
import Boffa.BerkeleyTensor

/-! Each component with a fixed order on the exact support is a ground
tree forcing. Below a condition in that component, the order cannot change. -/
namespace Berkeley.WForce.Diagram
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalFiniteSequences InternalUltrafilterTrees InternalTreePureDecision
  GroundPoset GroundNameMap

universe u
variable {M : Type u} {E : M → M → Prop} {hz : ZFModel E}
  (d : Diagram hz) {D b : M}

theorem presented (hb : d.Supported b)
    (hcomplete : ∀ a, E a d.O → ∀ g, IsFunction E g (omega hz) (d.U a) →
      ∃ x, E x (d.U a) ∧ ∀ i y, Rel E g i y → Subset E x y)
    (h : ∀ a, E a d.O → Tensor.Good hz D (d.K a) (d.U a))
    (test : d.Local b → Domain E D → Prop)
    (hdef : ∀ a, E a d.O → d.Dom a = b →
      ∃ (n : ℕ) (φ : Formula (n+2)) (params : Fin n → M),
        ∀ t T (q : d.Local b), q.val.val = code hz a t T →
          ∀ x : Domain E D, test q x ↔
            Realize E φ (extend (orderedPair hz t T) (extend x.val params))) :
    Support.Presented hz test := by
  classical
  intro q
  obtain ⟨a,u,U,hq,hb'⟩ := q.property
  obtain ⟨ha,hU⟩ := (d.mem_code a u U).mp (hq ▸ q.val.property)
  obtain ⟨n,φ,params,hφ⟩ := hdef a ha hb'
  let point (t T : M) : d.Local b :=
    if ht : d.Tree a t T then
      ⟨⟨_,(d.mem_code a t T).mpr ⟨ha,ht⟩⟩,a,t,T,rfl,hb'⟩
    else q
  have read (t T : M) (ht : d.Tree a t T) : (point t T).val.val = code hz a t T := by
    simp only [point,dif_pos ht]
  have same (r : d.Local b) (t T : M) (ht : d.Tree a t T)
      (hr : r.val.val = code hz a t T) : point t T = r :=
    Subtype.ext (Subtype.ext ((read t T ht).trans hr.symm))
  refine ⟨d.K a,d.U a,d.proper _ ha,hcomplete _ ha,(h _ ha).homogeneous,
    point,⟨u,U,hU,le_of_eq (same q u U hU hq)⟩,?_,?_,n,φ,params,?_⟩
  · intro t T s S ht hs hst
    change d.poset.below (point s S).val.val (point t T).val.val
    rw [read _ _ ht,read _ _ hs,d.below_code,d.ext_self ha hs ht]
    exact hst
  · intro t T ht r hr
    obtain ⟨c,s,S,hc,hb''⟩ := r.property
    obtain ⟨hc',hs⟩ := (d.mem_code c s S).mp (hc ▸ r.val.property)
    change d.poset.below r.val.val (point t T).val.val at hr
    rw [hc,read _ _ ht,d.below_code] at hr
    have eq := hb.unique c c a hc' hc' ha hb'' hb' (d.subRefl c hc') hr.1
    subst c
    exact ⟨s,S,hs,(d.ext_self ha hs ht).mp hr,le_of_eq (same _ _ _ hs hc)⟩
  · intro t T ht
    exact hφ t T (point t T) (read _ _ ht)

end Berkeley.WForce.Diagram
