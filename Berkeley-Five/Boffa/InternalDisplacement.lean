import Boffa.InternalFiberSwap

namespace Boffa.InternalDisplacement
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalFreshRows InternalTripleForcing InternalRelationOperations
  InternalWellOrdering InternalRankReservoir InternalFullNameDecisions
  InternalFiniteSequences InternalManuscriptAction InternalFiberSwap InternalFreshLabels
  InternalSupportComparison InternalTupleTransport

universe u
variable {M : Type u} {E : M → M → Prop}

/-- All automorphisms quantified here are actual relations in the ground
model. No group of external permutations is substituted. -/
def Automorphism (E : M → M → Prop) (I R B g : M) : Prop :=
  IsBijection E g I I ∧
    (∀ x y a d, Rel E g x a → Rel E g y d → (Rel E R a d ↔ Rel E R x y)) ∧
    (∀ x y c, Rel E g x y → (Rel E B y c ↔ Rel E B x c))

theorem read_map (hZF : ZFModel E) {I g : M} (hg : IsBijection E g I I) :
    ∃ f : M → M, (∀ x, E x I → Rel E g x (f x)) ∧
      ∀ x y, Rel E g x y → f x = y := by
  classical
  let f := fun x => if hx : E x I then Classical.choose (hg.1.1.2 x hx) else x
  have hr : ∀ x, E x I → Rel E g x (f x) := by
    intro x hx
    rw [show f x = _ from dif_pos hx]
    exact Classical.choose_spec (hg.1.1.2 x hx)
  exact ⟨f,hr,fun x y hy => hg.1.1.1.2 x _ y (hr x (rel_typed hZF hg.1.1.1.1 hy).1) hy⟩

variable (hZF : ZFModel E) (hAC : Choice E) {I R B g b : M}
local notation "K" => kappa hZF hAC

theorem displace (p : Condition hZF hAC I) (hg : Automorphism E I R B g)
    (hb : IsFiniteSequence E b (product hZF I K))
    (fix : ∀ a x i, Rel E b a (orderedPair hZF x i) → Rel E g x x) :
    ∃ C F, ∃ π : M ≃ M, ∃ f : M → M,
      Lift hZF hAC I C F π ∧ GraphMotion hZF hAC I C R B f ∧
      FixesKeys hZF hAC C b ∧
      (∀ x y e d, Rel E C x y → Rel E p.val x e → Rel E p.val y d → x = y) ∧
      (∀ x, E x I → Rel E g x (f x)) ∧ (∀ x y, Rel E g x y → f x = y) := by
  obtain ⟨S,T,H,hs,ht,hi,hp,hb'⟩ := fresh_labels hZF hAC I p hb
  have h : Partners E K H S := by
    refine ⟨hs,hi.1.2,?_,hi.1.1.2,hi.2⟩
    intro i j hij
    have hh := rel_typed hZF hi.1.1.1 hij
    exact ⟨hh.1,(ht j).mp hh.2⟩
  obtain ⟨C,hc,pre,push⟩ := coordinates_bijection h hZF hg.1 b
  obtain ⟨F,π,l⟩ := InternalManuscriptAction.exists_lift hZF hAC I hc
  obtain ⟨f,hf,he⟩ := read_map hZF hg.1
  refine ⟨C,F,π,f,l,⟨?_,?_,?_,?_,?_⟩,?_,?_,hf,he⟩
  · exact fun x hx => (rel_typed hZF hg.1.1.1.1.1 (hf x hx)).2
  · intro y hy
    obtain ⟨x,hx⟩ := hg.1.2 y hy
    exact ⟨x,(rel_typed hZF hg.1.1.1.1.1 hx).1,he x y hx⟩
  · intro x hx
    constructor
    · intro i hi
      obtain ⟨j,hj,hij⟩ := swap_total h b x hi
      exact ⟨j,hj,fun ξ hξ => push x _ i j ξ (hf x hx) hi hj hξ hij⟩
    · intro j hj
      obtain ⟨i,hi,hji⟩ := swap_total h b x hj
      exact ⟨i,hi,fun ξ hξ => push x _ i j ξ (hf x hx) hi hj hξ (swap_symm hji)⟩
  · exact fun x y hx hy => hg.2.1 x y _ _ (hf x hx) (hf y hy)
  · exact fun x c hx => hg.2.2 x _ c (hf x hx)
  · intro a x i ha ξ hξ
    have his := hb' a x i ha
    exact push x x i i ξ (fix a x i ha) (hs i his) (hs i his) hξ
      (fixed h his ⟨a,_,ha,(isOrderedPair_iff hZF _ _ _).mpr rfl⟩)
  · intro u v e d huv hu hv
    obtain ⟨x,y,i,j,ξ,rfl,rfl,hxy,hsw⟩ := pre u v huv
    obtain ⟨⟨a,w,ha,hw⟩,rfl⟩ := overlap h (hp x i ξ e hu) (hp y j ξ d hv) hsw
    rw [(isOrderedPair_iff hZF _ _ _).mp hw] at ha
    have ex := hg.1.1.1.1.2 x x y (fix a x i ha) hxy
    rw [ex]

end Boffa.InternalDisplacement
