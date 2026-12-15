import Boffa.InternalUsedLabels
import Boffa.InternalSupportComparison

namespace Boffa.InternalFiberSwap
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalFreshRows InternalTripleForcing InternalRelationOperations
  InternalWellOrdering InternalRankReservoir InternalFullNameDecisions
  InternalFiniteSequences InternalManuscriptAction

universe u
variable {M : Type u} {E : M → M → Prop} {K H b x i j k : M}

/-- The selected injection connects disjoint sets. Delete the edge at each
protected key before exchanging the endpoints. -/
def Protected (E : M → M → Prop) (b x i : M) : Prop :=
  ∃ a w, Rel E b a w ∧ IsOrderedPair E w x i

def Edge (E : M → M → Prop) (H b x i j : M) : Prop :=
  Rel E H i j ∧ ¬ Protected E b x i

def Link (E : M → M → Prop) (H b x i j : M) : Prop :=
  Edge E H b x i j ∨ Edge E H b x j i

def Swap (E : M → M → Prop) (H b x i j : M) : Prop :=
  Link E H b x i j ∨ (i = j ∧ ¬ ∃ k, Link E H b x i k)

def protectedAt {n : ℕ} (b x i : Fin n) : Formula n :=
  ((relAt b.succ.succ 1 0).and (orderedPairAt 0 x.succ.succ i.succ.succ)).exists_.exists_

def linkAt {n : ℕ} (H b x i j : Fin n) : Formula n :=
  ((relAt H i j).and (protectedAt b x i).neg).or
    ((relAt H j i).and (protectedAt b x j).neg)

def swapAt {n : ℕ} (H b x i j : Fin n) : Formula n :=
  (linkAt H b x i j).or ((Formula.equal i j).and
    (linkAt H.succ b.succ x.succ i.succ 0).exists_.neg)

theorem swap_spec {n : ℕ} (u v a c d : Fin n) (w : Fin n → M) :
    Realize E (swapAt u v a c d) w ↔ Swap E (w u) (w v) (w a) (w c) (w d) := by
  simp only [swapAt,linkAt,protectedAt,realize_or,realize_and,realize_neg,realize_exists,
    realize_relAt,realize_orderedPairAt,Realize]
  rfl

structure Partners (E : M → M → Prop) (K H S : M) : Prop where
  sub : Subset E S K
  total : ∀ i, E i S → ∃ j, Rel E H i j
  bounds : ∀ i j, Rel E H i j → E i S ∧ E j K ∧ ¬ E j S
  fn : IsFunctional E H
  inj : ∀ i j k, Rel E H i k → Rel E H j k → i = j

variable {S : M} (h : Partners E K H S)
include h

theorem link_unique (a : Link E H b x i j) (c : Link E H b x i k) : j = k := by
  rcases a with ⟨a,_⟩|⟨a,_⟩ <;> rcases c with ⟨c,_⟩|⟨c,_⟩
  · exact h.fn i j k a c
  · exact ((h.bounds _ _ c).2.2 (h.bounds _ _ a).1).elim
  · exact ((h.bounds _ _ a).2.2 (h.bounds _ _ c).1).elim
  · exact h.inj j k i a c

theorem swap_unique (a : Swap E H b x i j) (c : Swap E H b x i k) : j = k := by
  rcases a with a|⟨rfl,a⟩ <;> rcases c with c|⟨rfl,c⟩
  · exact link_unique h a c
  · exact (c ⟨_,a⟩).elim
  · exact (a ⟨_,c⟩).elim
  · rfl

theorem swap_total (b x : M) (hi : E i K) : ∃ j, E j K ∧ Swap E H b x i j := by
  by_cases he : ∃ j, Link E H b x i j
  · obtain ⟨j,hj⟩ := he
    refine ⟨j,?_,Or.inl hj⟩
    exact hj.elim (fun a => (h.bounds _ _ a.1).2.1) (fun a => h.sub j (h.bounds _ _ a.1).1)
  · exact ⟨i,hi,Or.inr ⟨rfl,he⟩⟩

theorem fixed (hi : E i S) (hp : Protected E b x i) : Swap E H b x i i := by
  refine Or.inr ⟨rfl,?_⟩
  rintro ⟨j,hj⟩
  exact hj.elim (fun e => e.2 hp) (fun e => (h.bounds _ _ e.1).2.2 hi)

theorem overlap (hi : E i S) (hj : E j S) (a : Swap E H b x i j) :
    Protected E b x i ∧ i = j := by
  by_cases hp : Protected E b x i
  · exact ⟨hp,swap_unique h (fixed h hi hp) a⟩
  obtain ⟨k,hk⟩ := h.total _ hi
  have he := swap_unique h a (show Swap E H b x i k from Or.inl (Or.inl ⟨hk,hp⟩))
  exact ((h.bounds _ _ hk).2.2 (he ▸ hj)).elim

omit h in
theorem swap_symm (a : Swap E H b x i j) : Swap E H b x j i := by
  rcases a with a|⟨rfl,a⟩
  · exact Or.inl a.symm
  · exact Or.inr ⟨rfl,a⟩

-- [u,v,g,H,b] under [ξ,j,i,y,x].
def coordFormula : Formula 5 :=
  ((coordinateAt 5 4 2 0).and ((coordinateAt 6 3 1 0).and
    ((relAt 7 4 3).and (swapAt 8 9 4 2 1)))).exists_.exists_.exists_.exists_.exists_

omit h in
theorem coord_spec (hZF : ZFModel E) (u v g H b : M) :
    Realize E coordFormula (extend u (extend v (extend g (params2 H b)))) ↔
      ∃ x y i j ξ, u = triple hZF x i ξ ∧ v = triple hZF y j ξ ∧
        Rel E g x y ∧ Swap E H b x i j := by
  simp only [coordFormula,realize_exists,realize_and,realize_coordinateAt,
    isCoordinate_iff hZF,realize_relAt,swap_spec]
  rfl

variable (hZF : ZFModel E) {I g : M} (hg : IsBijection E g I I)
include hg

theorem coordinates_bijection (b : M) :
    ∃ C, IsBijection E C (coordinates hZF I K) (coordinates hZF I K) ∧
      (∀ u v, Rel E C u v → ∃ x y i j ξ, u = triple hZF x i ξ ∧
        v = triple hZF y j ξ ∧ Rel E g x y ∧ Swap E H b x i j) ∧
      ∀ x y i j ξ, Rel E g x y → E i K → E j K → E ξ K → Swap E H b x i j →
        Rel E C (triple hZF x i ξ) (triple hZF y j ξ) := by
  let A := coordinates hZF I K
  let v := extend g (params2 H b)
  let C := graph hZF coordFormula v A A
  have hs : ∀ u w, Rel E C u w ↔ E u A ∧ E w A ∧
      ∃ x y i j ξ, u = triple hZF x i ξ ∧ w = triple hZF y j ξ ∧
        Rel E g x y ∧ Swap E H b x i j := by
    intro u w
    rw [show C = graph hZF coordFormula v A A from rfl,rel_graph,coord_spec hZF]
  have push : ∀ x y i j ξ, Rel E g x y → E i K → E j K → E ξ K → Swap E H b x i j →
      Rel E C (triple hZF x i ξ) (triple hZF y j ξ) := by
    intro x y i j ξ he hi hj hξ hh
    obtain ⟨hx,hy⟩ := rel_typed hZF hg.1.1.1.1 he
    exact (hs _ _).mpr ⟨triple_mem_coordinates hZF hx hi hξ,
      triple_mem_coordinates hZF hy hj hξ,x,y,i,j,ξ,rfl,rfl,he,hh⟩
  refine ⟨C,⟨⟨⟨⟨graph_relation hZF coordFormula v A A,?_⟩,?_⟩,?_⟩,?_⟩,
    fun u w hw => ((hs u w).mp hw).2.2,push⟩
  · intro u w z hw hz
    obtain ⟨_,_,x,y,i,j,ξ,rfl,rfl,hxy,hij⟩ := (hs u w).mp hw
    obtain ⟨_,_,a,c,d,e,η,he,rfl,hac,hde⟩ := (hs _ _).mp hz
    obtain ⟨rfl,rfl,rfl⟩ := (triple_eq_iff hZF _ _ _ _ _ _).mp he
    rw [hg.1.1.1.2 _ _ _ hxy hac,swap_unique h hij hde]
  · intro u hu
    obtain ⟨x,hx,i,hi,ξ,hξ,rfl⟩ := (mem_coordinates hZF u I K).mp hu
    obtain ⟨y,hy⟩ := hg.1.1.2 x hx
    obtain ⟨j,hj,he⟩ := swap_total h b x hi
    exact ⟨_,push x y i j ξ hy hi hj hξ he⟩
  · intro u w z hu hw
    obtain ⟨_,_,x,y,i,j,ξ,rfl,rfl,hxy,hij⟩ := (hs u z).mp hu
    obtain ⟨_,_,a,c,d,e,η,rfl,he,hac,hde⟩ := (hs _ _).mp hw
    obtain ⟨rfl,rfl,rfl⟩ := (triple_eq_iff hZF _ _ _ _ _ _).mp he
    have ex := hg.1.2 _ _ _ hxy hac
    subst a
    rw [swap_unique h (swap_symm hij) (swap_symm hde)]
  · intro w hw
    obtain ⟨y,hy,j,hj,ξ,hξ,rfl⟩ := (mem_coordinates hZF w I K).mp hw
    obtain ⟨x,hx⟩ := hg.2 y hy
    obtain ⟨i,hi,he⟩ := swap_total h b x hj
    exact ⟨_,push x y i j ξ hx hi hj hξ (swap_symm he)⟩

end Boffa.InternalFiberSwap
