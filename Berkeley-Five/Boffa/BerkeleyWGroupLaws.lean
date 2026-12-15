import Boffa.BerkeleyWGroup

/-! Closure of the coordinate permutations over graph automorphisms. -/
namespace Berkeley.WGroup
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalWellOrdering InternalDisplacement InternalOmega

universe u
variable {M : Type u} {E : M → M → Prop} {hz : ZFModel E}

private theorem compose_bij (hz : ZFModel E) {A f g : M}
    (hf : IsBijection E f A A) (hg : IsBijection E g A A) :
    IsBijection E (compose hz f g A A) A A := by
  refine ⟨injection_compose hz hf.1 hg.1,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hg.2 _ hx
  obtain ⟨z,hz'⟩ := hf.2 _ (rel_typed hz hg.1.1.1.1 hy).1
  exact ⟨z,(rel_compose hz hf.1.1.1.1 hg.1.1.1.1 _ _).mpr ⟨y,hz',hy⟩⟩

theorem Over.comp {I R B C D g h : M} (hc : Over hz I R B C g) (hd : Over hz I R B D h) :
    Over hz I R B (compose hz C D (product hz I (omega hz)) (product hz I (omega hz)))
      (compose hz g h I I) := by
  have r := rel_compose hz hc.1.1.1.1.1.1 hd.1.1.1.1.1.1
  refine ⟨⟨compose_bij hz hc.1.1 hd.1.1,?_,?_⟩,compose_bij hz hc.2.1 hd.2.1,?_⟩
  · intro x y a b hx hy
    obtain ⟨u,xu,ua⟩ := (r _ _).mp hx
    obtain ⟨v,yv,vb⟩ := (r _ _).mp hy
    exact (hd.1.2.1 _ _ _ _ ua vb).trans (hc.1.2.1 _ _ _ _ xu yv)
  · intro x y c hxy
    obtain ⟨u,xu,uy⟩ := (r _ _).mp hxy
    exact (hd.1.2.2 _ _ _ uy).trans (hc.1.2.2 _ _ _ xu)
  · intro u w x i z k huw hu hw
    obtain ⟨v,uv,vw⟩ := (rel_compose hz hc.2.1.1.1.1.1 hd.2.1.1.1.1.1 _ _).mp huw
    obtain ⟨y,_,j,_,e⟩ := (mem_product hz _ _ _).mp (rel_typed hz hc.2.1.1.1.1.1 uv).2
    have hv := (isOrderedPair_iff hz v y j).mpr e
    exact (r _ _).mpr ⟨y,hc.2.2 _ _ _ _ _ _ uv hu hv,hd.2.2 _ _ _ _ _ _ vw hv hw⟩

theorem Over.inv {I R B C g : M} (hc : Over hz I R B C g) :
    Over hz I R B (inverse hz C (product hz I (omega hz)) (product hz I (omega hz)))
      (inverse hz g I I) := by
  have r := rel_inverse hz hc.1.1.1.1.1.1
  refine ⟨⟨inverse_bijection hz hc.1.1,?_,?_⟩,inverse_bijection hz hc.2.1,?_⟩
  · intro x y a b hx hy
    exact (hc.1.2.1 _ _ _ _ ((r _ _).mp hx) ((r _ _).mp hy)).symm
  · intro x y c h
    exact (hc.1.2.2 _ _ _ ((r _ _).mp h)).symm
  · intro u v x i y j h hu hv
    exact (r _ _).mpr (hc.2.2 _ _ _ _ _ _ ((rel_inverse hz hc.2.1.1.1.1.1 _ _).mp h) hv hu)

private theorem diag (hz : ZFModel E) (A : M) :
    ∃ f, IsBijection E f A A ∧ (∀ x, E x A → Rel E f x x) ∧
      ∀ x y, Rel E f x y → x = y := by
  let f := graph hz (.equal 0 1) Fin.elim0 A A
  have fix (x) (h : E x A) : Rel E f x x := (rel_graph hz _ _ _ _ _ _).mpr ⟨h,h,rfl⟩
  have eq (x y) (h : Rel E f x y) : x = y := ((rel_graph hz _ _ _ _ _ _).mp h).2.2
  exact ⟨f,⟨⟨⟨⟨graph_relation hz _ _ _ _,fun _ _ _ h k => (eq _ _ h).symm.trans (eq _ _ k)⟩,
    fun _ h => ⟨_,fix _ h⟩⟩,fun _ _ _ h k => (eq _ _ h).trans (eq _ _ k).symm⟩,
    fun _ h => ⟨_,fix _ h⟩⟩,fix,eq⟩

theorem identity (hz : ZFModel E) (I R B : M) :
    ∃ C g, Over hz I R B C g ∧ ∀ i j, Rel E C i j → i = j := by
  obtain ⟨C,hC,_,he⟩ := diag hz (product hz I (omega hz))
  obtain ⟨g,hg,hf,eg⟩ := diag hz I
  refine ⟨C,g,⟨⟨hg,?_,?_⟩,hC,?_⟩,he⟩
  · intro x y a b h k
    rw [eg _ _ h,eg _ _ k]
  · intro x y c h
    rw [eg _ _ h]
  · intro u v x i y j h hu hv
    obtain rfl := he _ _ h
    have eq := (isOrderedPair_iff hz _ _ _).mp hu
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp
      (eq.symm.trans ((isOrderedPair_iff hz _ _ _).mp hv))
    obtain ⟨a,ha,b,_,e⟩ := (mem_product hz _ _ _).mp (rel_typed hz hC.1.1.1.1 h).1
    exact hf x (((orderedPair_eq_iff hz _ _ _ _).mp (e.symm.trans eq)).1 ▸ ha)

end Berkeley.WGroup
