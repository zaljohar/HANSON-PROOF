import Boffa.InternalTermWellOrder
import Boffa.InternalHierarchySatisfaction
import Boffa.InternalChoice

/-! ZF proves Choice when every set belongs to the empty-seed
constructible hierarchy. Apply this inside that hierarchy. -/
namespace Boffa.InternalConstructibleChoice

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOrdinals InternalOmega InternalFiniteSequences InternalRelationOperations
  InternalUnboundedFunctions InternalWellOrders InternalChoice InternalCollection
  InternalConstructibleClass InternalHierarchyZF InternalTransitiveClosure
  InternalTermEvaluation InternalTermRepresentability InternalTermClosure
  InternalTermWellOrder

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

def TermWitness (E : M → M → Prop) (A B d x : M) : Prop :=
  ∃ p n i, IsOrderedPair E d p i ∧ NodeValue E A B p n i x

def witnessFormula : Formula 4 :=
  ((orderedPairAt 3 2 0).and (nodeValueAt 5 6 2 1 0 4)).exists_.exists_.exists_

@[simp] theorem realize_witnessFormula (v : Fin 4 → M) :
    Realize E witnessFormula v ↔ TermWitness E (v 2) (v 3) (v 0) (v 1) := by
  simp only [witnessFormula,realize_exists,realize_and,realize_orderedPairAt,realize_nodeValueAt,TermWitness]
  rfl

include hz in
theorem witness_unique {A B d x y : M} (hx : TermWitness E A B d x) (hy : TermWitness E A B d y) :
    x = y := by
  obtain ⟨p,n,i,hp,f,hf,hix⟩ := hx
  obtain ⟨q,m,j,hq,g,hg,hjy⟩ := hy
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz p i q j).mp
    (((isOrderedPair_iff hz _ _ _).mp hp).symm.trans ((isOrderedPair_iff hz _ _ _).mp hq))
  obtain rfl := domain_unique hz (functionOn_domain hz hf.1.2.1) (functionOn_domain hz hg.1.2.1)
  have e := evaluation_unique hz hf hg
  exact hg.2.2.1.2.1 i x y (e ▸ hix) hjy

theorem wellOrder_of_constructible (X : M) (hX : ∀ x, E x X → InHierarchy E (empty hz) x) :
    ∃ r, IsWellOrder E r X := by
  let A := empty hz
  let B := singleton hz A
  have hbase : Subset E (transitiveClosure hz (singleton hz A)) B :=
    (InitialEmbedding.empty_base_eq hz).symm ▸ (fun _ h => h : Subset E B B)
  let φ : Formula 4 := witnessFormula.rename (fun i => Fin.cases 1 (Fin.cases 0 (Fin.cases 2 (fun _ => 3))) i)
  have spec x d : Realize E φ (extend x (extend d (params2 A B))) ↔ TermWitness E A B d x := by
    rw [show φ = _ from rfl,realize_rename,realize_witnessFormula]
    rfl
  have cover x (hx : E x X) : ∃ d, Realize E φ (extend x (extend d (params2 A B))) := by
    obtain ⟨p,n,i,hi⟩ := hasTerm_of_inHierarchy hz A B hbase (hX x hx)
    exact ⟨orderedPair hz p i,(spec x _).mpr ⟨p,n,i,(isOrderedPair_iff hz _ _ _).mpr rfl,hi⟩⟩
  obtain ⟨D,hD⟩ := collection hz φ (params2 A B) X cover
  let T := transitiveClosure hz D
  have hT := transitiveClosure_transitive hz D
  obtain ⟨δ,hδ,hδ₀,hδT⟩ := exists_ordinal_bound hz T
  let P := product hz (finiteSequences hz (alphabet hz δ)) (omega hz)
  obtain ⟨r,hr⟩ := alphabet_wellOrder hz hδ
  have hrP := InternalLexProducts.wellOrder hz (InternalFiniteSequenceWellOrder.wellOrder hz hr)
    (member_wellOrder hz (omega_isOrdinal hz))
  let f := graph hz witnessFormula (params2 A B) P X
  have hf d x : Rel E f d x ↔ E d P ∧ E x X ∧ TermWitness E A B d x := by
    rw [show f = _ from rfl,rel_graph hz,realize_witnessFormula]
    rfl
  have single : IsPartialFunction E f P X :=
    ⟨graph_relation hz witnessFormula (params2 A B) P X,fun d x y hx hy =>
      witness_unique hz ((hf d x).mp hx).2.2 ((hf d y).mp hy).2.2⟩
  have surj x (hx : E x X) : ∃ d, Rel E f d x := by
    obtain ⟨d,hd,hw⟩ := hD x hx
    obtain ⟨p,n,i,hpi,g,hg,hix⟩ := (spec x d).mp hw
    have hdT := subset_transitiveClosure hz D d hd
    have hpT := (pair_mem_left_right hz hT hdT hpi).1
    have hp := program_bounded hz hT hpT hδ₀ hδT hg.1
    have hi := functionOn_typed hz hg.2.2.1 hix
    have hiw := omega_transitive hz n ((mem_omega hz n).mpr hg.1.1) i hi
    have hdP : E d P := (mem_product hz d _ _).mpr
      ⟨p,(mem_finiteSequences hz _ _).mpr hp,i,hiw,(isOrderedPair_iff hz _ _ _).mp hpi⟩
    exact ⟨d,(hf d x).mpr ⟨hdP,hx,(spec x d).mp hw⟩⟩
  exact ⟨_,InternalWellOrderImage.wellOrder hz hrP single surj⟩

def picksLeastFormula : Formula 3 :=
  (Formula.member 1 0).and ((Formula.member 0 1).implies (relAt 3 0 2).neg).all

@[simp] theorem realize_picksLeastFormula (v : Fin 3 → M) :
    Realize E picksLeastFormula v ↔ E (v 1) (v 0) ∧
      ∀ y, E y (v 0) → ¬ Rel E (v 2) y (v 1) := by
  simp only [picksLeastFormula,realize_and,Realize,realize_neg,realize_relAt]
  rfl

include hz in
theorem choice_of_wellOrderable (h : ∀ A : M, ∃ r, IsWellOrder E r A) : Choice E := by
  intro C hC
  let U := union hz C
  obtain ⟨r,hr⟩ := h U
  let f := graph hz picksLeastFormula (fun _ => r) C U
  have fs s x : Rel E f s x ↔ E s C ∧ E x U ∧ E x s ∧ ∀ y, E y s → ¬ Rel E r y x := by
    rw [show f = _ from rfl,rel_graph hz,realize_picksLeastFormula]
    rfl
  have sub s (hs : E s C) : Subset E s U :=
    fun x hx => (mem_union hz x C).mpr ⟨s,hs,hx⟩
  refine ⟨f,?_,?_,?_⟩
  · intro s x y hx hy
    obtain ⟨_,hxU,hxs,hxmin⟩ := (fs s x).mp hx
    obtain ⟨_,hyU,hys,hymin⟩ := (fs s y).mp hy
    rcases hr.2.2.1 x y hxU hyU with h | e | h
    · exact (hymin x hxs h).elim
    · exact e
    · exact (hxmin y hys h).elim
  · intro z hz'
    obtain ⟨s,hs,x,_,hzp⟩ := graph_relation hz picksLeastFormula (fun _ => r) C U z hz'
    exact ⟨s,hs,x,((fs s x).mp ⟨z,hzp,hz'⟩).2.2.1,hzp⟩
  · intro s hs
    obtain ⟨x,hx,hmin⟩ := hr.2.2.2 s (sub s hs) (hC s hs)
    exact ⟨x,(fs s x).mpr ⟨hs,sub s hs x hx,hx,hmin⟩⟩

theorem inner_choice : Choice (innerMem E (empty hz)) :=
  choice_of_wellOrderable (zfModel hz (empty hz)) (fun X =>
    wellOrder_of_constructible (zfModel hz (empty hz)) X
      (fun x _ => inner_empty_constructible hz x))

end Boffa.InternalConstructibleChoice
