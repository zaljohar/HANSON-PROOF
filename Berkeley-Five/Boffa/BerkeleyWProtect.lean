import Boffa.BerkeleyWNamesData

/-! First coordinates of finite supports in Lemma 8. A single additional
coordinate makes the support nonempty. The support tuple is the projection
of a ground enumeration, including in nonstandard models. -/
namespace Berkeley.WGroup

open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalFiniteSets InternalFiniteSequences InternalOmega
  InternalDisplacement InternalWellOrdering

variable {M : Type} {E : M → M → Prop}

theorem protect (hz : ZFModel E) {I b : M} (hne : ∃ i, E i I) (hs : Small hz I b) :
    ∃ s c, Small hz I s ∧ (∃ i, E i s) ∧ Subset E b s ∧ IsFiniteSequence E c I ∧
      ∀ g, (∀ n x, Rel E c n x → Rel E g x x) →
        ∀ x i, E (orderedPair hz x i) s → Rel E g x x := by
  obtain ⟨a,ha⟩ := hne
  let p := orderedPair hz a (empty hz)
  have hp : E p (product hz I (omega hz)) :=
    (mem_product hz _ _ _).mpr ⟨a,ha,_,empty_mem_omega hz,rfl⟩
  have hsingle : Small hz I (singleton hz p) :=
    ⟨of_finite hz (InternalGraphNeighborhoods.finite_singleton hz p),
      fun x hx => ((mem_singleton hz x p).mp hx).symm ▸ hp⟩
  let s := binaryUnion hz b (singleton hz p)
  have h : Small hz I s := Small.union hz hs hsingle
  have hne' : E p s := (mem_binaryUnion hz _ _ _).mpr
    (Or.inr ((mem_singleton hz _ _).mpr rfl))
  have hb : Subset E b s := fun x hx => (mem_binaryUnion hz _ _ _).mpr (Or.inl hx)
  obtain ⟨n,f,hn,hf,hr⟩ := h.1
  let φ : Formula 2 := (orderedPairAt 1 2 0).exists_
  let π := graph hz φ Fin.elim0 s I
  have spec (u x : M) : Realize E φ (extend u (extend x Fin.elim0)) ↔
      ∃ i, u = orderedPair hz x i := by
    simp only [φ,realize_exists,realize_orderedPairAt,isOrderedPair_iff hz]
    rfl
  have hπ : IsFunction E π s I := by
    apply graph_function hz
    · intro u x y _ _ _ hx hy
      obtain ⟨i,hi⟩ := (spec u x).mp hx
      obtain ⟨j,hj⟩ := (spec u y).mp hy
      exact ((orderedPair_eq_iff hz _ _ _ _).mp (hi.symm.trans hj)).1
    · intro u hu
      obtain ⟨x,hx,i,_,rfl⟩ := (mem_product hz _ _ _).mp (h.2 u hu)
      exact ⟨x,hx,(spec _ _).mpr ⟨i,rfl⟩⟩
  refine ⟨s,compose hz f π n I,h,⟨p,hne'⟩,hb,
    (finiteSequence_iff hz _ _).mpr ⟨n,hn,function_compose hz hf hπ⟩,?_⟩
  intro g hfix x i hx
  obtain ⟨k,hk⟩ := (hr _).mp hx
  obtain ⟨y,hy,j,_,he⟩ := (mem_product hz _ _ _).mp (h.2 _ hx)
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp he
  exact hfix k x ((rel_compose hz hf.1.1 hπ.1.1 _ _).mpr
    ⟨_,hk,(rel_graph hz _ _ _ _ _ _).mpr ⟨hx,hy,(spec _ _).mpr ⟨i,rfl⟩⟩⟩)

theorem trivialAut (hz : ZFModel E) (I R T : M) :
    ∃ g, Automorphism E I R T g ∧ (∀ x, E x I → Rel E g x x) ∧
      ∀ x, WNames.Shape hz I x → WCode.Moves hz g x x := by
  let g := graph hz (.equal 0 1) Fin.elim0 I I
  have fix (x : M) (hx : E x I) : Rel E g x x :=
    (rel_graph hz _ _ _ _ _ _).mpr ⟨hx,hx,rfl⟩
  have eq {x y : M} (h : Rel E g x y) : x = y :=
    ((rel_graph hz _ _ _ _ _ _).mp h).2.2
  have surj (x : M) (hx : E x I) : ∃ y, Rel E g y x := ⟨x,fix x hx⟩
  have bij : IsBijection E g I I :=
    ⟨⟨⟨⟨graph_relation hz _ _ _ _,fun _ _ _ h h' => (eq h).symm.trans (eq h')⟩,
      fun x hx => ⟨x,fix x hx⟩⟩,fun _ _ _ h h' => (eq h).trans (eq h').symm⟩,surj⟩
  refine ⟨g,⟨bij,?_,?_⟩,fix,?_⟩
  · intro x y a d hx hy
    rw [eq hx,eq hy]
  · intro x y c hx
    rw [eq hx]
  · rintro _ ⟨B,a,rfl,n,_,ha⟩
    refine ⟨B,a,a,rfl,rfl,?_⟩
    intro i y
    exact ⟨fun h => ⟨y,h,fix y (rel_typed hz ha.1.1 h).2⟩,
      fun ⟨_,hx,hy⟩ => (eq hy) ▸ hx⟩

end Berkeley.WGroup
