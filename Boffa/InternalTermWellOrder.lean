import Boffa.InternalFiniteSequenceWellOrder
import Boffa.InternalTermClosure

/-! Ground well-orders on bounded instruction-program witnesses for a
constructible class with the empty seed. -/
namespace Boffa.InternalTermWellOrder

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOrdinals InternalOmega InternalFiniteSequences InternalRelationOperations
  InternalWellOrders InternalFormulaCodes InternalConstructibleClass
  InternalTransitiveClosure InternalTermInstructions InternalTermEvaluation InternalUnboundedFunctions

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

noncomputable def memberOrder (A : M) : M :=
  graph hz (.member 0 1) Fin.elim0 A A

theorem memberOrder_spec (A x y : M) :
    Rel E (memberOrder hz A) x y ↔ E x A ∧ E y A ∧ E x y := by
  rw [memberOrder,rel_graph hz]
  rfl

theorem member_wellOrder {A : M} (hA : IsOrdinal E A) :
    IsWellOrder E (memberOrder hz A) A := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun x _ h => not_mem_self hz x ((memberOrder_spec hz _ _ _).mp h).2.2
  · intro x y z hx hy hz' hxy hyz
    exact (memberOrder_spec hz _ _ _).mpr ⟨hx,hz',hA.2.1 z hz' y
      ((memberOrder_spec hz _ _ _).mp hyz).2.2 x ((memberOrder_spec hz _ _ _).mp hxy).2.2⟩
  · intro x y hx hy
    rcases hA.2.2 x hx y hy with h | h | h
    · exact Or.inl ((memberOrder_spec hz _ _ _).mpr ⟨hx,hy,h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((memberOrder_spec hz _ _ _).mpr ⟨hy,hx,h⟩))
  · intro S hS he
    obtain ⟨x,⟨hx,hmin⟩,_⟩ := least_in_subset hz hA hS he
    exact ⟨x,hx,fun y hy h => hmin y hy ((memberOrder_spec hz _ _ _).mp h).2.2⟩

/-- Add the empty set as a new first element. -/
theorem wellOrder_adjoin_empty {r B : M} (hr : IsWellOrder E r B)
    (h₀ : ¬ E (empty hz) B) :
    ∃ s, IsWellOrder E s (binaryUnion hz (singleton hz (empty hz)) B) := by
  classical
  let D := binaryUnion hz (singleton hz (empty hz)) B
  let ψ : Formula 5 := ((Formula.equal 0 2).and (.member 1 3)).or
    ((Formula.member 0 3).and ((Formula.member 1 3).and (relAt 4 0 1)))
  let t := graph hz ψ (extend (empty hz) (extend B (extend r Fin.elim0))) D D
  have memD a : E a D ↔ a = empty hz ∨ E a B := by
    change E a (binaryUnion hz (singleton hz (empty hz)) B) ↔ _
    rw [mem_binaryUnion hz,mem_singleton hz]
  have ht a b : Rel E t a b ↔ (a = empty hz ∧ E b B) ∨ (E a B ∧ E b B ∧ Rel E r a b) := by
    rw [show t = _ from rfl,rel_graph hz]
    simp only [ψ,realize_and,realize_or,Realize,realize_relAt]
    refine ⟨fun h => h.2.2,fun h => ?_⟩
    rcases h with h | h
    · exact ⟨(memD a).mpr (Or.inl h.1),(memD b).mpr (Or.inr h.2),Or.inl h⟩
    · exact ⟨(memD a).mpr (Or.inr h.1),(memD b).mpr (Or.inr h.2.1),Or.inr h⟩
  refine ⟨t,?_,?_,?_,?_⟩
  · intro a _ h
    rcases (ht a a).mp h with ⟨rfl,ha⟩ | ⟨ha,_,h⟩
    · exact h₀ ha
    · exact hr.1 a ha h
  · intro a b c _ _ _ hab hbc
    apply (ht a c).mpr
    rcases (ht a b).mp hab with ⟨ha,hb⟩ | ⟨ha,hb,hab⟩ <;>
      rcases (ht b c).mp hbc with ⟨rfl,hc⟩ | ⟨_,hc,hbc⟩
    · exact (h₀ hb).elim
    · exact Or.inl ⟨ha,hc⟩
    · exact (h₀ hb).elim
    · exact Or.inr ⟨ha,hc,hr.2.1 a b c ha hb hc hab hbc⟩
  · intro a b ha hb
    rcases (memD a).mp ha with rfl | ha <;> rcases (memD b).mp hb with rfl | hb
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ((ht _ _).mpr (Or.inl ⟨rfl,hb⟩))
    · exact Or.inr (Or.inr ((ht _ _).mpr (Or.inl ⟨rfl,ha⟩)))
    · rcases hr.2.2.1 a b ha hb with h | h | h
      · exact Or.inl ((ht _ _).mpr (Or.inr ⟨ha,hb,h⟩))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ((ht _ _).mpr (Or.inr ⟨hb,ha,h⟩)))
  · intro S hS hne
    by_cases h : E (empty hz) S
    · exact ⟨empty hz,h,fun y _ hy =>
        ((ht y _).mp hy).elim (fun h => h₀ h.2) (fun h => h₀ h.2.1)⟩
    · have sub a (ha : E a S) : E a B :=
        ((memD a).mp (hS a ha)).resolve_left (fun e => h (e ▸ ha))
      obtain ⟨x,hx,hmin⟩ := hr.2.2.2 S sub hne
      exact ⟨x,hx,fun y hy hl => ((ht y x).mp hl).elim
        (fun h' => h (h'.1 ▸ hy)) (fun h' => hmin y hy h'.2.2)⟩

theorem codes_wellOrder : ∃ r, IsWellOrder E r (codes hz) := by
  let w := omega hz
  let r := memberOrder hz w
  have h := member_wellOrder hz (omega_isOrdinal hz)
  have h2 := InternalLexProducts.wellOrder hz h h
  have h3 := InternalLexProducts.wellOrder hz h h2
  have ht := InternalFiniteSequenceWellOrder.wellOrder hz h3
  exact ⟨_,wellOrder_subset ht (codes_subset_finiteSequences hz)⟩

include hz in
theorem pair_mem_left_right {T p x y : M} (hT : Transitive E T)
    (hp : E p T) (hxy : IsOrderedPair E p x y) : E x T ∧ E y T := by
  have h := (isOrderedPair_iff hz _ _ _).mp hxy
  have hp' : E (pair hz x y) p := h.symm ▸ ((mem_orderedPair hz _ _ _).mpr (Or.inr rfl))
  have hpT := hT p hp _ hp'
  exact ⟨hT _ hpT _ ((mem_pair hz _ _ _).mpr (Or.inl rfl)),
    hT _ hpT _ ((mem_pair hz _ _ _).mpr (Or.inr rfl))⟩

theorem exists_ordinal_bound (T : M) :
    ∃ δ, IsOrdinal E δ ∧ E (empty hz) δ ∧ ∀ a, E a T → IsOrdinal E a → E a δ := by
  obtain ⟨O,hO⟩ := hz.separation 0 ordinalFormula Fin.elim0 T
  have ord a : E a O ↔ E a T ∧ IsOrdinal E a := by rw [hO,realize_ordinalFormula]; rfl
  let U := union hz O
  have hU : IsOrdinal E U := isOrdinal_union hz (fun a h => ((ord a).mp h).2)
  refine ⟨succ hz U,isOrdinal_succ hz hU,InternalSequenceCons.empty_mem_succ hz hU,fun a ha hao => ?_⟩
  have hsub : Subset E a U := fun x hx => (mem_union hz x O).mpr ⟨a,(ord a).mpr ⟨ha,hao⟩,hx⟩
  exact (mem_succ hz a U).mpr ((ordinal_subset_initial hz hao hU hsub).symm)

noncomputable def argumentSet : M :=
  binaryUnion hz (singleton hz (empty hz)) (product hz (codes hz) (finiteSequences hz (omega hz)))

noncomputable def alphabet (δ : M) : M :=
  product hz (omega hz) (product hz δ (argumentSet hz))

theorem alphabet_wellOrder {δ : M} (hδ : IsOrdinal E δ) :
    ∃ r, IsWellOrder E r (alphabet hz δ) := by
  obtain ⟨r,hr⟩ := codes_wellOrder hz
  have hw := member_wellOrder hz (omega_isOrdinal hz)
  have hs := InternalFiniteSequenceWellOrder.wellOrder hz hw
  have harg := InternalLexProducts.wellOrder hz hr hs
  have hne : ¬ E (empty hz) (product hz (codes hz) (finiteSequences hz (omega hz))) := by
    intro h
    obtain ⟨a,_,b,_,e⟩ := (mem_product hz _ _ _).mp h
    exact mem_empty hz (pair hz a b) (e.symm ▸ ((mem_orderedPair hz _ _ _).mpr (Or.inr rfl)))
  obtain ⟨s,hs⟩ := wellOrder_adjoin_empty hz harg hne
  exact ⟨_,InternalLexProducts.wellOrder hz hw
    (InternalLexProducts.wellOrder hz (member_wellOrder hz hδ) hs)⟩

theorem program_bounded {n p T δ : M} (hT : Transitive E T) (hpT : E p T)
    (hδ₀ : E (empty hz) δ) (hδ : ∀ a, E a T → IsOrdinal E a → E a δ)
    (hp : IsProgram E (singleton hz (empty hz)) p n) :
    IsFiniteSequence E p (alphabet hz δ) := by
  refine ⟨n,hp.1,⟨⟨?_,hp.2.1.2.1⟩,hp.2.1.2.2⟩⟩
  intro z hz'
  obtain ⟨i,_,inst,hi⟩ := hp.2.1.1 z hz'
  have hrel : Rel E p i inst := ⟨z,hi,hz'⟩
  have hiN := functionOn_typed hz hp.2.1 hrel
  refine ⟨i,hiN,inst,?_,hi⟩
  have pack {tag α b : M} (ht : E tag (omega hz)) (ha : E α δ) (hb : E b (argumentSet hz)) :
      E (instruction hz tag α b) (alphabet hz δ) :=
    (mem_product hz _ _ _).mpr ⟨tag,ht,orderedPair hz α b,
      (mem_product hz _ _ _).mpr ⟨α,ha,b,hb,rfl⟩,rfl⟩
  rcases hp.2.2 i inst hrel with ⟨x,hx,hxB⟩ | ⟨α,e,r,ha,hao,he,hr⟩
  · obtain rfl := (mem_singleton hz _ _).mp hxB
    rw [(leaf_iff_eq hz _ _).mp hx]
    exact pack (numeral_mem_omega hz 0) hδ₀
      ((mem_binaryUnion hz _ _ _).mpr (Or.inl ((mem_singleton hz _ _).mpr rfl)))
  · obtain ⟨er,her,hop⟩ := ha
    have hinst := pair_mem_left_right hz hT (hT p hpT z hz') hi
    have hop' := (opcode_iff_eq hz 1 _ _ _).mp hop
    have hinner : E (orderedPair hz α er) T :=
      (pair_mem_left_right hz hT hinst.2 ((isOrderedPair_iff hz _ _ _).mpr hop')).2
    have hαT := (pair_mem_left_right hz hT hinner ((isOrderedPair_iff hz _ _ _).mpr rfl)).1
    have hiω : E i (omega hz) :=
      omega_transitive hz n ((mem_omega hz n).mpr hp.1) i hiN
    obtain ⟨m,hm,hfun⟩ := hr
    have sub : Subset E i (omega hz) := fun j hj => omega_transitive hz i hiω j hj
    have hwr : IsFiniteSequence E r (omega hz) := ⟨m,hm,
      ⟨⟨fun z hz' => by
        obtain ⟨j,hj,k,hk,heq⟩ := hfun.1.1 z hz'
        exact ⟨j,hj,k,sub k hk,heq⟩,hfun.1.2⟩,hfun.2⟩⟩
    have heb : E er (argumentSet hz) := (mem_binaryUnion hz _ _ _).mpr (Or.inr
      ((mem_product hz _ _ _).mpr ⟨e,(mem_codes hz e).mpr he,r,
        (mem_finiteSequences hz _ _).mpr hwr,(isOrderedPair_iff hz _ _ _).mp her⟩))
    exact hop'.symm ▸ pack (numeral_mem_omega hz 1) (hδ α hαT hao) heb

end Boffa.InternalTermWellOrder
