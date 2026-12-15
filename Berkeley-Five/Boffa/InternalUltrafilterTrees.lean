import Boffa.InternalFreeUltrafilter
import Boffa.GroundPoset

/-! The internal conditions of the tree forcing in manuscript Lemma 1.
Both the sequences and the successor sets are actual ground objects. -/
namespace Boffa.InternalUltrafilterTrees

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalFunctionUpdates InternalHistoryInvariant InternalFiniteRangeUnion InternalStageMatching InternalFreeUltrafilter SequenceCompactness

universe u
variable {M : Type u} {E : M → M → Prop}

def Comparable (E : M → M → Prop) (s t : M) : Prop :=
  Subset E s t ∨ Subset E t s

def comparableAt {k} (s t : Fin k) : Formula k := (subsetAt s t).or (subsetAt t s)

theorem realize_comparableAt {k} (s t : Fin k) (a : Fin k → M) :
    Realize E (comparableAt s t) a ↔ Comparable E (a s) (a t) := by
  simp only [comparableAt,Comparable,realize_or,realize_subsetAt]

def IsNode (E : M → M → Prop) (w s : M) : Prop := IsFiniteSequence E s w ∧ Increasing E s

def nodeAt {k} (w s : Fin k) : Formula k :=
  (finiteSequenceFormula.rename (binaryVars s w)).and (inc.rename (unaryVars s))

theorem realize_nodeAt {k} (w s : Fin k) (a : Fin k → M) :
    Realize E (nodeAt w s) a ↔ IsNode E (a w) (a s) := by
  simp only [nodeAt,IsNode,realize_and,realize_rename,realize_finiteSequenceFormula,inc_spec]
  rfl

noncomputable def nodes (hz : ZFModel E) (w : M) : M :=
  Classical.choose (hz.separation 0 inc Fin.elim0 (finiteSequences hz w))

theorem mem_nodes (hz : ZFModel E) (w s : M) :
    E s (nodes hz w) ↔ IsNode E w s := by
  have h := Classical.choose_spec (hz.separation 0 inc Fin.elim0 (finiteSequences hz w)) s
  exact h.trans (and_congr (mem_finiteSequences hz w s) (inc_spec E _))

def Append (E : M → M → Prop) (s x t : M) : Prop :=
  ∃ n, IsDomain E n s ∧ ∀ p, E p t ↔ E p s ∨ IsOrderedPair E p n x

def appendAt {k} (s x t : Fin k) : Formula k :=
  ((domainAt 0 s.succ).and
    (.all ((Formula.member 0 t.succ.succ).iff
      ((Formula.member 0 s.succ.succ).or (orderedPairAt 0 1 x.succ.succ))))).exists_

theorem realize_appendAt {k} (s x t : Fin k) (a : Fin k → M) :
    Realize E (appendAt s x t) a ↔ Append E (a s) (a x) (a t) := by
  simp only [appendAt,Append,realize_exists,realize_and,realize_domainAt,Realize,realize_iff,
    realize_or,realize_orderedPairAt]
  rfl

theorem append_iff_update (hz : ZFModel E) {s n x t : M} (hn : IsDomain E n s) :
    Append E s x t ↔ t = update hz s n x := by
  constructor
  · rintro ⟨m,hm,h⟩
    have e := domain_unique hz hm hn
    subst m
    exact hz.extensionality t _ (fun p =>
      (h p).trans ((or_congr_right (isOrderedPair_iff hz p n x)).trans
        (mem_update hz p s n x).symm))
  · rintro rfl
    exact ⟨n,hn,fun p => (mem_update hz p s n x).trans
      (or_congr_right (isOrderedPair_iff hz p n x).symm)⟩

def IsSuccessorSet (E : M → M → Prop) (w T s A : M) : Prop :=
  ∀ x, E x A ↔ E x w ∧ ∃ t, E t T ∧ Append E s x t

def successorSetAt {k} (w T s A : Fin k) : Formula k :=
  .all ((Formula.member 0 A.succ).iff ((Formula.member 0 w.succ).and
    (((Formula.member 0 T.succ.succ).and (appendAt s.succ.succ 1 0)).exists_)))

theorem realize_successorSetAt {k} (w T s A : Fin k) (a : Fin k → M) :
    Realize E (successorSetAt w T s A) a ↔ IsSuccessorSet E (a w) (a T) (a s) (a A) := by
  simp only [successorSetAt,IsSuccessorSet,Realize,realize_iff,realize_and,realize_exists,realize_appendAt]
  rfl

theorem exists_successor_set (hz : ZFModel E) (w T s : M) :
    ∃ A, IsSuccessorSet E w T s A := by
  let φ : Formula 3 := ((Formula.member 0 2).and (appendAt 3 1 0)).exists_
  obtain ⟨A,hA⟩ := hz.separation 2 φ (extend T (extend s Fin.elim0)) w
  refine ⟨A,?_⟩
  intro x
  rw [hA x]
  simp only [φ,realize_exists,realize_and,Realize,realize_appendAt]
  rfl

structure IsTree (E : M → M → Prop) (w U S t T : M) : Prop where
  typed : Subset E T S
  stem : E t T
  initialSegments : ∀ x y, E x S → E y T → Subset E x y → E x T
  comparable : ∀ x, E x T → Comparable E x t
  splits : ∀ x, E x T → Subset E t x → ∃ A, E A U ∧ IsSuccessorSet E w T x A

def treeAt {k} (w U S t T : Fin k) : Formula k :=
  let initialSegments := Formula.all (.all ((Formula.member 1 S.succ.succ).implies
    ((Formula.member 0 T.succ.succ).implies ((subsetAt 1 0).implies (.member 1 T.succ.succ)))))
  let compar := Formula.all ((Formula.member 0 T.succ).implies (comparableAt 0 t.succ))
  let succs := Formula.all ((Formula.member 0 T.succ).implies ((subsetAt t.succ 0).implies
    (((Formula.member 0 U.succ.succ).and (successorSetAt w.succ.succ T.succ.succ 1 0)).exists_)))
  (subsetAt T S).and ((Formula.member t T).and (initialSegments.and (compar.and succs)))

theorem realize_treeAt {k} (w U S t T : Fin k) (a : Fin k → M) :
    Realize E (treeAt w U S t T) a ↔ IsTree E (a w) (a U) (a S) (a t) (a T) := by
  simp only [treeAt,realize_and,realize_subsetAt,realize_comparableAt,realize_successorSetAt,
    Realize,realize_exists]
  constructor
  · exact fun ⟨h₁,h₂,h₃,h₄,h₅⟩ => ⟨h₁,h₂,h₃,h₄,h₅⟩
  · exact fun h => ⟨h.typed,h.stem,h.initialSegments,h.comparable,h.splits⟩

theorem tree_intersection (hz : ZFModel E) {w U S t T T' A : M}
    (hU : Proper E w (fun x => E x U)) (hT : IsTree E w U S t T) (hT' : IsTree E w U S t T')
    (hA : ∀ x, E x A ↔ E x T ∧ E x T')
    (hnode : ∀ x, E x S → IsFiniteSequence E x w) : IsTree E w U S t A := by
  refine ⟨fun x hx => hT.typed x ((hA x).mp hx).1,(hA t).mpr ⟨hT.stem,hT'.stem⟩,?_,?_,?_⟩
  · intro x y hx hy hxy
    exact (hA x).mpr ⟨hT.initialSegments x y hx ((hA y).mp hy).1 hxy,
      hT'.initialSegments x y hx ((hA y).mp hy).2 hxy⟩
  · exact fun x hx => hT.comparable x ((hA x).mp hx).1
  · intro x hx htx
    obtain ⟨B,hBU,hB⟩ := hT.splits x ((hA x).mp hx).1 htx
    obtain ⟨C,hCU,hC⟩ := hT'.splits x ((hA x).mp hx).2 htx
    obtain ⟨D,hDU,hDB,hDC⟩ := hU.refineBoth B C hBU hCU
    obtain ⟨P,hP⟩ := exists_successor_set hz w A x
    refine ⟨P,hU.upward D P hDU ?_ (fun a ha => ((hP a).mp ha).1),hP⟩
    intro a ha
    obtain ⟨haω,y,hy,hy'⟩ := (hB a).mp (hDB a ha)
    obtain ⟨_,z,hz',hz''⟩ := (hC a).mp (hDC a ha)
    obtain ⟨n,hn,hf⟩ := hnode x (hT.typed x ((hA x).mp hx).1)
    have dom : IsDomain E n x := fun j => ⟨hf.2 j,fun ⟨b,hb⟩ => (rel_typed hz hf.1.1 hb).1⟩
    have eq := ((append_iff_update hz dom).mp hy').trans ((append_iff_update hz dom).mp hz'').symm
    exact (hP a).mpr ⟨haω,y,(hA y).mpr ⟨hy,eq.symm ▸ hz'⟩,hy'⟩

theorem exists_treeCarrier (hz : ZFModel E) (w U S : M) :
    ∃ P, ∀ p, E p P ↔ ∃ t T, IsOrderedPair E p t T ∧ IsTree E w U S t T := by
  let φ : Formula 4 := ((orderedPairAt 2 1 0).and (treeAt 3 4 5 1 0)).exists_.exists_
  obtain ⟨P,hP⟩ := hz.separation 3 φ (extend w (extend U (extend S Fin.elim0)))
    (product hz S (power hz S))
  refine ⟨P,?_⟩
  intro p
  rw [hP p]
  simp only [φ,realize_exists,realize_and,realize_orderedPairAt,realize_treeAt]
  change (E p (product hz S (power hz S)) ∧
    ∃ t T, IsOrderedPair E p t T ∧ IsTree E w U S t T) ↔ _
  exact ⟨And.right,fun ⟨t,T,hpair,hT⟩ =>
    ⟨(mem_product hz p S (power hz S)).mpr
      ⟨t,hT.typed t hT.stem,T,(mem_power hz T S).mpr hT.typed,(isOrderedPair_iff hz _ _ _).mp hpair⟩,
      t,T,hpair,hT⟩⟩

def Below (E : M → M → Prop) (p q : M) : Prop :=
  ∃ s S t T, IsOrderedPair E p s S ∧ IsOrderedPair E q t T ∧ Subset E t s ∧ Subset E S T

theorem exists_treePoset (hz : ZFModel E) (w U S : M) :
    ∃ P : GroundPoset.Poset E,
      (∀ p, E p P.carrier ↔ ∃ t T, IsOrderedPair E p t T ∧ IsTree E w U S t T) ∧
      ∀ p q, P.below p q ↔ Below E p q := by
  obtain ⟨P,hP⟩ := exists_treeCarrier hz w U S
  refine ⟨⟨P,Below E,?_,?_⟩,hP,fun _ _ => Iff.rfl⟩
  · intro p hp
    obtain ⟨s,S,h,_⟩ := (hP p).mp hp
    exact ⟨s,S,s,S,h,h,fun _ h => h,fun _ h => h⟩
  · rintro p q r _ _ _ ⟨s,S,t,T,hs,ht,hst,hST⟩ ⟨t',T',v,V,ht',hv,htv,hTV⟩
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz t T t' T').mp
      (((isOrderedPair_iff hz q t T).mp ht).symm.trans ((isOrderedPair_iff hz q t' T').mp ht'))
    exact ⟨s,S,v,V,hs,hv,fun x hx => hst x (htv x hx),fun x hx => hTV x (hST x hx)⟩


theorem function_domain (hz : ZFModel E) {s n A : M} (hs : IsFunction E s n A) :
    IsDomain E n s := fun i => ⟨hs.2 i,fun ⟨_,hx⟩ => (rel_typed hz hs.1.1 hx).1⟩

theorem append_node (hz : ZFModel E) {s x : M}
    (hs : IsNode E (omega hz) s) (hx : E x (omega hz))
    (hlt : ∀ i y, Rel E s i y → E y x) :
    ∃ t, Append E s x t ∧ IsNode E (omega hz) t := by
  obtain ⟨n,hn,hf⟩ := (finiteSequence_iff hz s (omega hz)).mp hs.1
  let t := update hz s n x
  have hfresh : ¬ ∃ y, Rel E s n y := fun ⟨y,hy⟩ =>
    not_mem_self hz n (rel_typed hz hf.1.1 hy).1
  have hpartial := partialFunction_update hz (partialFunction_mono hf.1
    (fun i hi => (mem_succ hz i n).mpr (Or.inl hi)) (fun _ h => h))
    ((mem_succ hz n n).mpr (Or.inr rfl)) hx hfresh
  refine ⟨t,(append_iff_update hz (function_domain hz hf)).mpr rfl,⟨?_,?_⟩⟩
  · apply (finiteSequence_iff hz t (omega hz)).mpr
    refine ⟨succ hz n,succ_mem_omega hz hn,hpartial,?_⟩
    intro i hi
    rcases (mem_succ hz i n).mp hi with hi | ei
    · obtain ⟨y,hy⟩ := hf.2 i hi
      exact ⟨y,(rel_update hz s n x _ _).mpr (Or.inl hy)⟩
    · exact ⟨x,ei.symm ▸ rel_update_at hz s n x⟩
  · intro i j y z hy hz' hij
    rcases (rel_update hz s n x i y).mp hy with hy' | ⟨ei,ey⟩ <;>
      rcases (rel_update hz s n x j z).mp hz' with hzo | ⟨ej,ez⟩
    · exact hs.2 i j y z hy' hzo hij
    · exact ez.symm ▸ hlt i y hy'
    · exact False.elim (not_mem_self hz n ((natural_isOrdinal hz hn).1 j
        (rel_typed hz hf.1.1 hzo).1 n (ei ▸ hij)))
    · rw [ei,ej] at hij
      exact False.elim (not_mem_self hz n hij)

theorem node_tail_bound (hz : ZFModel E) {s : M} (hs : IsNode E (omega hz) s) :
    ∃ b, E b (omega hz) ∧ ∀ x, E x (omega hz) → E b x → ∀ i y, Rel E s i y → E y x := by
  obtain ⟨n,hn,hf⟩ := (finiteSequence_iff hz s (omega hz)).mp hs.1
  rcases natural_eq_empty_or_succ hz hn with rfl | ⟨m,hm,rfl⟩
  · exact ⟨empty hz,empty_mem_omega hz,fun x _ _ i y hy =>
      False.elim (mem_empty hz i (rel_typed hz hf.1.1 hy).1)⟩
  · obtain ⟨b,hb⟩ := hf.2 m ((mem_succ hz m m).mpr (Or.inr rfl))
    refine ⟨b,(rel_typed hz hf.1.1 hb).2,?_⟩
    intro x hx hbx i y hiy
    rcases (mem_succ hz i m).mp (rel_typed hz hf.1.1 hiy).1 with hi | ei
    · exact (natural_isOrdinal hz hx).1 b hbx y (hs.2 i m y b hiy hb hi)
    · exact (hf.1.2 m b y hb (ei ▸ hiy)) ▸ hbx

theorem full_tree (hz : ZFModel E) {U : M} (hU : Free E (omega hz) U) :
    IsTree E (omega hz) U (nodes hz (omega hz)) (empty hz) (nodes hz (omega hz)) := by
  have hroot : E (empty hz) (nodes hz (omega hz)) :=
    (mem_nodes hz _ _).mpr ⟨finiteSequence_empty hz _,fun i j x y hx => by
      obtain ⟨z,_,hz'⟩ := hx
      exact False.elim (mem_empty hz z hz')⟩
  refine ⟨fun _ h => h,hroot,fun _ _ hx _ _ => hx,?_,?_⟩
  · exact fun x _ => Or.inr (fun y hy => False.elim (mem_empty hz y hy))
  · intro s hs _
    obtain ⟨B,hB⟩ := exists_successor_set hz (omega hz) (nodes hz (omega hz)) s
    obtain ⟨b,hb,hbound⟩ := node_tail_bound hz ((mem_nodes hz _ _).mp hs)
    refine ⟨B,hU.tails B (fun x hx => ((hB x).mp hx).1) ⟨b,hb,?_⟩,hB⟩
    intro x hx hbx
    obtain ⟨t,ht,ht'⟩ := append_node hz ((mem_nodes hz _ _).mp hs) hx (hbound x hx hbx)
    exact (hB x).mpr ⟨hx,t,(mem_nodes hz _ _).mpr ht',ht⟩

theorem prefixes_comparable (hz : ZFModel E) {w s t p : M}
    (hs : IsFiniteSequence E s w) (ht : IsFiniteSequence E t w) (hp : IsFiniteSequence E p w)
    (hsp : Subset E s p) (htp : Subset E t p) : Comparable E s t := by
  obtain ⟨n,hn,hns⟩ := (finiteSequence_iff hz s w).mp hs
  obtain ⟨m,hm,hmt⟩ := (finiteSequence_iff hz t w).mp ht
  obtain ⟨k,hk,hkp⟩ := (finiteSequence_iff hz p w).mp hp
  have derive {a b i j : M} (ha : IsFunction E a i w) (hb : IsFunction E b j w)
      (hap : Subset E a p) (hbp : Subset E b p) (hij : Subset E i j) : Subset E a b := by
    intro z hz'
    obtain ⟨u,hu,x,hx,hpair⟩ := ha.1.1 z hz'
    obtain ⟨y,hy⟩ := hb.2 u (hij u hu)
    have eq := hkp.1.2 u x y ⟨z,hpair,hap z hz'⟩ (rel_mono hbp hy)
    have hy' : Rel E b u x := eq.symm ▸ hy
    exact (isOrderedPair_iff hz z u x).mp hpair ▸
      (rel_iff_mem_orderedPair hz b u x).mp hy'
  rcases ordinal_trichotomy hz (natural_isOrdinal hz hn) (natural_isOrdinal hz hm) with h | rfl | h
  · exact Or.inl (derive hns hmt hsp htp ((natural_isOrdinal hz hm).1 n h))
  · exact Or.inl (derive hns hmt hsp htp (fun _ h => h))
  · exact Or.inr (derive hmt hns htp hsp ((natural_isOrdinal hz hn).1 m h))

theorem exists_cone (hz : ZFModel E) {w U S t T a : M}
    (hT : IsTree E w U S t T) (ha : E a T) (hta : Subset E t a)
    (hnode : ∀ x, E x S → IsFiniteSequence E x w) :
    ∃ A, IsTree E w U S a A ∧ ∀ x, E x A ↔ E x T ∧ Comparable E x a := by
  obtain ⟨A,hA⟩ := hz.separation 1 (comparableAt 0 1) (extend a Fin.elim0) T
  have spec (x : M) : E x A ↔ E x T ∧ Comparable E x a :=
    (hA x).trans (and_congr_right (fun _ => realize_comparableAt 0 1 _))
  refine ⟨A,⟨fun x hx => hT.typed x ((spec x).mp hx).1,
    (spec a).mpr ⟨ha,Or.inl (fun _ h => h)⟩,?_,fun x hx => ((spec x).mp hx).2,?_⟩,spec⟩
  · intro x y hx hy hxy
    obtain ⟨hyT,hya⟩ := (spec y).mp hy
    have hxT := hT.initialSegments x y hx hyT hxy
    apply (spec x).mpr
    refine ⟨hxT,?_⟩
    rcases hya with hya|hay
    · exact Or.inl (fun z hz' => hya z (hxy z hz'))
    · exact prefixes_comparable hz (hnode x hx) (hnode a (hT.typed a ha))
        (hnode y (hT.typed y hyT)) hxy hay
  · intro x hx hax
    obtain ⟨B,hBU,hB⟩ := hT.splits x ((spec x).mp hx).1 (fun z hz' => hax z (hta z hz'))
    refine ⟨B,hBU,?_⟩
    intro y
    constructor
    · intro hy
      obtain ⟨hyw,z,hz',ht⟩ := (hB y).mp hy
      have hxz : Subset E x z := by
        obtain ⟨_,_,happ⟩ := ht
        exact fun p hp => (happ p).mpr (Or.inl hp)
      exact ⟨hyw,z,(spec z).mpr ⟨hz',Or.inr (fun p hp => hxz p (hax p hp))⟩,ht⟩
    · rintro ⟨hyw,z,hz',ht⟩
      exact (hB y).mpr ⟨hyw,z,((spec z).mp hz').1,ht⟩

end Boffa.InternalUltrafilterTrees
