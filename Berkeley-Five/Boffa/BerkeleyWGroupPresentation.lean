import Boffa.BerkeleyWGroupKeys
import Boffa.BerkeleyWNamesMove

/-! The symmetric presentation of §6. The transport of a finite support
is its actual ground image. Conjugation is realized by composing three
internal graphs. -/
namespace Berkeley.WGroup
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalRelationOperations InternalWellOrdering InternalFiniteSets
  WForce WMarginal GroundPoset

variable {M : Type} {E : M → M → Prop} {hz : ZFModel E}
  {I R B C D κ g h : M} {d : Diagram hz}

noncomputable section

variable (o : Orders hz (product hz I (omega hz)) d) (v : Properties hz κ d)
include o v

theorem perm_faithful (i j : Key d I R B)
    (h : ∀ p : Condition d.poset, perm o v i p.val = perm o v j p.val) : i = j := by
  apply Subtype.ext
  apply graph_ext hz (i.bij o v).1.1.1.1 (j.bij o v).1.1.1.1
  intro p q
  constructor
  · intro pq
    have hp := (rel_typed hz (i.bij o v).1.1.1.1 pq).1
    have e := (perm_spec o v i).2.1 _ _ pq
    exact ((h ⟨_,hp⟩).symm.trans e) ▸ (perm_spec o v j).1 _ hp
  · intro pq
    have hp := (rel_typed hz (j.bij o v).1.1.1.1 pq).1
    have e := (perm_spec o v j).2.1 _ _ pq
    exact ((h ⟨_,hp⟩).trans e) ▸ (perm_spec o v i).1 _ hp

theorem perm_unit (R B : M) : ∃ k : Key d I R B, perm o v k = Equiv.refl M := by
  obtain ⟨C,g,h,hid⟩ := identity hz I R B
  refine ⟨key d h,Equiv.ext (fun x => ?_)⟩
  by_cases hx : E x d.poset.carrier
  · exact (perm_spec o v (key d h)).2.1 _ _
      ((motion_spec _ _ _ _).mpr ⟨hx,hx,Move.id o hid hx⟩)
  · exact (perm_spec o v _).2.2 x hx

theorem perm_comp {i j : Key d I R B} (hi : Over hz I R B C g) (hj : Over hz I R B D h)
    (ei : i.val = motion d C) (ej : j.val = motion d D) :
    perm o v (key d (hi.comp hj)) = (perm o v i).trans (perm o v j) := by
  apply Equiv.ext
  intro x
  by_cases hx : E x d.poset.carrier
  · have hx' := perm_mem o v i hx
    have hx'' := perm_mem o v j hx'
    have hm := perm_move o v ei hx
    have hm' := perm_move o v ej hx'
    exact (perm_spec o v (key d (hi.comp hj))).2.1 _ _
      ((motion_spec d _ _ _).mpr ⟨hx,hx'',hm.comp hx hx' hx'' hm'⟩)
  · rw [Equiv.trans_apply,(perm_spec o v i).2.2 _ hx,(perm_spec o v j).2.2 _ hx]
    exact (perm_spec o v _).2.2 x hx

theorem perm_inverse {i : Key d I R B} (hi : Over hz I R B C g) (ei : i.val = motion d C) :
    perm o v (key d hi.inv) = (perm o v i).symm := by
  apply Equiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (perm o v i).surjective y
  rw [Equiv.symm_apply_apply]
  by_cases hx : E x d.poset.carrier
  · have hx' := perm_mem o v i hx
    exact (perm_spec o v (key d hi.inv)).2.1 _ _
      ((motion_spec d _ _ _).mpr ⟨hx',hx,(perm_move o v ei hx).inv hi.2.1 hx hx'⟩)
  · rw [(perm_spec o v i).2.2 _ hx]
    exact (perm_spec o v _).2.2 x hx

theorem perm_transport (i : Key d I R B) (b : M) (hb : Small hz I b) :
    ∃ c, Small hz I c ∧ ∀ j : Key d I R B, Stabilizes d I R B j.val c →
      ∃ k : Key d I R B, Stabilizes d I R B k.val b ∧
        (perm o v i).trans (perm o v j) = (perm o v k).trans (perm o v i) := by
  obtain ⟨C,g,hi,ei⟩ := i.index
  obtain ⟨c,hc,cs⟩ := enumerated_image hz hb.1 hi.2.1.1.1.1
    (fun x hx => hi.2.1.1.1.2 _ (hb.2 _ hx))
  refine ⟨c,⟨hc,?_⟩,?_⟩
  · intro y hy
    obtain ⟨_,_,h⟩ := (cs _).mp hy
    exact (rel_typed hz hi.2.1.1.1.1.1 h).2
  · intro j hj
    obtain ⟨_,D,h,hj,ej,fix⟩ := hj
    have hg := hi.comp hj
    have hk := hg.comp hi.inv
    refine ⟨key d hk,⟨hb,_,_,hk,rfl,?_⟩,?_⟩
    · intro x hx
      obtain ⟨y,xy⟩ := hi.2.1.1.1.2 _ (hb.2 _ hx)
      have yy := fix y ((cs _).mpr ⟨x,hx,xy⟩)
      have u := (rel_compose hz hi.2.1.1.1.1.1 hj.2.1.1.1.1.1 _ _).mpr ⟨y,xy,yy⟩
      exact (rel_compose hz hg.2.1.1.1.1.1 hi.inv.2.1.1.1.1.1 _ _).mpr
        ⟨y,u,(rel_inverse hz hi.2.1.1.1.1.1 _ _).mpr xy⟩
    · have e := perm_comp o v (i := key d hg) (j := key d hi.inv) hg hi.inv rfl rfl
      rw [show key d hk = key d (hg.comp hi.inv) from rfl,e,perm_comp o v hi hj ei ej,
        perm_inverse o v hi ei]
      apply Equiv.ext
      intro x
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply]

def presentation (R B : M) : Symmetric.Presentation E where
  zf := hz
  S := d.poset
  r := d.orderGraph
  order := d.order_representation
  top := d.top
  greatest := d.top_greatest
  keys := keys d I R B
  perm := fun k => perm o v (R := R) (B := B) k
  law := fun k => perm_law o v (R := R) (B := B) k
  faithful := perm_faithful o v
  unit := (perm_unit o v R B).choose
  unit_spec := (perm_unit o v R B).choose_spec
  comp := by
    intro i j
    obtain ⟨C,_,h,e⟩ := (keys_spec _ _ _ _ _).mp i.property
    obtain ⟨D,_,k,a⟩ := (keys_spec _ _ _ _ _).mp j.property
    exact ⟨key d (k.comp h),perm_comp o v (i := j) (j := i) k h a e⟩
  inv := by
    intro i
    obtain ⟨C,_,h,e⟩ := (keys_spec _ _ _ _ _).mp i.property
    exact ⟨key d h.inv,perm_inverse o v (i := i) h e⟩
  top_fixed := by
    intro i
    obtain ⟨C,_,_,e⟩ := (keys_spec _ _ _ _ _).mp i.property
    exact (perm_move o v (k := i) e d.top.property).top
  data := (data_exists d I R B).choose
  small := Small hz I
  fixes := fun i b => Stabilizes d I R B i.val b
  initial := ⟨_,Small.empty hz I⟩
  combine := by
    intro b c hb hc
    refine ⟨_,hb.union hz hc,?_⟩
    rintro i ⟨_,C,g,h,e,k⟩
    exact ⟨⟨hb,C,g,h,e,fun x hx => k x (subset_binaryUnion_left hz b c _ hx)⟩,
      ⟨hc,C,g,h,e,fun x hx => k x (subset_binaryUnion_right hz b c _ hx)⟩⟩
  transport := perm_transport o v
  smallTest := supportTest
  small_spec := (data_exists d I R B).choose_spec.1
  fixesTest := stabilizerTest
  fixes_spec := by
    intro b F
    rw [(data_exists d I R B).choose_spec.2]
    constructor
    · intro h
      obtain ⟨C,g,hc,e,_⟩ := h.2
      exact ⟨⟨F,(keys_spec d I R B F).mpr ⟨C,g,hc,e⟩⟩,h,rfl⟩
    · rintro ⟨k,h,rfl⟩
      exact h


/-- Every permitted ground coordinate permutation is realized on names by
an element of the symmetric group with exactly the indicated stabilizers. -/
theorem lift (G : Set (Condition d.poset)) (hG : Generic d.poset G) (h : Over hz I R B C g) :
    let s := (presentation o v R B).system G hG
    ∃ F ∈ s.group, WNames.Lift s I R B F C g ∧
      ∀ p : Condition d.poset, Move hz d C p.val (F.condition p).val := by
  let P := presentation o v R B
  let s := P.system G hG
  let k : P.Key := key d h
  have hm (p : Condition d.poset) : Move hz d C p.val ((P.lift k).condition p).val :=
    perm_key o v h p.property
  refine ⟨P.lift k,⟨k,rfl⟩,WNames.lift_of_move (d := d) (s := s) h ?_ hm,hm⟩
  intro b hb
  change P.fixes (P.index (P.lift k)) b ↔ Fix E C b
  rw [P.index_lift]
  exact (key_fix o v h b).trans ⟨And.right,fun a => ⟨hb,a⟩⟩

theorem action (R B : M) (G : Set (Condition d.poset)) (hG : Generic d.poset G) :
    WNames.Action ((presentation o v R B).system G hG) I R B := by
  let P := presentation o v R B
  refine ⟨fun _ => Iff.rfl,?_⟩
  rintro F ⟨k,rfl⟩
  obtain ⟨C,g,h,e⟩ := (keys_spec d I R B k.val).mp k.property
  have eq : k = (key d h : P.Key) := Subtype.ext e
  subst k
  obtain ⟨F,⟨j,rfl⟩,hl,hm⟩ := lift o v G hG h
  have ej : j = (key d h : P.Key) := by
    apply P.faithful
    intro p
    exact (hm p).unique o v h.2.1 p.property ((P.lift j).condition p).property
      ((P.lift (key d h)).condition p).property (perm_key o v h p.property)
  subst j
  exact ⟨C,g,hl⟩

end
end Berkeley.WGroup
