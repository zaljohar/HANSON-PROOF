import Boffa.BerkeleyWNamesTagged

/-! §7. The point (B,a) has canonical name (B̌,â). The tuple is a
collection of pairs with checked indices. Its support is the ground-finite
set of coordinates (aᵢ,0). No appeal to external finiteness is needed. -/

namespace Berkeley.WNames
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalNameOperations InternalSetNames InternalTupleTransport
  InternalOmega InternalFiniteSets InternalFiniteSequences InternalCardinalProducts
  GroundPoset GroundNameMap ForcingSymmetry

noncomputable section
variable {M : Type} {E : M → M → Prop} (d : Symmetric.System E)
  {I R B κ : M} (ac : Action d I R B)

abbrev Tuples (I : M) := Domain E (finiteSequences d.zf I)
abbrev Pairs (I : M) := product d.zf (omega d.zf) I

theorem pairs_tagged (I x : M) (hx : E x (Pairs d I)) : Tagged d.zf I x := by
  obtain ⟨n,_,a,ha,e⟩ := (mem_product d.zf _ _ _).mp hx
  exact ⟨n,⟨a,ha⟩,e⟩

theorem typed_tuple (t : Tuples d I) : IsRelation E t.val (omega d.zf) I := by
  obtain ⟨n,hn,ht⟩ := (finiteSequence_iff d.zf _ _).mp
    ((mem_finiteSequences d.zf I _).mp t.property)
  exact relation_mono ht.1.1 (omega_transitive d.zf n hn) (fun _ h => h)

theorem link_bound (t : Tuples d I) : Subset E t.val (Pairs d I) :=
  (relation_iff_subset_product d.zf _ _ _).mp (typed_tuple d t)

theorem link_tagged (t : Tuples d I) (x : M) (hx : E x t.val) : Tagged d.zf I x :=
  pairs_tagged d I x (link_bound d t x hx)

theorem support_coords (t : Tuples d I) :
    ∃ b, WGroup.Small d.zf I b ∧
      ∀ i a, Rel E t.val i a → E (orderedPair d.zf a (empty d.zf)) b := by
  obtain ⟨n,hn,ht⟩ := (finiteSequence_iff d.zf _ _).mp
    ((mem_finiteSequences d.zf I _).mp t.property)
  obtain ⟨A,hA,hr⟩ := enumerated_image d.zf (Ranks.enum_nat d.zf hn) ht.1 ht.2
  let z := InternalSets.empty d.zf
  let f := graph d.zf (orderedPairAt 1 0 2) (fun _ : Fin 1 => z) I (J d I)
  have hf : IsFunction E f I (J d I) := by
    apply graph_function d.zf
    · intro a x y _ _ _ hx hy
      exact ((isOrderedPair_iff d.zf x a z).mp ((realize_orderedPairAt E _ _ _ _).mp hx)).trans
        ((isOrderedPair_iff d.zf y a z).mp ((realize_orderedPairAt E _ _ _ _).mp hy)).symm
    · intro a ha
      exact ⟨orderedPair d.zf a z,(mem_product d.zf _ _ _).mpr
        ⟨a,ha,z,empty_mem_omega d.zf,rfl⟩,
        (realize_orderedPairAt E _ _ _ _).mpr ((isOrderedPair_iff d.zf _ _ _).mpr rfl)⟩
  have htA (a) (ha : E a A) : E a I := by
    obtain ⟨_,_,h⟩ := (hr a).mp ha
    exact (rel_typed d.zf ht.1.1 h).2
  obtain ⟨b,hb,hb'⟩ := enumerated_image d.zf hA hf.1 (fun a ha => hf.2 a (htA a ha))
  refine ⟨b,⟨hb,?_⟩,?_⟩
  · intro x hx
    obtain ⟨_,_,h⟩ := (hb' x).mp hx
    exact (rel_typed d.zf hf.1.1 h).2
  · intro i a h
    obtain ⟨hi,ha⟩ := rel_typed d.zf ht.1.1 h
    exact (hb' _).mpr ⟨a,(hr a).mpr ⟨i,hi,h⟩,(rel_graph d.zf _ _ _ _ _ _).mpr
      ⟨ha,(mem_product d.zf _ _ _).mpr ⟨a,ha,z,empty_mem_omega d.zf,rfl⟩,
        (realize_orderedPairAt E _ _ _ _).mpr ((isOrderedPair_iff d.zf _ _ _).mpr rfl)⟩⟩

def links (κ : M) (t : Tuples d I) :=
  taggedMap d _ (vertexMap d ac κ) (link_tagged d t)

theorem links_transport {F : Symmetry d.full} (hF : F ∈ d.group)
    {C g} (h : Lift d I R B F C g) (κ : M) (t u : Tuples d I)
    (hm : TupleImage E g t.val u.val) (x : d.All) :
    E x.val (imageSet d (links d ac κ t)) ↔
    E (F.names x).val (imageSet d (links d ac κ u)) := by
  apply image_transport d (links d ac κ t) (links d ac κ u) hF
  · intro v
    obtain ⟨i,a,he⟩ := link_tagged d t _ v.property
    obtain ⟨b,hb⟩ := h.over.1.1.1.1.2 _ a.property
    have hia : Rel E t.val i a.val := ⟨v.val,(isOrderedPair_iff d.zf _ _ _).mpr he,v.property⟩
    have hib := (hm i b).mpr ⟨a.val,hia,hb⟩
    let b' : Domain E I := ⟨b,(rel_typed d.zf (typed_tuple d u) hib).2⟩
    exact ⟨⟨_,(rel_iff_mem_orderedPair d.zf _ _ _).mp hib⟩,
      tagged_action d _ hF _ _ i a b' he rfl (vertex_action d ac hF h κ a b' hb)⟩
  · intro w
    obtain ⟨i,b,he⟩ := link_tagged d u _ w.property
    have hib : Rel E u.val i b.val := ⟨w.val,(isOrderedPair_iff d.zf _ _ _).mpr he,w.property⟩
    obtain ⟨a,hia,hab⟩ := (hm i b.val).mp hib
    let a' : Domain E I := ⟨a,(rel_typed d.zf (typed_tuple d t) hia).2⟩
    exact ⟨⟨_,(rel_iff_mem_orderedPair d.zf _ _ _).mp hia⟩,
      tagged_action d _ hF _ _ i a' b rfl he (vertex_action d ac hF h κ a' b hab)⟩

theorem links_stable (κ : M) (t : Tuples d I) : d.Stabilized (imageSet d (links d ac κ t)) := by
  obtain ⟨b,hb,hs⟩ := support_coords d t
  have hs' := (ac.small b).mpr hb
  refine ⟨b,hs',?_⟩
  intro F hF hf
  obtain ⟨C,g,h⟩ := ac.lifts F hF
  have fix (i a) (ha : Rel E t.val i a) : Rel E g a a := by
    have hc := (h.fixed b hs').mp hf _ (hs i a ha)
    have he := (isOrderedPair_iff d.zf (orderedPair d.zf a (empty d.zf)) _ _).mpr rfl
    exact h.over.2.2 _ _ _ _ _ _ hc he he
  apply links_transport d ac hF h κ t t
  intro i y
  refine ⟨fun hy => ⟨y,hy,fix i y hy⟩,?_⟩
  rintro ⟨a,ha,hg⟩
  exact (h.over.1.1.1.1.1.2 _ _ _ (fix i a ha) hg) ▸ ha

def tuple (κ : M) (t : Tuples d I) : d.A :=
  d.gather _ (image_admitted d (links d ac κ t)) (links_stable d ac κ t)

theorem tuple_action {F : Symmetry d.full} (hF : F ∈ d.group)
    {C g} (h : Lift d I R B F C g) (κ : M) (t u : Tuples d I)
    (hm : TupleImage E g t.val u.val) :
    (d.perm F hF).names (tuple d ac κ t) = tuple d ac κ u :=
  Subtype.ext (d.gather_action _ _ _ _ _ _ _ hF (links_transport d ac hF h κ t u hm))

theorem tuple_mem (κ : M) (t : Tuples d I) (y : d.Q) :
    d.R y (d.cl (tuple d ac κ t)) ↔
      ∃ x : Domain E t.val, y = d.cl (tagged d (vertex d ac κ) x.val (link_tagged d t _ x.property)) :=
  gather_image d (links d ac κ t) (links_stable d ac κ t) y

theorem tuple_injective (hr : Rows d.S d.zf I κ) :
    Function.Injective (fun t => d.cl (tuple d ac κ t)) := by
  have sub (t u : Tuples d I) (he : d.cl (tuple d ac κ t) = d.cl (tuple d ac κ u)) :
      Subset E t.val u.val := by
    intro x hx
    have hm := (tuple_mem d ac κ t _).mpr ⟨⟨x,hx⟩,rfl⟩
    rw [he] at hm
    obtain ⟨y,hy⟩ := (tuple_mem d ac κ u _).mp hm
    have e : x = y.val := tagged_injective d _ (vertex_injective d ac hr) hy
    exact e.symm ▸ y.property
  exact fun t u h => Subtype.ext (d.zf.extensionality _ _ (fun x => ⟨sub t u h x,sub u t h.symm x⟩))

def allLinks (κ : M) := taggedMap d _ (vertexMap d ac κ) (pairs_tagged d I)

theorem links_spec (κ : M) (t : Tuples d I) (c : M) :
    E c (imageSet d (links d ac κ t)) ↔
      ∃ x, E x t.val ∧ Rel E (nameGraph d (allLinks d ac κ)) x c := by
  rw [image_mem d]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,(nameGraph_spec d (allLinks d ac κ)
      ⟨x.val,link_bound d t _ x.property⟩ _).mpr rfl⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨⟨x,hx⟩,((nameGraph_spec d (allLinks d ac κ) ⟨x,link_bound d t _ hx⟩ _).mp h).symm⟩

def tupleTest : Formula 4 :=
  .exists_ (.and (productAt 2 0 4) (.all ((Formula.member 0 1).iff
    (((Formula.member 0 3).and (relAt 5 0 1)).exists_))))

def tupleMap (κ : M) : DefinableNames d.code (tuple d ac κ) where
  arity := 2
  graph := tupleTest
  params := params2 (nameGraph d (allLinks d ac κ)) (singleton d.zf d.top.val)
  graph_iff t c := by
    simp only [tupleTest,realize_exists,realize_and,realize_productAt,Realize,realize_iff,realize_relAt]
    change (∃ L, IsProduct E c L (singleton d.zf d.top.val) ∧
      ∀ z, E z L ↔ ∃ x, E x t.val ∧ Rel E (nameGraph d (allLinks d ac κ)) x z) ↔ _
    constructor
    · rintro ⟨L,he,hL⟩
      have e := d.zf.extensionality L (imageSet d (links d ac κ t))
        (fun z => (hL z).trans (links_spec d ac κ t z).symm)
      rw [e] at he
      exact (isProduct_iff_eq d.zf _ _ _).mp he
    · intro e
      exact ⟨_,(isProduct_iff_eq d.zf _ _ _).mpr e,links_spec d ac κ t⟩

theorem tagged_shape {x : M} (hx : Shape d.zf I x) : Tagged d.zf (finiteSequences d.zf I) x := by
  obtain ⟨B,t,he,ht⟩ := hx
  exact ⟨B,⟨t,(mem_finiteSequences d.zf _ _).mpr ht⟩,he⟩

def copy (κ x : M) (hx : Shape d.zf I x) : d.A :=
  tagged d (tuple d ac κ) x (tagged_shape d hx)

theorem copy_action (κ : M) {F : Symmetry d.full} (hF : F ∈ d.group)
    {C g} (h : Lift d I R B F C g) {x y} (hx : Shape d.zf I x) (hy : Shape d.zf I y)
    (hm : WCode.Moves d.zf g x y) :
    (d.perm F hF).names (copy d ac κ x hx) = copy d ac κ y hy := by
  obtain ⟨tag,t,u,e,e',ht⟩ := hm
  obtain ⟨k,a,ea⟩ := tagged_shape d hx
  obtain ⟨l,b,eb⟩ := tagged_shape d hy
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff d.zf _ _ _ _).mp (ea.symm.trans e)
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff d.zf _ _ _ _).mp (eb.symm.trans e')
  exact tagged_action d _ hF _ _ _ a b e e' (tuple_action d ac hF h κ a b ht)

def copies (hr : Rows d.S d.zf I κ) : Copies d I R B where
  copy := copy d ac κ
  injective := tagged_injective d _ (tuple_injective d ac hr)
  action _ hF _ _ h _ _ hx hy := copy_action d ac κ hF h hx hy
  definable h := taggedMap d _ (tupleMap d ac κ) (fun x hx => tagged_shape d (h x hx))

end
end Berkeley.WNames
