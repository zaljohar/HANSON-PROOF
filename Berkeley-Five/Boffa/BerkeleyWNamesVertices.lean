import Boffa.BerkeleyWNamesRows

/-! §6. The pure sets Aₐ are the interpretations of the top-condition
collections of rows in the fibre over a. -/

namespace Berkeley.WNames
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalCheckNames InternalNameOperations InternalSetNames
  InternalOmega InternalFiniteSets InternalCardinalProducts GroundPoset GroundNameMap ForcingSymmetry

noncomputable section
variable {M : Type} {E : M → M → Prop} (d : Symmetric.System E)
  {I R B κ : M} (ac : Action d I R B)

def key (a : Domain E I) (k : Domain E (omega d.zf)) : Domain E (J d I) :=
  ⟨orderedPair d.zf a.val k.val,
    (mem_product d.zf _ _ _).mpr ⟨a.val,a.property,k.val,k.property,rfl⟩⟩

def rowSetMap (κ : M) (a : Domain E I) :
    DefinableNames d.code (fun k => seqName d ac κ (key d a k)) where
  arity := 2
  graph := ((orderedPairAt 0 3 1).and (relAt 4 0 2)).exists_
  params := params2 a.val (nameGraph d (seqMap d ac κ))
  graph_iff k c := by
    simp only [realize_exists,realize_and,realize_orderedPairAt,realize_relAt,
      isOrderedPair_iff d.zf,exists_eq_left]
    change (∃ i, i = (key d a k).val ∧ Rel E (nameGraph d (seqMap d ac κ)) i c) ↔ _
    rw [exists_eq_left]
    exact nameGraph_spec d (seqMap d ac κ) (key d a k) c

def rowSet (κ : M) (a : Domain E I) := imageSet d (rowSetMap d ac κ a)

theorem rowSet_transport {F : Symmetry d.full} (hF : F ∈ d.group)
    {C g} (h : Lift d I R B F C g) (κ : M) (a b : Domain E I)
    (hab : Rel E g a.val b.val) (x : d.All) :
    E x.val (rowSet d ac κ a) ↔ E (F.names x).val (rowSet d ac κ b) := by
  apply image_transport d (rowSetMap d ac κ a) (rowSetMap d ac κ b) hF
  · intro k
    obtain ⟨v,hv⟩ := h.over.2.1.1.1.2 _ (key d a k).property
    obtain ⟨b',_,l,hl,rfl⟩ := (mem_product d.zf _ _ _).mp
      (rel_typed d.zf h.over.2.1.1.1.1.1 hv).2
    have hb : Rel E g a.val b' := h.over.2.2 _ _ _ _ _ _ hv
      ((isOrderedPair_iff d.zf _ a.val k.val).mpr rfl)
      ((isOrderedPair_iff d.zf _ b' l).mpr rfl)
    obtain rfl := h.over.1.1.1.1.1.2 _ _ _ hab hb
    exact ⟨⟨l,hl⟩,seq_action d ac hF h κ _ _ hv⟩
  · intro l
    obtain ⟨u,hu⟩ := h.over.2.1.2 _ (key d b l).property
    obtain ⟨a',_,k,hk,rfl⟩ := (mem_product d.zf _ _ _).mp
      (rel_typed d.zf h.over.2.1.1.1.1.1 hu).1
    have ha : Rel E g a' b.val := h.over.2.2 _ _ _ _ _ _ hu
      ((isOrderedPair_iff d.zf _ a' k).mpr rfl)
      ((isOrderedPair_iff d.zf _ b.val l.val).mpr rfl)
    obtain rfl := h.over.1.1.1.2 _ _ _ hab ha
    exact ⟨⟨k,hk⟩,seq_action d ac hF h κ _ _ hu⟩

def zero : Domain E (omega d.zf) := ⟨_,empty_mem_omega d.zf⟩

theorem rowSet_stable (κ : M) (a : Domain E I) : d.Stabilized (rowSet d ac κ a) := by
  have hs := (ac.small _).mpr (single_small d.zf (key d a (zero d)).property)
  refine ⟨_,hs,?_⟩
  intro F hF hf
  obtain ⟨C,g,h⟩ := ac.lifts F hF
  have hc := (h.fixed _ hs).mp hf _ ((mem_singleton d.zf _ _).mpr rfl)
  have hpair := (isOrderedPair_iff d.zf (key d a (zero d)).val a.val (zero d).val).mpr rfl
  exact rowSet_transport d ac hF h κ a a (h.over.2.2 _ _ _ _ _ _ hc hpair hpair)

def vertex (κ : M) (a : Domain E I) : d.A :=
  d.gather _ (image_admitted d (rowSetMap d ac κ a)) (rowSet_stable d ac κ a)

theorem vertex_action {F : Symmetry d.full} (hF : F ∈ d.group)
    {C g} (h : Lift d I R B F C g) (κ : M) (a b : Domain E I)
    (hab : Rel E g a.val b.val) :
    (d.perm F hF).names (vertex d ac κ a) = vertex d ac κ b :=
  Subtype.ext (d.gather_action _ _ _ _ _ _ _ hF (rowSet_transport d ac hF h κ a b hab))

theorem vertex_mem (κ : M) (a : Domain E I) (y : d.Q) :
    d.R y (d.cl (vertex d ac κ a)) ↔ ∃ k, y = d.cl (seqName d ac κ (key d a k)) :=
  gather_image d (rowSetMap d ac κ a) (rowSet_stable d ac κ a) y

theorem vertex_nonempty (κ : M) (a : Domain E I) : ∃ y, d.R y (d.cl (vertex d ac κ a)) :=
  ⟨_,(vertex_mem d ac κ a _).mpr ⟨zero d,rfl⟩⟩

theorem vertex_disjoint (hr : Rows d.S d.zf I κ) {a b : Domain E I} {y : d.Q}
    (ha : d.R y (d.cl (vertex d ac κ a))) (hb : d.R y (d.cl (vertex d ac κ b))) : a = b := by
  obtain ⟨k,rfl⟩ := (vertex_mem d ac κ a y).mp ha
  obtain ⟨l,e⟩ := (vertex_mem d ac κ b _).mp hb
  have h := seq_injective d ac hr (a₁ := key d a k) (a₂ := key d b l) e
  exact Subtype.ext ((orderedPair_eq_iff d.zf a.val k.val b.val l.val).mp (congrArg (fun x : Domain E (J d I) => x.val) h)).1

theorem vertex_injective (hr : Rows d.S d.zf I κ) :
    Function.Injective (fun a => d.cl (vertex d ac κ a)) := by
  intro a b he
  obtain ⟨y,h⟩ := vertex_nonempty d ac κ a
  change d.cl (vertex d ac κ a) = d.cl (vertex d ac κ b) at he
  exact vertex_disjoint d ac hr h (he ▸ h)

/-- The fibre is specified by its checked row graph, then multiplied by
the singleton containing the greatest condition. -/
def vertexTest : Formula 5 :=
  .exists_ (.and (productAt 2 0 5)
    (.all ((Formula.member 0 1).iff
      (((Formula.member 1 6).and ((orderedPairAt 0 4 1).and (relAt 7 0 2))).exists_.exists_))))

theorem rowSet_spec (κ : M) (a : Domain E I) (x : M) :
    E x (rowSet d ac κ a) ↔ ∃ k i, E k (omega d.zf) ∧ IsOrderedPair E i a.val k ∧
      Rel E (nameGraph d (seqMap d ac κ)) i x := by
  rw [rowSet,image_mem d]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k.val,(key d a k).val,k.property,(isOrderedPair_iff d.zf _ _ _).mpr rfl,
      (nameGraph_spec d (seqMap d ac κ) (key d a k) _).mpr rfl⟩
  · rintro ⟨k,i,hk,h,he⟩
    obtain rfl := (isOrderedPair_iff d.zf _ _ _).mp h
    exact ⟨⟨k,hk⟩,((nameGraph_spec d (seqMap d ac κ) (key d a ⟨k,hk⟩) _).mp he).symm⟩

def vertexMap (κ : M) : DefinableNames d.code (vertex d ac κ) where
  arity := 3
  graph := vertexTest
  params := extend (omega d.zf) (params2 (nameGraph d (seqMap d ac κ)) (singleton d.zf d.top.val))
  graph_iff a c := by
    simp only [vertexTest,realize_exists,realize_and,realize_productAt,realize_iff,Realize,
      realize_orderedPairAt,realize_relAt]
    change (∃ L, IsProduct E c L (singleton d.zf d.top.val) ∧
      ∀ x, E x L ↔ ∃ k i, E k (omega d.zf) ∧ IsOrderedPair E i a.val k ∧
      Rel E (nameGraph d (seqMap d ac κ)) i x) ↔ _
    constructor
    · rintro ⟨L,he,hL⟩
      have e := d.zf.extensionality L (rowSet d ac κ a)
        (fun x => (hL x).trans (rowSet_spec d ac κ a x).symm)
      rw [e] at he
      exact (isProduct_iff_eq d.zf _ _ _).mp he
    · intro e
      exact ⟨_,(isProduct_iff_eq d.zf _ _ _).mpr e,rowSet_spec d ac κ a⟩

end
end Berkeley.WNames
