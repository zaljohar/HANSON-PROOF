import Boffa.InternalGenericRows

/-!
# Actual names for the manuscript's vertex families

The vertex A_x is the family of all rows r_(x,i), i in the actual κ.
Replacement collects their actual ground name codes and the product with
the condition set is a hereditary name. A fixed whole-code formula makes
the assignment x ↦ A_x available to the internal evaluation-graph machinery.
The full quotient vertices are nonempty, pairwise disjoint, and injectively
indexed by the ground members of I.
-/

namespace Boffa.InternalGenericVertices

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalChoice InternalRankReservoir
  InternalFullNameDecisions InternalGenericRows GroundNameMap GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

def IsVertexCode (E : M → M → Prop) (P κ t one x A : M) : Prop :=
  ∀ z : M, E z A ↔ ∃ c p i : M, E i κ ∧ IsOrderedPair E z c p ∧
    E p P ∧ IsRowCode E P κ t one x i c

/-- Slots `[A,x,κ,P,t,one]`. -/
def vertexCodeFormula : Formula 6 :=
  .all ((Formula.member 0 1).iff
    (((Formula.member 0 6).and ((orderedPairAt 3 2 1).and
      ((Formula.member 1 7).and (rowCodeAt 2 5 0 6 7 8 9)))).exists_.exists_.exists_))

@[simp] theorem realize_vertexCodeFormula (E : M → M → Prop) (env : Fin 6 → M) :
    Realize E vertexCodeFormula env ↔
      IsVertexCode E (env 3) (env 2) (env 4) (env 5) (env 1) (env 0) := by
  simp only [vertexCodeFormula, realize_iff, realize_exists, realize_and, Realize,
    realize_orderedPairAt, realize_rowCodeAt, IsVertexCode]
  rfl

def sixVars {n : ℕ} (a b c d e f : Fin n) : Fin 6 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (Fin.cases f Fin.elim0)))))

def vertexCodeAt {n : ℕ} (A x κ P t one : Fin n) : Formula n :=
  vertexCodeFormula.rename (sixVars A x κ P t one)

@[simp] theorem realize_vertexCodeAt (E : M → M → Prop) {n : ℕ}
    (A x κ P t one : Fin n) (env : Fin n → M) :
    Realize E (vertexCodeAt A x κ P t one) env ↔
      IsVertexCode E (env P) (env κ) (env t) (env one) (env x) (env A) := by
  simp only [vertexCodeAt, realize_rename, realize_vertexCodeFormula]
  rfl

theorem vertexCode_unique (hZF : ZFModel E) {P κ t one x A B : M}
    (hA : IsVertexCode E P κ t one x A) (hB : IsVertexCode E P κ t one x B) :
    A = B := hZF.extensionality A B (fun z => (hA z).trans (hB z).symm)

noncomputable def rowImage (hZF : ZFModel E) (hAC : Choice E) (I x : M) : M :=
  Classical.choose (exists_name_image hZF (rowDefinable hZF hAC I x))

theorem mem_rowImage (hZF : ZFModel E) (hAC : Choice E) (I x c : M) :
    E c (rowImage hZF hAC I x) ↔
      ∃ i : M, E i (kappa hZF hAC) ∧ (rowName hZF hAC I x i).val = c := by
  rw [rowImage, Classical.choose_spec (exists_name_image hZF (rowDefinable hZF hAC I x)) c]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.property, hi⟩
  · rintro ⟨i, hi, hc⟩
    exact ⟨⟨i, hi⟩, hc⟩

theorem rowImage_names (hZF : ZFModel E) (hAC : Choice E) (I x : M) :
    ∀ c : M, E c (rowImage hZF hAC I x) →
      InternalSetNames.IsName E (InternalManuscriptDecisions.forcing hZF hAC I).carrier c := by
  intro c hc
  obtain ⟨i, _, hi⟩ := (mem_rowImage hZF hAC I x c).mp hc
  exact hi ▸ (rowName hZF hAC I x i).property

/-- A_x is an actual name attaching every row child to every condition. -/
noncomputable def vertexName (hZF : ZFModel E) (hAC : Choice E) (I x : M) :
    Name hZF hAC I :=
  ⟨product hZF (rowImage hZF hAC I x) (InternalManuscriptDecisions.forcing hZF hAC I).carrier,
    InternalSetNames.name_product hZF (rowImage_names hZF hAC I x)⟩

theorem rel_vertexName (hZF : ZFModel E) (hAC : Choice E) (I x c p : M) :
    Rel E (vertexName hZF hAC I x).val c p ↔
      E p (InternalManuscriptDecisions.forcing hZF hAC I).carrier ∧
        ∃ i : M, E i (kappa hZF hAC) ∧ (rowName hZF hAC I x i).val = c := by
  change Rel E (product hZF (rowImage hZF hAC I x)
    (InternalManuscriptDecisions.forcing hZF hAC I).carrier) c p ↔ _
  rw [InternalSetNameQuotient.rel_product_iff hZF, mem_rowImage hZF hAC I x c]
  exact and_comm

theorem vertexName_isVertexCode (hZF : ZFModel E) (hAC : Choice E) (I x : M) :
    IsVertexCode E (InternalManuscriptDecisions.forcing hZF hAC I).carrier
      (kappa hZF hAC) (empty hZF) (InternalBitNames.one hZF) x
      (vertexName hZF hAC I x).val := by
  intro z
  constructor
  · intro hz
    obtain ⟨c, hc, p, hp, hpair⟩ := (mem_product hZF z (rowImage hZF hAC I x)
      (InternalManuscriptDecisions.forcing hZF hAC I).carrier).mp hz
    obtain ⟨i, hi, hci⟩ := (mem_rowImage hZF hAC I x c).mp hc
    exact ⟨c, p, i, hi, (isOrderedPair_iff hZF z c p).mpr hpair, hp,
      (rowCode_iff_eq hZF hAC I x i c).mpr hci.symm⟩
  · rintro ⟨c, p, i, hi, hpair, hp, hc⟩
    exact (mem_product hZF z (rowImage hZF hAC I x)
      (InternalManuscriptDecisions.forcing hZF hAC I).carrier).mpr
      ⟨c, (mem_rowImage hZF hAC I x c).mpr
        ⟨i, hi, ((rowCode_iff_eq hZF hAC I x i c).mp hc).symm⟩,
        p, hp, (isOrderedPair_iff hZF z c p).mp hpair⟩

theorem vertexCode_iff_eq (hZF : ZFModel E) (hAC : Choice E) (I x A : M) :
    IsVertexCode E (InternalManuscriptDecisions.forcing hZF hAC I).carrier
      (kappa hZF hAC) (empty hZF) (InternalBitNames.one hZF) x A ↔
      A = (vertexName hZF hAC I x).val :=
  ⟨fun h => vertexCode_unique hZF h (vertexName_isVertexCode hZF hAC I x),
    fun h => h.symm ▸ vertexName_isVertexCode hZF hAC I x⟩

/-- A fixed first-order assignment of vertex name codes on the whole ground I. -/
noncomputable def vertexDefinable (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    DefinableNames Subtype.val (fun x : Domain E I => vertexName hZF hAC I x.val) where
  arity := 4
  graph := vertexCodeAt 1 0 2 3 4 5
  params := extend (kappa hZF hAC)
    (extend (InternalManuscriptDecisions.forcing hZF hAC I).carrier
      (extend (empty hZF) (extend (InternalBitNames.one hZF) Fin.elim0)))
  graph_iff := by
    intro x A
    exact (realize_vertexCodeAt E 1 0 2 3 4 5 _).trans (vertexCode_iff_eq hZF hAC I x.val A)

noncomputable def vertexImage (hZF : ZFModel E) (hAC : Choice E) (I : M) : M :=
  Classical.choose (exists_name_image hZF (vertexDefinable hZF hAC I))

theorem mem_vertexImage (hZF : ZFModel E) (hAC : Choice E) (I A : M) :
    E A (vertexImage hZF hAC I) ↔
      ∃ x : Domain E I, (vertexName hZF hAC I x.val).val = A :=
  Classical.choose_spec (exists_name_image hZF (vertexDefinable hZF hAC I)) A

/-- The actual ground graph x ↦ the code of A_x. -/
noncomputable def vertexCodeGraph (hZF : ZFModel E) (hAC : Choice E) (I : M) : M :=
  graph hZF (vertexDefinable hZF hAC I).graph
    (vertexDefinable hZF hAC I).params I (vertexImage hZF hAC I)

theorem rel_vertexCodeGraph (hZF : ZFModel E) (hAC : Choice E) (I x A : M) :
    Rel E (vertexCodeGraph hZF hAC I) x A ↔
      E x I ∧ A = (vertexName hZF hAC I x).val := by
  rw [vertexCodeGraph, rel_graph]
  constructor
  · rintro ⟨hx, _, hφ⟩
    exact ⟨hx, ((vertexDefinable hZF hAC I).graph_iff ⟨x, hx⟩ A).mp hφ⟩
  · rintro ⟨hx, hA⟩
    exact ⟨hx, (mem_vertexImage hZF hAC I A).mpr ⟨⟨x, hx⟩, hA.symm⟩,
      ((vertexDefinable hZF hAC I).graph_iff ⟨x, hx⟩ A).mpr hA⟩

theorem vertexCodeGraph_function (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    IsFunction E (vertexCodeGraph hZF hAC I) I (vertexImage hZF hAC I) := by
  refine ⟨⟨graph_relation hZF _ _ _ _, ?_⟩, ?_⟩
  · intro x A B hxA hxB
    exact ((rel_vertexCodeGraph hZF hAC I x A).mp hxA).2.trans
      ((rel_vertexCodeGraph hZF hAC I x B).mp hxB).2.symm
  · intro x hx
    exact ⟨(vertexName hZF hAC I x).val,
      (rel_vertexCodeGraph hZF hAC I x _).mpr ⟨hx, rfl⟩⟩

noncomputable def vertex (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x : M) : Carrier (atomic hZF hAC I) G hG.filter :=
  nameClass (atomic hZF hAC I) G hG.filter (vertexName hZF hAC I x)

theorem member_vertex (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x : M) (z : Carrier (atomic hZF hAC I) G hG.filter) :
    relation (atomic hZF hAC I) G hG.filter z (vertex hZF hAC I G hG x) ↔
      ∃ i : M, E i (kappa hZF hAC) ∧ z = row hZF hAC I G hG x i := by
  obtain ⟨a, rfl⟩ := nameClass_surjective (atomic hZF hAC I) G hG.filter z
  refine (InternalNameInterpretation.generic_occurrence hZF
    (InternalManuscriptDecisions.forcing hZF hAC I) (orderGraph hZF hAC I)
    (order_representation hZF hAC I) G hG a (vertexName hZF hAC I x)).trans ?_
  constructor
  · rintro ⟨c, p, hcp, _, hac⟩
    obtain ⟨_, i, hi, hc⟩ := (rel_vertexName hZF hAC I x c.val p.val).mp hcp
    have hc' : rowName hZF hAC I x i = c := Subtype.ext hc
    exact ⟨i, hi, hac.trans (congrArg (nameClass (atomic hZF hAC I) G hG.filter) hc'.symm)⟩
  · rintro ⟨i, hi, hai⟩
    obtain ⟨p, hpG⟩ := hG.filter.nonempty
    exact ⟨rowName hZF hAC I x i, p,
      (rel_vertexName hZF hAC I x _ p.val).mpr ⟨p.property, i, hi, rfl⟩, hpG, hai⟩

theorem row_mem_vertex (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x : M) {i : M} (hi : E i (kappa hZF hAC)) :
    relation (atomic hZF hAC I) G hG.filter
      (row hZF hAC I G hG x i) (vertex hZF hAC I G hG x) :=
  (member_vertex hZF hAC I G hG x _).mpr ⟨i, hi, rfl⟩

theorem vertex_nonempty (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x : M) : ∃ z, relation (atomic hZF hAC I) G hG.filter z (vertex hZF hAC I G hG x) := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses hZF hAC
  exact ⟨row hZF hAC I G hG x (empty hZF), row_mem_vertex hZF hAC I G hG x
    (InternalForcingCardinals.witnesses_nonempty_bound hZF hw)⟩

/-- Common members of two vertex families force equality of their ground indices. -/
theorem vertex_common_member (hZF : ZFModel E) (hAC : Choice E) {I : M}
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    {x y : M} (hx : E x I) (hy : E y I)
    {z : Carrier (atomic hZF hAC I) G hG.filter}
    (hzx : relation (atomic hZF hAC I) G hG.filter z (vertex hZF hAC I G hG x))
    (hzy : relation (atomic hZF hAC I) G hG.filter z (vertex hZF hAC I G hG y)) : x = y := by
  obtain ⟨i, hi, hzi⟩ := (member_vertex hZF hAC I G hG x z).mp hzx
  obtain ⟨j, hj, hzj⟩ := (member_vertex hZF hAC I G hG y z).mp hzy
  exact ((row_eq_iff hZF hAC G hG hx hi hy hj).mp (hzi.symm.trans hzj)).1

theorem vertex_disjoint (hZF : ZFModel E) (hAC : Choice E) {I : M}
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    {x y : M} (hx : E x I) (hy : E y I) (hne : x ≠ y) :
    ¬ ∃ z, relation (atomic hZF hAC I) G hG.filter z (vertex hZF hAC I G hG x) ∧
      relation (atomic hZF hAC I) G hG.filter z (vertex hZF hAC I G hG y) := by
  rintro ⟨z, hzx, hzy⟩
  exact hne (vertex_common_member hZF hAC G hG hx hy hzx hzy)

theorem vertex_eq_iff (hZF : ZFModel E) (hAC : Choice E) {I : M}
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    {x y : M} (hx : E x I) (hy : E y I) :
    vertex hZF hAC I G hG x = vertex hZF hAC I G hG y ↔ x = y := by
  constructor
  · intro heq
    obtain ⟨z, hzx⟩ := vertex_nonempty hZF hAC I G hG x
    exact vertex_common_member hZF hAC G hG hx hy hzx (heq ▸ hzx)
  · rintro rfl
    rfl

theorem vertex_injective (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G) :
    Function.Injective (fun x : Domain E I => vertex hZF hAC I G hG x.val) := by
  intro x y hxy
  exact Subtype.ext ((vertex_eq_iff hZF hAC G hG x.property y.property).mp hxy)

end Boffa.InternalGenericVertices
