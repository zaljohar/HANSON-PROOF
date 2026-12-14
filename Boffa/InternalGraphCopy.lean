import Boffa.InternalWellOrdering

/-!
# Actual copies of set-coded colored graphs

The edge and color relations are separated from actual products using fixed
pure-membership formulas. A supplied actual bijection transports the graph;
the full-name forcing construction supplies that bijection in a later module.
No external graph relation is substituted for an internal set.
-/

namespace Boffa.InternalGraphCopy

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalWellOrdering

universe u
variable {M : Type u} {E : M → M → Prop}

def EdgeImage (E : M → M → Prop) (f R x y : M) : Prop :=
  ∃ a b : M, Rel E f a x ∧ Rel E f b y ∧ Rel E R a b

/-- Slots `[x,y,f,R]`; under binders they are `[b,a,x,y,f,R]`. -/
def edgeFormula : Formula 4 :=
  ((relAt 4 1 2).and ((relAt 4 0 3).and (relAt 5 1 0))).exists_.exists_

@[simp] theorem realize_edgeFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E edgeFormula env ↔ EdgeImage E (env 2) (env 3) (env 0) (env 1) := by
  simp only [edgeFormula, realize_exists, realize_and, realize_relAt, EdgeImage]
  rfl

noncomputable def edges (hZF : ZFModel E) (f R V : M) : M :=
  graph hZF edgeFormula (params2 f R) V V

theorem edges_relation (hZF : ZFModel E) (f R V : M) :
    IsRelation E (edges hZF f R V) V V :=
  graph_relation hZF edgeFormula (params2 f R) V V

theorem rel_edges (hZF : ZFModel E) {f I V : M}
    (hf : IsRelation E f I V) (R x y : M) :
    Rel E (edges hZF f R V) x y ↔ EdgeImage E f R x y := by
  rw [edges, rel_graph, realize_edgeFormula]
  change (E x V ∧ E y V ∧ EdgeImage E f R x y) ↔ _
  constructor
  · exact fun h => h.2.2
  · intro h
    obtain ⟨a, b, hax, hby, hab⟩ := h
    exact ⟨(rel_typed hZF hf hax).2, (rel_typed hZF hf hby).2, a, b, hax, hby, hab⟩

theorem edge_preserved (hZF : ZFModel E) {f I V a b x y : M}
    (hf : IsInjection E f I V) (R : M) (hax : Rel E f a x) (hby : Rel E f b y) :
    Rel E (edges hZF f R V) x y ↔ Rel E R a b := by
  rw [rel_edges hZF hf.1.1.1]
  constructor
  · rintro ⟨a', b', hax', hby', hab⟩
    have ha := hf.2 a' a x hax' hax
    have hb := hf.2 b' b y hby' hby
    simpa only [ha, hb] using hab
  · intro hab
    exact ⟨a, b, hax, hby, hab⟩

def ColorImage (E : M → M → Prop) (f C x c : M) : Prop :=
  ∃ a : M, Rel E f a x ∧ Rel E C a c

def colorFormula : Formula 4 :=
  ((relAt 3 0 1).and (relAt 4 0 2)).exists_

@[simp] theorem realize_colorFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E colorFormula env ↔ ColorImage E (env 2) (env 3) (env 0) (env 1) := by
  simp only [colorFormula, realize_exists, realize_and, realize_relAt, ColorImage]
  rfl

noncomputable def colors (hZF : ZFModel E) (f C V L : M) : M :=
  graph hZF colorFormula (params2 f C) V L

theorem colors_relation (hZF : ZFModel E) (f C V L : M) :
    IsRelation E (colors hZF f C V L) V L :=
  graph_relation hZF colorFormula (params2 f C) V L

theorem rel_colors (hZF : ZFModel E) {f C I V L : M}
    (hf : IsRelation E f I V) (hC : IsRelation E C I L) (x c : M) :
    Rel E (colors hZF f C V L) x c ↔ ColorImage E f C x c := by
  rw [colors, rel_graph, realize_colorFormula]
  change (E x V ∧ E c L ∧ ColorImage E f C x c) ↔ _
  constructor
  · exact fun h => h.2.2
  · intro h
    obtain ⟨a, hax, hac⟩ := h
    exact ⟨(rel_typed hZF hf hax).2, (rel_typed hZF hC hac).2, a, hax, hac⟩

theorem color_preserved (hZF : ZFModel E) {f C I V L a x : M}
    (hf : IsInjection E f I V) (hC : IsRelation E C I L)
    (hax : Rel E f a x) (c : M) :
    Rel E (colors hZF f C V L) x c ↔ Rel E C a c := by
  rw [rel_colors hZF hf.1.1.1 hC]
  constructor
  · rintro ⟨a', hax', hac⟩
    exact (hf.2 a' a x hax' hax) ▸ hac
  · intro hac
    exact ⟨a, hax, hac⟩

theorem colors_function (hZF : ZFModel E) {f C I V L : M}
    (hf : IsBijection E f I V) (hC : IsFunction E C I L) :
    IsFunction E (colors hZF f C V L) V L := by
  have hfr := hf.1.1.1.1
  refine ⟨⟨colors_relation hZF f C V L, ?_⟩, ?_⟩
  · intro x c d hxc hxd
    obtain ⟨a, hax, hac⟩ := (rel_colors hZF hfr hC.1.1 x c).mp hxc
    obtain ⟨b, hbx, hbd⟩ := (rel_colors hZF hfr hC.1.1 x d).mp hxd
    have hab := hf.1.2 a b x hax hbx
    subst b
    exact hC.1.2 a c d hac hbd
  · intro x hx
    obtain ⟨a, hax⟩ := hf.2 x hx
    obtain ⟨c, hac⟩ := hC.2 a (rel_typed hZF hfr hax).1
    exact ⟨c, (rel_colors hZF hfr hC.1.1 x c).mpr ⟨a, hax, hac⟩⟩

/-- The manuscript's nested ordered-pair code for vertex, edge and color sets. -/
noncomputable def graphCode (hZF : ZFModel E) (V R C : M) : M :=
  orderedPair hZF V (orderedPair hZF R C)

theorem graphCode_eq_iff (hZF : ZFModel E) (V R C V' R' C' : M) :
    graphCode hZF V R C = graphCode hZF V' R' C' ↔ V = V' ∧ R = R' ∧ C = C' := by
  simp only [graphCode, orderedPair_eq_iff]

/-- All copied data are actual objects of the same membership structure. -/
theorem exists_graph_copy (hZF : ZFModel E) {I R C L f V : M}
    (hf : IsBijection E f I V) (hC : IsFunction E C I L) :
    ∃ R' C' A : M, IsRelation E R' V V ∧ IsFunction E C' V L ∧
      A = graphCode hZF V R' C' ∧
      (∀ a b x y, Rel E f a x → Rel E f b y → (Rel E R' x y ↔ Rel E R a b)) ∧
      (∀ a x c, Rel E f a x → (Rel E C' x c ↔ Rel E C a c)) := by
  refine ⟨edges hZF f R V, colors hZF f C V L,
    graphCode hZF V (edges hZF f R V) (colors hZF f C V L),
    edges_relation hZF f R V, colors_function hZF hf hC, rfl, ?_, ?_⟩
  · intro a b x y hax hby
    exact edge_preserved hZF hf.1 R hax hby
  · intro a x c hax
    exact color_preserved hZF hf.1 hC.1.1 hax c

end Boffa.InternalGraphCopy
