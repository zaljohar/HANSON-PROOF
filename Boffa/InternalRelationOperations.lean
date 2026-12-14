import Boffa.InternalFunctions

/-!
# Actual bounded definable graphs, ranges, and composition

A pure-membership formula defines a relation by Separation inside an actual
internal Cartesian product. The formula-to-graph construction includes its
ordered-pair coding and proves exact membership and typing. Only genuine
first-order Separation is used; no arbitrary-predicate comprehension callback
is introduced.

Ranges and composites are actual ground objects obtained from this bounded
construction. Their function and injection properties are proved internally
for an arbitrary ZF membership structure, including externally ill-founded
or omega-nonstandard ones.
-/

namespace Boffa.InternalRelationOperations

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions

universe u
variable {M : Type u} {E : M → M → Prop}

/-- In the graph-membership context `[y,x,z,params]`, give the defining
binary formula its required context `[x,y,params]`. -/
def graphVariables (n : ℕ) : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ))

/-- A candidate graph element is a pair of witnesses satisfying the given
actual binary formula. The surrounding product supplies their bounds. -/
def graphMemberFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 1) :=
  ((orderedPairAt 2 1 0).and (φ.rename (graphVariables n))).exists_.exists_

theorem graph_valuation {n : ℕ} (z x y : M) (params : Fin n → M) :
    (fun i => extend y (extend x (extend z params)) (graphVariables n i)) =
      extend x (extend y params) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) j <;> rfl

theorem realize_graphMemberFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (z : M) :
    Realize E (graphMemberFormula φ) (extend z params) ↔
      ∃ x y : M, IsOrderedPair E z x y ∧ Realize E φ (extend x (extend y params)) := by
  simp only [graphMemberFormula, realize_exists, realize_and, realize_orderedPairAt,
    realize_rename, graph_valuation]
  rfl

/-- The graph exists as an actual ground object, constructed by Separation
inside the actual product. Pair injectivity proves its exact relation. -/
theorem exists_graph (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (A B : M) :
    ∃ r : M, IsRelation E r A B ∧ ∀ x y : M,
      Rel E r x y ↔ E x A ∧ E y B ∧ Realize E φ (extend x (extend y params)) := by
  obtain ⟨r, hr⟩ := hZF.separation n (graphMemberFormula φ) params (product hZF A B)
  have hmem : ∀ z : M, E z r ↔ E z (product hZF A B) ∧
      ∃ x y : M, IsOrderedPair E z x y ∧ Realize E φ (extend x (extend y params)) := by
    intro z
    exact (hr z).trans (and_congr_right (fun _ => realize_graphMemberFormula E φ params z))
  have hrel : IsRelation E r A B :=
    (relation_iff_subset_product hZF r A B).mpr (fun z hz => ((hmem z).mp hz).1)
  refine ⟨r, hrel, ?_⟩
  intro x y
  constructor
  · intro hxy
    have htyped := rel_typed hZF hrel hxy
    obtain ⟨_, a, b, hpair, hab⟩ :=
      (hmem (orderedPair hZF x y)).mp ((rel_iff_mem_orderedPair hZF r x y).mp hxy)
    obtain ⟨hxa, hyb⟩ := (orderedPair_eq_iff hZF x y a b).mp
      ((isOrderedPair_iff hZF (orderedPair hZF x y) a b).mp hpair)
    refine ⟨htyped.1, htyped.2, ?_⟩
    simpa only [hxa, hyb] using hab
  · rintro ⟨hx, hy, hφ⟩
    apply (rel_iff_mem_orderedPair hZF r x y).mpr
    apply (hmem (orderedPair hZF x y)).mpr
    exact ⟨(mem_product hZF _ A B).mpr ⟨x, hx, y, hy, rfl⟩,
      x, y, (isOrderedPair_iff hZF _ x y).mpr rfl, hφ⟩

noncomputable def graph (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (A B : M) : M :=
  Classical.choose (exists_graph hZF φ params A B)

theorem graph_relation (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (A B : M) :
    IsRelation E (graph hZF φ params A B) A B :=
  (Classical.choose_spec (exists_graph hZF φ params A B)).1

theorem rel_graph (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (A B x y : M) :
    Rel E (graph hZF φ params A B) x y ↔
      E x A ∧ E y B ∧ Realize E φ (extend x (extend y params)) :=
  (Classical.choose_spec (exists_graph hZF φ params A B)).2 x y

/-- Semantic functionality on the bounded formula yields functionality of
the actually constructed graph. -/
theorem graph_partialFunction (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (A B : M)
    (hfunctional : ∀ x y z : M, E x A → E y B → E z B →
      Realize E φ (extend x (extend y params)) →
      Realize E φ (extend x (extend z params)) → y = z) :
    IsPartialFunction E (graph hZF φ params A B) A B := by
  refine ⟨graph_relation hZF φ params A B, ?_⟩
  intro x y z hxy hxz
  have hy := (rel_graph hZF φ params A B x y).mp hxy
  have hz := (rel_graph hZF φ params A B x z).mp hxz
  exact hfunctional x y z hy.1 hy.2.1 hz.2.1 hy.2.2 hz.2.2

theorem graph_function (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (A B : M)
    (hfunctional : ∀ x y z : M, E x A → E y B → E z B →
      Realize E φ (extend x (extend y params)) →
      Realize E φ (extend x (extend z params)) → y = z)
    (htotal : ∀ x : M, E x A → ∃ y : M,
      E y B ∧ Realize E φ (extend x (extend y params))) :
    IsFunction E (graph hZF φ params A B) A B := by
  refine ⟨graph_partialFunction hZF φ params A B hfunctional, ?_⟩
  intro x hx
  obtain ⟨y, hy, hφ⟩ := htotal x hx
  exact ⟨y, (rel_graph hZF φ params A B x y).mpr ⟨hx, hy, hφ⟩⟩

/-- A bounded unique-value property is enough to construct an actual
internal function, rather than merely an external choice function. -/
theorem graph_function_of_unique (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (A B : M)
    (hunique : ∀ x : M, E x A → ∃! y : M,
      E y B ∧ Realize E φ (extend x (extend y params))) :
    IsFunction E (graph hZF φ params A B) A B := by
  apply graph_function hZF φ params A B
  · intro x y z hx hy hz hxy hxz
    obtain ⟨w, _, hw⟩ := hunique x hx
    exact (hw y ⟨hy, hxy⟩).trans (hw z ⟨hz, hxz⟩).symm
  · intro x hx
    obtain ⟨y, hy, _⟩ := hunique x hx
    exact ⟨y, hy⟩

theorem graph_injection (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (A B : M)
    (hfunctional : ∀ x y z : M, E x A → E y B → E z B →
      Realize E φ (extend x (extend y params)) →
      Realize E φ (extend x (extend z params)) → y = z)
    (htotal : ∀ x : M, E x A → ∃ y : M,
      E y B ∧ Realize E φ (extend x (extend y params)))
    (hinjective : ∀ x y z : M, E x A → E y A → E z B →
      Realize E φ (extend x (extend z params)) →
      Realize E φ (extend y (extend z params)) → x = y) :
    IsInjection E (graph hZF φ params A B) A B := by
  refine ⟨graph_function hZF φ params A B hfunctional htotal, ?_⟩
  intro x y z hxz hyz
  have hx := (rel_graph hZF φ params A B x z).mp hxz
  have hy := (rel_graph hZF φ params A B y z).mp hyz
  exact hinjective x y z hx.1 hy.1 hx.2.1 hx.2.2 hy.2.2

/-- Slots `[y,f]`: some input is related by f to y. -/
def rangeMemberFormula : Formula 2 := (relAt 2 0 1).exists_

theorem realize_rangeMemberFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E rangeMemberFormula env ↔ ∃ x : M, Rel E (env 1) x (env 0) := by
  simp only [rangeMemberFormula, realize_exists, realize_relAt]
  rfl

/-- The range restricted to the supplied output bound is an actual set. -/
theorem exists_range (hZF : ZFModel E) (f B : M) :
    ∃ R : M, ∀ y : M, E y R ↔ E y B ∧ ∃ x : M, Rel E f x y := by
  obtain ⟨R, hR⟩ := hZF.separation 1 rangeMemberFormula (extend f Fin.elim0) B
  refine ⟨R, ?_⟩
  intro y
  exact (hR y).trans (and_congr_right (fun _ => realize_rangeMemberFormula E _))

noncomputable def range (hZF : ZFModel E) (f B : M) : M :=
  Classical.choose (exists_range hZF f B)

theorem mem_range (hZF : ZFModel E) (y f B : M) :
    E y (range hZF f B) ↔ E y B ∧ ∃ x : M, Rel E f x y :=
  Classical.choose_spec (exists_range hZF f B) y

theorem range_subset (hZF : ZFModel E) (f B : M) :
    Subset E (range hZF f B) B := fun y hy => ((mem_range hZF y f B).mp hy).1

/-- The full range predicate, interpreted solely by ground membership. -/
def IsRange (E : M → M → Prop) (R f : M) : Prop :=
  ∀ y : M, E y R ↔ ∃ x : M, Rel E f x y

theorem isRange_range (hZF : ZFModel E) {f A B : M}
    (hf : IsRelation E f A B) : IsRange E (range hZF f B) f := by
  intro y
  rw [mem_range hZF y f B]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, hxy⟩
    exact ⟨(rel_typed hZF hf hxy).2, x, hxy⟩

theorem mem_range_typed (hZF : ZFModel E) {f A B : M}
    (hf : IsRelation E f A B) (y : M) :
    E y (range hZF f B) ↔ ∃ x : M, E x A ∧ Rel E f x y := by
  rw [isRange_range hZF hf y]
  constructor
  · rintro ⟨x, hxy⟩
    exact ⟨x, (rel_typed hZF hf hxy).1, hxy⟩
  · rintro ⟨x, _, hxy⟩
    exact ⟨x, hxy⟩

theorem rel_mem_range (hZF : ZFModel E) {f A B x y : M}
    (hf : IsRelation E f A B) (hxy : Rel E f x y) : E y (range hZF f B) :=
  (mem_range hZF y f B).mpr ⟨(rel_typed hZF hf hxy).2, x, hxy⟩

/-- A function is still a function when its target is restricted to its
constructed actual range. -/
theorem function_to_range (hZF : ZFModel E) {f A B : M}
    (hf : IsFunction E f A B) : IsFunction E f A (range hZF f B) := by
  refine ⟨⟨?_, hf.1.2⟩, hf.2⟩
  intro z hz
  obtain ⟨x, hx, y, hy, hpair⟩ := hf.1.1 z hz
  exact ⟨x, hx, y, (mem_range hZF y f B).mpr ⟨hy, x, z, hpair, hz⟩, hpair⟩

theorem injection_to_range (hZF : ZFModel E) {f A B : M}
    (hf : IsInjection E f A B) : IsInjection E f A (range hZF f B) :=
  ⟨function_to_range hZF hf.1, hf.2⟩

/-- Slots `[x,z,f,g]`: an intermediate object witnesses the composition. -/
def compositionFormula : Formula 4 :=
  ((relAt 3 1 0).and (relAt 4 0 2)).exists_

theorem realize_compositionFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E compositionFormula env ↔
      ∃ y : M, Rel E (env 2) (env 0) y ∧ Rel E (env 3) y (env 1) := by
  simp only [compositionFormula, realize_exists, realize_and, realize_relAt]
  rfl

/-- The actual internally bounded relational composite, with f first and
then g. The intermediate bound is needed only by its typing proofs. -/
noncomputable def compose (hZF : ZFModel E) (f g A C : M) : M :=
  graph hZF compositionFormula (params2 f g) A C

theorem compose_relation (hZF : ZFModel E) (f g A C : M) :
    IsRelation E (compose hZF f g A C) A C :=
  graph_relation hZF compositionFormula (params2 f g) A C

theorem rel_compose_raw (hZF : ZFModel E) (f g A C x z : M) :
    Rel E (compose hZF f g A C) x z ↔
      E x A ∧ E z C ∧ ∃ y : M, Rel E f x y ∧ Rel E g y z := by
  rw [compose, rel_graph]
  exact and_congr_right (fun _ => and_congr_right (fun _ => realize_compositionFormula E _))

/-- For typed relations the endpoint bounds follow from the witnesses,
so the constructed composite has the exact ordinary composition relation. -/
theorem rel_compose (hZF : ZFModel E) {f g A B C : M}
    (hf : IsRelation E f A B) (hg : IsRelation E g B C) (x z : M) :
    Rel E (compose hZF f g A C) x z ↔ ∃ y : M, Rel E f x y ∧ Rel E g y z := by
  rw [rel_compose_raw hZF f g A C x z]
  constructor
  · exact fun h => h.2.2
  · rintro ⟨y, hxy, hyz⟩
    exact ⟨(rel_typed hZF hf hxy).1, (rel_typed hZF hg hyz).2, y, hxy, hyz⟩

theorem function_compose (hZF : ZFModel E) {f g A B C : M}
    (hf : IsFunction E f A B) (hg : IsFunction E g B C) :
    IsFunction E (compose hZF f g A C) A C := by
  refine ⟨⟨compose_relation hZF f g A C, ?_⟩, ?_⟩
  · intro x y z hxy hxz
    obtain ⟨a, hxa, hay⟩ := (rel_compose hZF hf.1.1 hg.1.1 x y).mp hxy
    obtain ⟨b, hxb, hbz⟩ := (rel_compose hZF hf.1.1 hg.1.1 x z).mp hxz
    have hab := hf.1.2 x a b hxa hxb
    subst b
    exact hg.1.2 a y z hay hbz
  · intro x hx
    obtain ⟨y, hxy⟩ := hf.2 x hx
    obtain ⟨z, hyz⟩ := hg.2 y (rel_typed hZF hf.1.1 hxy).2
    exact ⟨z, (rel_compose hZF hf.1.1 hg.1.1 x z).mpr ⟨y, hxy, hyz⟩⟩

theorem injection_compose (hZF : ZFModel E) {f g A B C : M}
    (hf : IsInjection E f A B) (hg : IsInjection E g B C) :
    IsInjection E (compose hZF f g A C) A C := by
  refine ⟨function_compose hZF hf.1 hg.1, ?_⟩
  intro x y z hxz hyz
  obtain ⟨a, hxa, haz⟩ := (rel_compose hZF hf.1.1.1 hg.1.1.1 x z).mp hxz
  obtain ⟨b, hyb, hbz⟩ := (rel_compose hZF hf.1.1.1 hg.1.1.1 y z).mp hyz
  have hab := hg.2 a b z haz hbz
  subst b
  exact hf.2 x y a hxa hyb

end Boffa.InternalRelationOperations
