import Boffa.InternalFunctionFormulas

/-!
# Actual internal products and partial-function graphs

All objects constructed here belong to an arbitrary membership structure
satisfying the displayed ZF axioms. Cartesian products are separated from
the internal double power set of a binary union. Partial-function carriers
are separated from the internal power set of that product. Domains are
separated from a specified ground bound.

These are actual uses of the ground structure's set-existence axioms and
first-order schemes. No ambient `ZFSet`, externally well-founded membership,
or arbitrary-predicate Separation is used.
-/

namespace Boffa.InternalFunctions

open MembershipLanguage InternalSets InternalFunctionFormulas

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The two fixed parameters in the product and partial-function formulas. -/
def params2 (A B : M) : Fin 2 → M := extend A (extend B Fin.elim0)

/-- Under the two existential binders the context is `[y,x,z,A,B]`. -/
def productPairVariables : Fin 3 → Fin 5 :=
  Fin.cases 2 (Fin.cases 1 (Fin.cases 0 Fin.elim0))

/-- The actual formula `∃ x ∈ A, ∃ y ∈ B, z = ⟨x,y⟩` in the pure
membership language, using the proved ordered-pair formula. -/
def productMemberFormula : Formula 3 :=
  ((Formula.member (n := 4) 0 2).and
    (((Formula.member (n := 5) 0 4).and
      (orderedPairFormula.rename productPairVariables)).exists_)).exists_

theorem realize_productMemberFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E productMemberFormula env ↔
      ∃ x : M, E x (env 1) ∧ ∃ y : M, E y (env 2) ∧
        IsOrderedPair E (env 0) x y := by
  simp only [productMemberFormula, realize_exists, realize_and, realize_rename,
    realize_orderedPairFormula]
  rfl

/-- Every intended ordered pair lies in the internal double power-set
bound. This proves the bound needed by the Separation construction. -/
theorem orderedPair_mem_bound (hZF : ZFModel E) {x y A B : M}
    (hx : E x A) (hy : E y B) :
    E (orderedPair hZF x y) (power hZF (power hZF (binaryUnion hZF A B))) := by
  apply (mem_power hZF _ _).mpr
  intro t ht
  rcases (mem_orderedPair hZF t x y).mp ht with ht | ht
  · subst t
    apply (mem_power hZF _ _).mpr
    intro z hz
    have hzx := (mem_singleton hZF z x).mp hz
    subst z
    exact (mem_binaryUnion hZF x A B).mpr (Or.inl hx)
  · subst t
    apply (mem_power hZF _ _).mpr
    intro z hz
    rcases (mem_pair hZF z x y).mp hz with hz | hz
    · subst z
      exact (mem_binaryUnion hZF x A B).mpr (Or.inl hx)
    · subst z
      exact (mem_binaryUnion hZF y A B).mpr (Or.inr hy)

/-- Cartesian-product existence is derived by actual internal Separation. -/
theorem exists_product (hZF : ZFModel E) (A B : M) :
    ∃ C : M, ∀ z : M, E z C ↔
      ∃ x : M, E x A ∧ ∃ y : M, E y B ∧ z = orderedPair hZF x y := by
  obtain ⟨C, hC⟩ := hZF.separation 2 productMemberFormula (params2 A B)
    (power hZF (power hZF (binaryUnion hZF A B)))
  refine ⟨C, ?_⟩
  intro z
  rw [hC z, realize_productMemberFormula]
  change (_ ∧ ∃ x : M, E x A ∧ ∃ y : M, E y B ∧ IsOrderedPair E z x y) ↔ _
  constructor
  · rintro ⟨_, x, hx, y, hy, hz⟩
    exact ⟨x, hx, y, hy, (isOrderedPair_iff hZF z x y).mp hz⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨orderedPair_mem_bound hZF hx hy, x, hx, y, hy,
      (isOrderedPair_iff hZF _ x y).mpr rfl⟩

noncomputable def product (hZF : ZFModel E) (A B : M) : M :=
  Classical.choose (exists_product hZF A B)

theorem mem_product (hZF : ZFModel E) (z A B : M) :
    E z (product hZF A B) ↔
      ∃ x : M, E x A ∧ ∃ y : M, E y B ∧ z = orderedPair hZF x y :=
  Classical.choose_spec (exists_product hZF A B) z

/-- The raw relation formula refers exactly to membership of the actual
internal Kuratowski pair. -/
theorem rel_iff_mem_orderedPair (hZF : ZFModel E) (f x y : M) :
    Rel E f x y ↔ E (orderedPair hZF x y) f := by
  constructor
  · rintro ⟨z, hz, hzf⟩
    exact ((isOrderedPair_iff hZF z x y).mp hz) ▸ hzf
  · intro h
    exact ⟨orderedPair hZF x y, (isOrderedPair_iff hZF _ x y).mpr rfl, h⟩

/-- Being a typed internal relation is equivalent to inclusion in the
constructed product. -/
theorem relation_iff_subset_product (hZF : ZFModel E) (f A B : M) :
    IsRelation E f A B ↔ Subset E f (product hZF A B) := by
  constructor
  · intro hf z hz
    obtain ⟨x, hx, y, hy, hpair⟩ := hf z hz
    exact (mem_product hZF z A B).mpr
      ⟨x, hx, y, hy, (isOrderedPair_iff hZF z x y).mp hpair⟩
  · intro hf z hz
    obtain ⟨x, hx, y, hy, hpair⟩ := (mem_product hZF z A B).mp (hf z hz)
    exact ⟨x, hx, y, hy, (isOrderedPair_iff hZF z x y).mpr hpair⟩

/-- Every related input and output belongs to the indicated internal
carrier sets. Pair injectivity is proved from the ground set operations. -/
theorem rel_typed (hZF : ZFModel E) {f A B x y : M}
    (hf : IsRelation E f A B) (hxy : Rel E f x y) : E x A ∧ E y B := by
  obtain ⟨z, hzxy, hzf⟩ := hxy
  obtain ⟨a, ha, b, hb, hzab⟩ := hf z hzf
  have heq : orderedPair hZF x y = orderedPair hZF a b :=
    ((isOrderedPair_iff hZF z x y).mp hzxy).symm.trans
      ((isOrderedPair_iff hZF z a b).mp hzab)
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hZF x y a b).mp heq
  exact ⟨ha, hb⟩

/-- The internal carrier of all partial-function graphs exists by Separation
inside the power set of the constructed product. -/
theorem exists_allPartialFunctions (hZF : ZFModel E) (A B : M) :
    ∃ C : M, ∀ f : M, E f C ↔ IsPartialFunction E f A B := by
  obtain ⟨C, hC⟩ := hZF.separation 2 partialFunctionFormula (params2 A B)
    (power hZF (product hZF A B))
  refine ⟨C, ?_⟩
  intro f
  rw [hC f, realize_partialFunctionFormula]
  change (E f (power hZF (product hZF A B)) ∧ IsPartialFunction E f A B) ↔ _
  constructor
  · exact fun h => h.2
  · intro hf
    exact ⟨(mem_power hZF f _).mpr ((relation_iff_subset_product hZF f A B).mp hf.1), hf⟩

noncomputable def allPartialFunctions (hZF : ZFModel E) (A B : M) : M :=
  Classical.choose (exists_allPartialFunctions hZF A B)

theorem mem_allPartialFunctions (hZF : ZFModel E) (f A B : M) :
    E f (allPartialFunctions hZF A B) ↔ IsPartialFunction E f A B :=
  Classical.choose_spec (exists_allPartialFunctions hZF A B) f

/-- The context after binding the output is `[y,x,f]`. -/
def domainVariables : Fin 3 → Fin 3 :=
  Fin.cases 2 (Fin.cases 1 (Fin.cases 0 Fin.elim0))

/-- The pure-membership formula saying that the candidate input has an
output in the specified graph. Its free context is `[x,f]`. -/
def domainMemberFormula : Formula 2 :=
  (relFormula.rename domainVariables).exists_

theorem realize_domainMemberFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E domainMemberFormula env ↔ ∃ y : M, Rel E (env 1) (env 0) y := by
  simp only [domainMemberFormula, realize_exists, realize_rename, realize_relFormula]
  rfl

/-- The domain restricted to an internal input bound is produced by
Separation. The graph need not be functional for this construction. -/
theorem exists_domain (hZF : ZFModel E) (f A : M) :
    ∃ d : M, ∀ x : M, E x d ↔ E x A ∧ ∃ y : M, Rel E f x y := by
  obtain ⟨d, hd⟩ := hZF.separation 1 domainMemberFormula (extend f Fin.elim0) A
  refine ⟨d, ?_⟩
  intro x
  exact (hd x).trans (and_congr_right (fun _ => realize_domainMemberFormula E _))

noncomputable def domain (hZF : ZFModel E) (f A : M) : M :=
  Classical.choose (exists_domain hZF f A)

theorem mem_domain (hZF : ZFModel E) (x f A : M) :
    E x (domain hZF f A) ↔ E x A ∧ ∃ y : M, Rel E f x y :=
  Classical.choose_spec (exists_domain hZF f A) x

/-- A bound containing every input makes the restricted construction the
full internal domain. -/
theorem isDomain_domain_of_bound (hZF : ZFModel E) (f A : M)
    (hbound : ∀ x y : M, Rel E f x y → E x A) :
    IsDomain E (domain hZF f A) f := by
  intro x
  rw [mem_domain hZF]
  constructor
  · exact fun h => h.2
  · rintro ⟨y, hxy⟩
    exact ⟨hbound x y hxy, y, hxy⟩

theorem isDomain_domain (hZF : ZFModel E) {f A B : M}
    (hf : IsRelation E f A B) : IsDomain E (domain hZF f A) f :=
  isDomain_domain_of_bound hZF f A (fun _ _ hxy => (rel_typed hZF hf hxy).1)

/-- Internal domains are unique by the structure's Extensionality axiom. -/
theorem domain_unique (hZF : ZFModel E) {d e f : M}
    (hd : IsDomain E d f) (he : IsDomain E e f) : d = e := by
  apply hZF.extensionality
  intro x
  exact (hd x).trans (he x).symm

/-- Typed graphs are determined by their related input/output pairs. -/
theorem graph_ext (hZF : ZFModel E) {f g A B C D : M}
    (hf : IsRelation E f A B) (hg : IsRelation E g C D)
    (hrel : ∀ x y : M, Rel E f x y ↔ Rel E g x y) : f = g := by
  apply hZF.extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨x, _, y, _, hpair⟩ := hf z hz
    have hm := (rel_iff_mem_orderedPair hZF g x y).mp ((hrel x y).mp ⟨z, hpair, hz⟩)
    exact ((isOrderedPair_iff hZF z x y).mp hpair).symm ▸ hm
  · intro hz
    obtain ⟨x, _, y, _, hpair⟩ := hg z hz
    have hm := (rel_iff_mem_orderedPair hZF f x y).mp ((hrel x y).mpr ⟨z, hpair, hz⟩)
    exact ((isOrderedPair_iff hZF z x y).mp hpair).symm ▸ hm

@[simp]
theorem not_rel_empty (hZF : ZFModel E) (x y : M) :
    ¬ Rel E (empty hZF) x y := by
  rintro ⟨z, _, hz⟩
  exact mem_empty hZF z hz

/-- The actual ground empty set is a partial-function graph between any
two specified ground carriers. -/
theorem isPartialFunction_empty (hZF : ZFModel E) (A B : M) :
    IsPartialFunction E (empty hZF) A B := by
  constructor
  · intro z hz
    exact False.elim (mem_empty hZF z hz)
  · intro x y z hxy _
    exact False.elim (not_rel_empty hZF x y hxy)

theorem isFunction_empty (hZF : ZFModel E) (B : M) :
    IsFunction E (empty hZF) (empty hZF) B := by
  refine ⟨isPartialFunction_empty hZF _ B, ?_⟩
  intro x hx
  exact False.elim (mem_empty hZF x hx)

/-- The empty graph is an actual internal injection from the empty ground
set into any ground target. -/
theorem isInjection_empty (hZF : ZFModel E) (B : M) :
    IsInjection E (empty hZF) (empty hZF) B := by
  refine ⟨isFunction_empty hZF B, ?_⟩
  intro x y z hx _
  exact False.elim (not_rel_empty hZF x z hx)

theorem isDomain_empty (hZF : ZFModel E) :
    IsDomain E (empty hZF) (empty hZF) := by
  intro x
  constructor
  · intro hx
    exact False.elim (mem_empty hZF x hx)
  · rintro ⟨y, hxy⟩
    exact False.elim (not_rel_empty hZF x y hxy)

/-- The internal binary union has exactly the two constituent graph
relations. This statement uses the actual ground union object. -/
theorem rel_binaryUnion (hZF : ZFModel E) (f g x y : M) :
    Rel E (binaryUnion hZF f g) x y ↔ Rel E f x y ∨ Rel E g x y := by
  rw [rel_iff_mem_orderedPair hZF (binaryUnion hZF f g) x y,
    mem_binaryUnion hZF]
  exact or_congr (rel_iff_mem_orderedPair hZF f x y).symm
    (rel_iff_mem_orderedPair hZF g x y).symm

theorem subset_binaryUnion_left (hZF : ZFModel E) (f g : M) :
    Subset E f (binaryUnion hZF f g) := by
  intro z hz
  exact (mem_binaryUnion hZF z f g).mpr (Or.inl hz)

theorem subset_binaryUnion_right (hZF : ZFModel E) (f g : M) :
    Subset E g (binaryUnion hZF f g) := by
  intro z hz
  exact (mem_binaryUnion hZF z f g).mpr (Or.inr hz)

theorem isRelation_binaryUnion (hZF : ZFModel E) {f g A B : M}
    (hf : IsRelation E f A B) (hg : IsRelation E g A B) :
    IsRelation E (binaryUnion hZF f g) A B := by
  intro z hz
  exact ((mem_binaryUnion hZF z f g).mp hz).elim (hf z) (hg z)

/-- Compatible internal partial functions have an actual partial-function
union. The assertion is deliberately independent of domain-size bounds. -/
theorem isPartialFunction_binaryUnion (hZF : ZFModel E) {f g A B : M}
    (hf : IsPartialFunction E f A B) (hg : IsPartialFunction E g A B)
    (hcompatible : ∀ x y z : M, Rel E f x y → Rel E g x z → y = z) :
    IsPartialFunction E (binaryUnion hZF f g) A B := by
  refine ⟨isRelation_binaryUnion hZF hf.1 hg.1, ?_⟩
  intro x y z hxy hxz
  rcases (rel_binaryUnion hZF f g x y).mp hxy with hfy | hgy
  · rcases (rel_binaryUnion hZF f g x z).mp hxz with hfz | hgz
    · exact hf.2 x y z hfy hfz
    · exact hcompatible x y z hfy hgz
  · rcases (rel_binaryUnion hZF f g x z).mp hxz with hfz | hgz
    · exact (hcompatible x z y hfz hgy).symm
    · exact hg.2 x y z hgy hgz

/-- Agreement on shared inputs is exactly the condition for the actual
union of two partial functions to remain a partial function. -/
theorem isPartialFunction_binaryUnion_iff (hZF : ZFModel E) {f g A B : M}
    (hf : IsPartialFunction E f A B) (hg : IsPartialFunction E g A B) :
    IsPartialFunction E (binaryUnion hZF f g) A B ↔
      ∀ x y z : M, Rel E f x y → Rel E g x z → y = z := by
  constructor
  · intro h x y z hfy hgz
    exact h.2 x y z ((rel_binaryUnion hZF f g x y).mpr (Or.inl hfy))
      ((rel_binaryUnion hZF f g x z).mpr (Or.inr hgz))
  · exact isPartialFunction_binaryUnion hZF hf hg

end Boffa.InternalFunctions
