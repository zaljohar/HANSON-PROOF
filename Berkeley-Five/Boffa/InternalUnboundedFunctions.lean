import Boffa.InternalCompatibleUnions
import Boffa.InternalRelationOperations
import Boffa.InternalFunctionRestrictions

/-!
# Ground function graphs without a supplied output bound

The domain and graph are actual ground objects. Functional Replacement
constructs the actual range, providing a bounded function presentation.
These predicates do not identify a class function or an external function
with an internal graph.
-/

namespace Boffa.InternalUnboundedFunctions

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalFunctionUpdates InternalFunctionRestrictions

universe u
variable {M : Type u} {E : M → M → Prop}

def IsRelationOn (E : M → M → Prop) (f A : M) : Prop :=
  ∀ z : M, E z f → ∃ x : M, E x A ∧ ∃ y : M, IsOrderedPair E z x y

def IsFunctionOn (E : M → M → Prop) (f A : M) : Prop :=
  IsRelationOn E f A ∧ IsFunctional E f ∧ ∀ x : M, E x A → ∃ y : M, Rel E f x y

def relationOnFormula : Formula 2 :=
  .all ((Formula.member 0 1).implies
    ((Formula.member 0 3).and (orderedPairAt 2 1 0).exists_).exists_)

@[simp]
theorem realize_relationOnFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E relationOnFormula env ↔ IsRelationOn E (env 0) (env 1) := by
  simp only [relationOnFormula, Realize, realize_exists, realize_and,
    realize_orderedPairAt, IsRelationOn]
  rfl

def functionOnFormula : Formula 2 :=
  relationOnFormula.and ((functionalAt 0).and
    (.all ((Formula.member 0 2).implies (relAt 2 1 0).exists_)))

@[simp]
theorem realize_functionOnFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E functionOnFormula env ↔ IsFunctionOn E (env 0) (env 1) := by
  simp only [functionOnFormula, realize_and, realize_relationOnFormula,
    realize_functionalAt, Realize, realize_exists, realize_relAt, IsFunctionOn]
  rfl

def functionOnAt {n : ℕ} (f A : Fin n) : Formula n :=
  functionOnFormula.rename (binaryVars f A)

@[simp]
theorem realize_functionOnAt (E : M → M → Prop) {n : ℕ}
    (f A : Fin n) (env : Fin n → M) :
    Realize E (functionOnAt f A) env ↔ IsFunctionOn E (env f) (env A) := by
  simp only [functionOnAt, realize_rename, realize_functionOnFormula]
  rfl

theorem input_mem (hZF : ZFModel E) {f A x y : M}
    (hf : IsRelationOn E f A) (hxy : Rel E f x y) : E x A := by
  obtain ⟨z, hzxy, hzf⟩ := hxy
  obtain ⟨a, ha, b, hzab⟩ := hf z hzf
  have heq : orderedPair hZF x y = orderedPair hZF a b :=
    ((isOrderedPair_iff hZF z x y).mp hzxy).symm.trans
      ((isOrderedPair_iff hZF z a b).mp hzab)
  exact ((orderedPair_eq_iff hZF x y a b).mp heq).1.symm ▸ ha

theorem functionOn_of_function {f A B : M} (hf : IsFunction E f A B) :
    IsFunctionOn E f A := by
  refine ⟨?_, hf.1.2, hf.2⟩
  intro z hz
  obtain ⟨x, hx, y, _, hp⟩ := hf.1.1 z hz
  exact ⟨x, hx, y, hp⟩

theorem functionOn_domain (hZF : ZFModel E) {f A : M}
    (hf : IsFunctionOn E f A) : IsDomain E A f := by
  intro x
  exact ⟨hf.2.2 x, fun ⟨y, hxy⟩ => input_mem hZF hf.1 hxy⟩

theorem functionOn_typed (hZF : ZFModel E) {f A x y : M}
    (hf : IsFunctionOn E f A) (hxy : Rel E f x y) : E x A :=
  input_mem hZF hf.1 hxy

/-- Replacement produces the full ground range without any output bound. -/
theorem exists_fullRange (hZF : ZFModel E) {f A : M}
    (hf : IsFunctionOn E f A) : ∃ R : M, IsRange E R f := by
  let φ : Formula 3 := relAt 2 0 1
  have htotal : ∀ x : M, E x A → ∃! y : M,
      Realize E φ (extend x (extend y (fun _ : Fin 1 => f))) := by
    intro x hx
    obtain ⟨y, hxy⟩ := hf.2.2 x hx
    refine ⟨y, (realize_relAt E 2 0 1 _).mpr hxy, ?_⟩
    intro z hz
    exact hf.2.1 x z y ((realize_relAt E 2 0 1 _).mp hz) hxy
  obtain ⟨R, hR⟩ := hZF.replacement 1 φ (fun _ : Fin 1 => f) A htotal
  refine ⟨R, ?_⟩
  intro y
  rw [hR y]
  constructor
  · rintro ⟨x, _, hxy⟩
    exact ⟨x, (realize_relAt E 2 0 1 _).mp hxy⟩
  · rintro ⟨x, hxy⟩
    exact ⟨x, input_mem hZF hf.1 hxy, (realize_relAt E 2 0 1 _).mpr hxy⟩

noncomputable def fullRange (hZF : ZFModel E) {f A : M}
    (hf : IsFunctionOn E f A) : M := Classical.choose (exists_fullRange hZF hf)

theorem isRange_fullRange (hZF : ZFModel E) {f A : M}
    (hf : IsFunctionOn E f A) : IsRange E (fullRange hZF hf) f :=
  Classical.choose_spec (exists_fullRange hZF hf)

theorem function_of_range {f A R : M}
    (hf : IsFunctionOn E f A) (hR : IsRange E R f) : IsFunction E f A R := by
  refine ⟨⟨?_, hf.2.1⟩, hf.2.2⟩
  intro z hz
  obtain ⟨x, hx, y, hp⟩ := hf.1 z hz
  exact ⟨x, hx, y, (hR y).mpr ⟨x, z, hp, hz⟩, hp⟩

theorem functionOn_bound (hZF : ZFModel E) {f A : M}
    (hf : IsFunctionOn E f A) : ∃ B : M, IsFunction E f A B :=
  ⟨fullRange hZF hf, function_of_range hf (isRange_fullRange hZF hf)⟩

theorem functionOn_iff_exists_bound (hZF : ZFModel E) (f A : M) :
    IsFunctionOn E f A ↔ ∃ B : M, IsFunction E f A B :=
  ⟨functionOn_bound hZF, fun ⟨_, hf⟩ => functionOn_of_function hf⟩

theorem graph_ext_on (hZF : ZFModel E) {f g A B : M}
    (hf : IsRelationOn E f A) (hg : IsRelationOn E g B)
    (hrel : ∀ x y : M, Rel E f x y ↔ Rel E g x y) : f = g := by
  apply hZF.extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨x, _, y, hp⟩ := hf z hz
    have hh := (rel_iff_mem_orderedPair hZF g x y).mp ((hrel x y).mp ⟨z, hp, hz⟩)
    exact ((isOrderedPair_iff hZF z x y).mp hp).symm ▸ hh
  · intro hz
    obtain ⟨x, _, y, hp⟩ := hg z hz
    have hh := (rel_iff_mem_orderedPair hZF f x y).mp ((hrel x y).mpr ⟨z, hp, hz⟩)
    exact ((isOrderedPair_iff hZF z x y).mp hp).symm ▸ hh

theorem functionOn_restrict (hZF : ZFModel E) {f A B : M}
    (hf : IsFunctionOn E f B) (hAB : Subset E A B) :
    IsFunctionOn E (restrict hZF f A) A := by
  obtain ⟨C, hC⟩ := functionOn_bound hZF hf
  exact functionOn_of_function (restrict_function hZF hC hAB)

theorem functionOn_ext (hZF : ZFModel E) {f g A B : M}
    (hf : IsFunctionOn E f A) (hg : IsFunctionOn E g B)
    (hrel : ∀ x y : M, Rel E f x y ↔ Rel E g x y) : f = g :=
  graph_ext_on hZF hf.1 hg.1 hrel

theorem functionOn_update (hZF : ZFModel E) {f A a b : M}
    (hf : IsFunctionOn E f A) (ha : ¬ E a A) :
    IsFunctionOn E (update hZF f a b) (insert hZF a A) := by
  obtain ⟨B, hB⟩ := functionOn_bound hZF hf
  have hpartial := partialFunction_mono hB.1
    (fun x hx => (mem_insert hZF x a A).mpr (Or.inr hx))
    (fun y hy => (mem_insert hZF y b B).mpr (Or.inr hy))
  have hnew := partialFunction_update hZF hpartial
    ((mem_insert hZF a a A).mpr (Or.inl rfl))
    ((mem_insert hZF b b B).mpr (Or.inl rfl))
    (fun ⟨y, hay⟩ => ha (input_mem hZF hf.1 hay))
  apply functionOn_of_function (B := insert hZF b B)
  refine ⟨hnew, ?_⟩
  intro x hx
  rcases (mem_insert hZF x a A).mp hx with heq | hx
  · subst x
    exact ⟨b, rel_update_at hZF f a b⟩
  · obtain ⟨y, hxy⟩ := hf.2.2 x hx
    exact ⟨y, (rel_update hZF f a b x y).mpr (Or.inl hxy)⟩

theorem isRange_update (hZF : ZFModel E) {f R a b : M}
    (hR : IsRange E R f) : IsRange E (insert hZF b R) (update hZF f a b) := by
  intro y
  rw [mem_insert hZF, hR y]
  constructor
  · rintro (heq | ⟨x, hxy⟩)
    · subst y
      exact ⟨a, rel_update_at hZF f a b⟩
    · exact ⟨x, (rel_update hZF f a b x y).mpr (Or.inl hxy)⟩
  · rintro ⟨x, hxy⟩
    rcases (rel_update hZF f a b x y).mp hxy with hxy | ⟨_, heq⟩
    · exact Or.inr ⟨x, hxy⟩
    · exact Or.inl heq

theorem union_functionOn (hZF : ZFModel E) {S A : M}
    (hS : ∀ f : M, E f S → ∃ D : M, Subset E D A ∧ IsFunctionOn E f D)
    (hcompat : InternalCompatibleUnions.Compatible E S)
    (hcover : ∀ x : M, E x A → ∃ f : M, E f S ∧ ∃ y : M, Rel E f x y) :
    IsFunctionOn E (union hZF S) A := by
  refine ⟨?_, InternalCompatibleUnions.union_functional hZF hcompat, ?_⟩
  · intro z hz
    obtain ⟨f, hf, hzf⟩ := (mem_union hZF z S).mp hz
    obtain ⟨D, hDA, hfun⟩ := hS f hf
    obtain ⟨x, hx, y, hp⟩ := hfun.1 z hzf
    exact ⟨x, hDA x hx, y, hp⟩
  · intro x hx
    obtain ⟨f, hf, y, hxy⟩ := hcover x hx
    exact ⟨y, (InternalCompatibleUnions.rel_union hZF S x y).mpr ⟨f, hf, hxy⟩⟩

end Boffa.InternalUnboundedFunctions
