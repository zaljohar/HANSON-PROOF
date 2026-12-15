import Boffa.InternalFunctions

/-!
# Actual one-point updates of internal function graphs

The update is the ground graph union the singleton of an actual internal
ordered pair. Its graph relation, partial-function laws, domain, and
injection extension are proved from the constructed ground set operations.
No fresh-extension or domain-growth closure principle is supplied as a field.

All sets, including the newly enlarged domain and target of an injection,
remain elements of the arbitrary ground membership structure. The results
do not invoke ambient function graphs or external well-founded recursion.
-/

namespace Boffa.InternalFunctionUpdates

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The actual ground graph obtained by adjoining the pair `(a,b)`. -/
noncomputable def update (hZF : ZFModel E) (f a b : M) : M :=
  binaryUnion hZF f (singleton hZF (orderedPair hZF a b))

@[simp]
theorem mem_update (hZF : ZFModel E) (z f a b : M) :
    E z (update hZF f a b) ↔ E z f ∨ z = orderedPair hZF a b := by
  simp only [update, mem_binaryUnion, mem_singleton]

/-- The relation of the constructed update is exactly the old relation
or the single new ordered pair. Internal pair injectivity is used here. -/
@[simp]
theorem rel_update (hZF : ZFModel E) (f a b x y : M) :
    Rel E (update hZF f a b) x y ↔ Rel E f x y ∨ (x = a ∧ y = b) := by
  rw [rel_iff_mem_orderedPair hZF,
    mem_update hZF (orderedPair hZF x y) f a b, orderedPair_eq_iff hZF x y a b,
    ← rel_iff_mem_orderedPair hZF f x y]

theorem update_extends (hZF : ZFModel E) (f a b : M) :
    Subset E f (update hZF f a b) := by
  intro z hz
  exact (mem_update hZF z f a b).mpr (Or.inl hz)

theorem rel_update_at (hZF : ZFModel E) (f a b : M) :
    Rel E (update hZF f a b) a b :=
  (rel_update hZF f a b a b).mpr (Or.inr ⟨rfl, rfl⟩)

/-- Graph inclusion preserves any already represented related pair. -/
theorem rel_mono {f g x y : M} (hfg : Subset E f g) (h : Rel E f x y) :
    Rel E g x y := by
  obtain ⟨z, hp, hz⟩ := h
  exact ⟨z, hp, hfg z hz⟩

/-- Enlarging the input and output bounds preserves a typed relation. -/
theorem relation_mono {f A B A' B' : M} (hf : IsRelation E f A B)
    (hA : Subset E A A') (hB : Subset E B B') : IsRelation E f A' B' := by
  intro z hz
  obtain ⟨x, hx, y, hy, hp⟩ := hf z hz
  exact ⟨x, hA x hx, y, hB y hy, hp⟩

theorem partialFunction_mono {f A B A' B' : M} (hf : IsPartialFunction E f A B)
    (hA : Subset E A A') (hB : Subset E B B') : IsPartialFunction E f A' B' :=
  ⟨relation_mono hf.1 hA hB, hf.2⟩

/-- Adjoining a well-typed ordered pair preserves the relation bound. -/
theorem relation_update (hZF : ZFModel E) {f A B a b : M}
    (hf : IsRelation E f A B) (ha : E a A) (hb : E b B) :
    IsRelation E (update hZF f a b) A B := by
  intro z hz
  rcases (mem_update hZF z f a b).mp hz with hold | hnew
  · exact hf z hold
  · exact ⟨a, ha, b, hb, (isOrderedPair_iff hZF z a b).mpr hnew⟩

/-- A fresh input can be assigned any value from the prescribed target.
Functionality follows by excluding the two conflicting mixed cases. -/
theorem partialFunction_update (hZF : ZFModel E) {f A B a b : M}
    (hf : IsPartialFunction E f A B) (ha : E a A) (hb : E b B)
    (hfresh : ¬ ∃ y : M, Rel E f a y) :
    IsPartialFunction E (update hZF f a b) A B := by
  refine ⟨relation_update hZF hf.1 ha hb, ?_⟩
  intro x y z hxy hxz
  rcases (rel_update hZF f a b x y).mp hxy with hy | ⟨hxa, hyb⟩
  · rcases (rel_update hZF f a b x z).mp hxz with hz | ⟨hxa, _⟩
    · exact hf.2 x y z hy hz
    · subst x
      exact False.elim (hfresh ⟨y, hy⟩)
  · rcases (rel_update hZF f a b x z).mp hxz with hz | ⟨_, hzb⟩
    · subst x
      exact False.elim (hfresh ⟨z, hz⟩)
    · exact hyb.trans hzb.symm

/-- The actual enlarged domain is exactly the old domain with the new
input inserted. This identity does not need a freshness hypothesis. -/
theorem isDomain_update (hZF : ZFModel E) {d f : M}
    (hd : IsDomain E d f) (a b : M) :
    IsDomain E (insert hZF a d) (update hZF f a b) := by
  intro x
  rw [mem_insert hZF x a d, hd x]
  constructor
  · rintro (hxa | ⟨y, hxy⟩)
    · subst x
      exact ⟨b, rel_update_at hZF f a b⟩
    · exact ⟨y, (rel_update hZF f a b x y).mpr (Or.inl hxy)⟩
  · rintro ⟨y, hxy⟩
    rcases (rel_update hZF f a b x y).mp hxy with hold | ⟨hxa, _⟩
    · exact Or.inr ⟨y, hold⟩
    · exact Or.inl hxa

/-- Extend an internal injection by a new input and a new target value.
Both the new graph and the enlarged domain/target are actual ground sets. -/
theorem injection_update (hZF : ZFModel E) {e d β a b : M}
    (he : IsInjection E e d β) (ha : ¬ E a d) (hb : ¬ E b β) :
    IsInjection E (update hZF e a b) (insert hZF a d) (insert hZF b β) := by
  have hdsub : Subset E d (insert hZF a d) :=
    fun x hx => (mem_insert hZF x a d).mpr (Or.inr hx)
  have hβsub : Subset E β (insert hZF b β) :=
    fun x hx => (mem_insert hZF x b β).mpr (Or.inr hx)
  have hpartial := partialFunction_mono he.1.1 hdsub hβsub
  have hfresh : ¬ ∃ y : M, Rel E e a y := by
    rintro ⟨y, hay⟩
    exact ha (rel_typed hZF he.1.1.1 hay).1
  have hnew := partialFunction_update hZF hpartial
    ((mem_insert hZF a a d).mpr (Or.inl rfl))
    ((mem_insert hZF b b β).mpr (Or.inl rfl)) hfresh
  refine ⟨⟨hnew, ?_⟩, ?_⟩
  · intro x hx
    rcases (mem_insert hZF x a d).mp hx with hxa | hxd
    · subst x
      exact ⟨b, rel_update_at hZF e a b⟩
    · obtain ⟨y, hxy⟩ := he.1.2 x hxd
      exact ⟨y, (rel_update hZF e a b x y).mpr (Or.inl hxy)⟩
  · intro x y z hxz hyz
    rcases (rel_update hZF e a b x z).mp hxz with hx | ⟨hxa, hzb⟩
    · rcases (rel_update hZF e a b y z).mp hyz with hy | ⟨_, hzb⟩
      · exact he.2 x y z hx hy
      · have hzβ := (rel_typed hZF he.1.1.1 hx).2
        exact False.elim (hb (hzb ▸ hzβ))
    · rcases (rel_update hZF e a b y z).mp hyz with hy | ⟨hya, _⟩
      · have hzβ := (rel_typed hZF he.1.1.1 hy).2
        exact False.elim (hb (hzb ▸ hzβ))
      · exact hxa.trans hya.symm

end Boffa.InternalFunctionUpdates
