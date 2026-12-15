import Boffa.InternalFunctionUpdates
import Boffa.InternalOrdinalUnions

/-!
# Unions of actual compatible collections of graphs

The collection S below is a ground object. Its members are partial function
graphs with common bounds, and the internal Union axiom supplies their union.
Pairwise compatibility makes that union functional. No external collection
is asserted to be represented, and no cardinal-size bound is concluded.

These lemmas support the bounded internal recursion construction, whose set
of all approximations is separately constructed by first-order Separation.
-/

namespace Boffa.InternalCompatibleUnions

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalOrdinals

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Exact relation of the union of an actual ground set of graphs. -/
theorem rel_union (hZF : ZFModel E) (S x y : M) :
    Rel E (union hZF S) x y ↔ ∃ f : M, E f S ∧ Rel E f x y := by
  rw [rel_iff_mem_orderedPair hZF, mem_union hZF]
  constructor
  · rintro ⟨f, hf, hxy⟩
    exact ⟨f, hf, (rel_iff_mem_orderedPair hZF f x y).mpr hxy⟩
  · rintro ⟨f, hf, hxy⟩
    exact ⟨f, hf, (rel_iff_mem_orderedPair hZF f x y).mp hxy⟩

theorem member_subset_union (hZF : ZFModel E) {f S : M} (hf : E f S) :
    Subset E f (union hZF S) := subset_union_of_mem hZF hf

theorem union_relation (hZF : ZFModel E) {S A B : M}
    (hS : ∀ f : M, E f S → IsRelation E f A B) :
    IsRelation E (union hZF S) A B := by
  intro z hz
  obtain ⟨f, hf, hzf⟩ := (mem_union hZF z S).mp hz
  exact hS f hf z hzf

/-- Agreement is required only of members of the actual set S. -/
def Compatible (E : M → M → Prop) (S : M) : Prop :=
  ∀ f g : M, E f S → E g S →
    ∀ x y z : M, Rel E f x y → Rel E g x z → y = z

theorem union_functional (hZF : ZFModel E) {S : M}
    (hcompatible : Compatible E S) : IsFunctional E (union hZF S) := by
  intro x y z hxy hxz
  obtain ⟨f, hf, hfx⟩ := (rel_union hZF S x y).mp hxy
  obtain ⟨g, hg, hgx⟩ := (rel_union hZF S x z).mp hxz
  exact hcompatible f g hf hg x y z hfx hgx

theorem union_partialFunction (hZF : ZFModel E) {S A B : M}
    (hS : ∀ f : M, E f S → IsPartialFunction E f A B)
    (hcompatible : Compatible E S) :
    IsPartialFunction E (union hZF S) A B :=
  ⟨union_relation hZF (fun f hf => (hS f hf).1),
    union_functional hZF hcompatible⟩

theorem union_domain (hZF : ZFModel E) {S A B : M}
    (hS : ∀ f : M, E f S → IsRelation E f A B) :
    IsDomain E (domain hZF (union hZF S) A) (union hZF S) :=
  isDomain_domain hZF (union_relation hZF hS)

theorem mem_union_domain (hZF : ZFModel E) {S A B : M}
    (hS : ∀ f : M, E f S → IsRelation E f A B) (x : M) :
    E x (domain hZF (union hZF S) A) ↔
      ∃ f : M, E f S ∧ ∃ y : M, Rel E f x y := by
  rw [union_domain hZF hS x]
  constructor
  · rintro ⟨y, hxy⟩
    obtain ⟨f, hf, hfx⟩ := (rel_union hZF S x y).mp hxy
    exact ⟨f, hf, y, hfx⟩
  · rintro ⟨f, hf, y, hfx⟩
    exact ⟨y, (rel_union hZF S x y).mpr ⟨f, hf, hfx⟩⟩

/-- A partial function is total on its actual bounded domain. -/
theorem function_on_domain (hZF : ZFModel E) {f A B : M}
    (hf : IsPartialFunction E f A B) :
    IsFunction E f (domain hZF f A) B := by
  refine ⟨⟨?_, hf.2⟩, ?_⟩
  · intro z hz
    obtain ⟨x, hx, y, hy, hpair⟩ := hf.1 z hz
    exact ⟨x, (mem_domain hZF x f A).mpr ⟨hx, y, z, hpair, hz⟩,
      y, hy, hpair⟩
  · intro x hx
    exact ((mem_domain hZF x f A).mp hx).2

theorem union_function_on_domain (hZF : ZFModel E) {S A B : M}
    (hS : ∀ f : M, E f S → IsPartialFunction E f A B)
    (hcompatible : Compatible E S) :
    IsFunction E (union hZF S) (domain hZF (union hZF S) A) B :=
  function_on_domain hZF (union_partialFunction hZF hS hcompatible)

/-- When every member graph has a transitive domain, the union domain
is transitive. The displayed domain witnesses are actual ground objects. -/
theorem union_domain_transitive (hZF : ZFModel E) {S A B : M}
    (hS : ∀ f : M, E f S → IsRelation E f A B)
    (hdom : ∀ f : M, E f S → ∃ d : M, IsDomain E d f ∧ Transitive E d) :
    Transitive E (domain hZF (union hZF S) A) := by
  intro x hx y hyx
  obtain ⟨f, hf, z, hfx⟩ := (mem_union_domain hZF hS x).mp hx
  obtain ⟨d, hd, htrans⟩ := hdom f hf
  have hxd : E x d := (hd x).mpr ⟨z, hfx⟩
  obtain ⟨w, hfy⟩ := (hd y).mp (htrans x hxd y hyx)
  exact (mem_union_domain hZF hS y).mpr ⟨f, hf, w, hfy⟩

/-- A transitive subset of an internal ordinal is itself an ordinal;
the proof uses only the defining internal properties. -/
theorem ordinal_of_transitive_subset {A I : M}
    (hI : IsOrdinal E I) (hsub : Subset E A I) (htrans : Transitive E A) :
    IsOrdinal E A := by
  refine ⟨htrans, ?_, ?_⟩
  · intro x hx
    exact hI.2.1 x (hsub x hx)
  · intro x hx y hy
    exact hI.2.2 x (hsub x hx) y (hsub y hy)

theorem union_domain_ordinal (hZF : ZFModel E) {S I B : M}
    (hI : IsOrdinal E I)
    (hS : ∀ f : M, E f S → IsRelation E f I B)
    (hdom : ∀ f : M, E f S → ∃ d : M, IsDomain E d f ∧ Transitive E d) :
    IsOrdinal E (domain hZF (union hZF S) I) := by
  apply ordinal_of_transitive_subset hI
  · intro x hx
    exact ((mem_domain hZF x (union hZF S) I).mp hx).1
  · exact union_domain_transitive hZF hS hdom

end Boffa.InternalCompatibleUnions
