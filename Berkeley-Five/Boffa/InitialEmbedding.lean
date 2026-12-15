import Boffa.InternalUnboundedFunctions
import Boffa.InternalOrdinals

/-!
# Membership embeddings whose images contain every member of an old set

The abstract interface records injectivity, membership reflection, and the
absence of new members in the image of a ground set. It is instantiated by
the actual check embedding in `InternalCheckTransport`; it is not an extra
assumption of the final forcing specialization.
-/

namespace Boffa

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalUnboundedFunctions

universe u v
variable {M : Type u} {N : Type v} {E : M → M → Prop} {F : N → N → Prop}

structure InitialEmbedding (E : M → M → Prop) (F : N → N → Prop) where
  toFun : M → N
  injective : Function.Injective toFun
  mem_iff : ∀ x y, F (toFun x) (toFun y) ↔ E x y
  members : ∀ x z, F z (toFun x) → ∃ y, E y x ∧ z = toFun y

instance : CoeFun (InitialEmbedding E F) (fun _ => M → N) := ⟨InitialEmbedding.toFun⟩

namespace InitialEmbedding

variable (j : InitialEmbedding E F)

theorem member_image (x : M) (z : N) :
    F z (j x) ↔ ∃ y, E y x ∧ z = j y := by
  constructor
  · exact j.members x z
  · rintro ⟨y, hy, rfl⟩
    exact (j.mem_iff y x).mpr hy

theorem subset_iff (a b : M) : Subset F (j a) (j b) ↔ Subset E a b := by
  constructor
  · intro h x hx
    exact (j.mem_iff x b).mp (h (j x) ((j.mem_iff x a).mpr hx))
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := j.members a z hz
    exact (j.mem_iff x b).mpr (h x hx)

theorem map_empty (hM : ZFModel E) (hN : ZFModel F) :
    j (empty hM) = empty hN := by
  apply empty_unique hN
  intro z hz
  obtain ⟨x, hx, _⟩ := j.members (empty hM) z hz
  exact mem_empty hM x hx

theorem map_pair (hM : ZFModel E) (hN : ZFModel F) (a b : M) :
    j (pair hM a b) = pair hN (j a) (j b) := by
  apply (isPair_iff hN _ _ _).mp
  intro z
  rw [j.member_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_pair hM x a b).mp hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, (mem_pair hM a a b).mpr (Or.inl rfl), rfl⟩
    · exact ⟨b, (mem_pair hM b a b).mpr (Or.inr rfl), rfl⟩

theorem map_singleton (hM : ZFModel E) (hN : ZFModel F) (a : M) :
    j (singleton hM a) = singleton hN (j a) := j.map_pair hM hN a a

theorem map_orderedPair (hM : ZFModel E) (hN : ZFModel F) (a b : M) :
    j (orderedPair hM a b) = orderedPair hN (j a) (j b) := by
  simp only [orderedPair, j.map_pair hM hN, j.map_singleton hM hN]

theorem orderedPair_iff (hM : ZFModel E) (hN : ZFModel F) (p a b : M) :
    IsOrderedPair F (j p) (j a) (j b) ↔ IsOrderedPair E p a b := by
  rw [isOrderedPair_iff hN, ← j.map_orderedPair hM hN,
    j.injective.eq_iff, isOrderedPair_iff hM]

theorem rel_iff (hM : ZFModel E) (hN : ZFModel F) (f x y : M) :
    Rel F (j f) (j x) (j y) ↔ Rel E f x y := by
  rw [rel_iff_mem_orderedPair hN, ← j.map_orderedPair hM hN,
    j.mem_iff, rel_iff_mem_orderedPair hM]

theorem map_transitive {a : M} (ha : Transitive E a) : Transitive F (j a) := by
  intro x hx y hy
  obtain ⟨b, hb, rfl⟩ := j.members a x hx
  obtain ⟨c, hc, rfl⟩ := j.members b y hy
  exact (j.mem_iff c a).mpr (ha b hb c hc)

theorem map_isOrdinal {a : M} (ha : IsOrdinal E a) : IsOrdinal F (j a) := by
  refine ⟨j.map_transitive ha.1, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := j.members a x hx
    exact j.map_transitive (ha.2.1 b hb)
  · intro x hx y hy
    obtain ⟨b, hb, rfl⟩ := j.members a x hx
    obtain ⟨c, hc, rfl⟩ := j.members a y hy
    rcases ha.2.2 b hb c hc with hbc | hbc | hcb
    · exact Or.inl ((j.mem_iff b c).mpr hbc)
    · exact Or.inr (Or.inl (congrArg j hbc))
    · exact Or.inr (Or.inr ((j.mem_iff c b).mpr hcb))

theorem map_relation (hM : ZFModel E) (hN : ZFModel F) {f A B : M}
    (hf : IsRelation E f A B) : IsRelation F (j f) (j A) (j B) := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := j.members f z hz
  obtain ⟨x, hx, y, hy, hpair⟩ := hf w hw
  exact ⟨j x, (j.mem_iff x A).mpr hx, j y, (j.mem_iff y B).mpr hy,
    (j.orderedPair_iff hM hN w x y).mpr hpair⟩

theorem map_partialFunction (hM : ZFModel E) (hN : ZFModel F) {f A B : M}
    (hf : IsPartialFunction E f A B) : IsPartialFunction F (j f) (j A) (j B) := by
  have hr := j.map_relation hM hN hf.1
  refine ⟨hr, ?_⟩
  intro x y z hxy hxz
  have hxyb := rel_typed hN hr hxy
  have hxzb := rel_typed hN hr hxz
  obtain ⟨a, _, rfl⟩ := j.members A x hxyb.1
  obtain ⟨b, _, rfl⟩ := j.members B y hxyb.2
  obtain ⟨c, _, rfl⟩ := j.members B z hxzb.2
  exact congrArg j (hf.2 a b c ((j.rel_iff hM hN f a b).mp hxy)
    ((j.rel_iff hM hN f a c).mp hxz))

theorem map_function (hM : ZFModel E) (hN : ZFModel F) {f A B : M}
    (hf : IsFunction E f A B) : IsFunction F (j f) (j A) (j B) := by
  refine ⟨j.map_partialFunction hM hN hf.1, ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := j.members A z hz
  obtain ⟨y, hxy⟩ := hf.2 x hx
  exact ⟨j y, (j.rel_iff hM hN f x y).mpr hxy⟩

theorem map_injection (hM : ZFModel E) (hN : ZFModel F) {f A B : M}
    (hf : IsInjection E f A B) : IsInjection F (j f) (j A) (j B) := by
  have hr := j.map_relation hM hN hf.1.1.1
  refine ⟨j.map_function hM hN hf.1, ?_⟩
  intro x y z hxz hyz
  have hxb := rel_typed hN hr hxz
  have hyb := rel_typed hN hr hyz
  obtain ⟨a, _, rfl⟩ := j.members A x hxb.1
  obtain ⟨b, _, rfl⟩ := j.members A y hyb.1
  obtain ⟨c, _, rfl⟩ := j.members B z hxb.2
  exact congrArg j (hf.2 a b c ((j.rel_iff hM hN f a c).mp hxz)
    ((j.rel_iff hM hN f b c).mp hyz))

theorem map_functionOn (hM : ZFModel E) (hN : ZFModel F) {f A : M}
    (hf : IsFunctionOn E f A) : IsFunctionOn F (j f) (j A) := by
  obtain ⟨B, hB⟩ := functionOn_bound hM hf
  exact functionOn_of_function (j.map_function hM hN hB)

end InitialEmbedding
end Boffa
