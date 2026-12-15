import Boffa.InternalOrdinals

/-!
# Internal ordinal comparison and unions

Ordinal comparison is derived from a least element of an actual ground
difference set. The set exists by Separation, and its least element comes
from the internal Foundation argument in `InternalOrdinals.definable_min`.
This reasoning does not use external well-foundedness of membership.

The union of a ground set of ordinals is an ordinal. Its successor supplies
a common strict ordinal bound for that ground family. These are ordinal
bounds only; no cardinal regularity or cardinal-size conclusion is asserted.
-/

namespace Boffa.InternalOrdinals

open MembershipLanguage InternalSets

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A least member of the actual difference `I \ A`, obtained by a concrete
Separation instance with the formula `x ∉ A`. -/
theorem least_difference (hZF : ZFModel E) (I : M) (hI : IsOrdinal E I)
    (A : M) (hne : ∃ x : M, E x I ∧ ¬ E x A) :
    ∃! x : M, E x I ∧ ¬ E x A ∧
      ∀ y : M, E y I → ¬ E y A → ¬ E y x := by
  exact definable_min hZF I hI (Formula.member (n := 2) 0 1).neg
    (fun _ : Fin 1 => A) hne

/-- A transitive ground subset of an ordinal is either the whole ordinal
or one of its members. In the proper-subset case it equals the least member
of the ordinal outside that subset. -/
theorem transitive_subset_initial (hZF : ZFModel E) {A B : M}
    (hA : Transitive E A) (hB : IsOrdinal E B) (hsub : Subset E A B) :
    A = B ∨ E A B := by
  classical
  by_cases heq : A = B
  · exact Or.inl heq
  · have hne : ∃ x : M, E x B ∧ ¬ E x A := by
      by_contra h
      apply heq
      apply hZF.extensionality
      intro x
      constructor
      · exact hsub x
      · intro hxB
        by_contra hxA
        exact h ⟨x, hxB, hxA⟩
    obtain ⟨m, hm, _⟩ := least_difference hZF B hB A hne
    have hAm : A = m := by
      apply hZF.extensionality
      intro x
      constructor
      · intro hxA
        rcases hB.2.2 x (hsub x hxA) m hm.1 with hxm | hxm | hmx
        · exact hxm
        · exact False.elim (hm.2.1 (hxm ▸ hxA))
        · exact False.elim (hm.2.1 (hA x hxA m hmx))
      · intro hxm
        by_contra hxA
        exact hm.2.2 x (hB.1 m hm.1 x hxm) hxA hxm
    exact Or.inr (hAm.symm ▸ hm.1)

theorem ordinal_subset_initial (hZF : ZFModel E) {A B : M}
    (hA : IsOrdinal E A) (hB : IsOrdinal E B) (hsub : Subset E A B) :
    A = B ∨ E A B :=
  transitive_subset_initial hZF hA.1 hB hsub

theorem ordinal_subset_iff_eq_or_mem (hZF : ZFModel E) {A B : M}
    (hA : IsOrdinal E A) (hB : IsOrdinal E B) :
    Subset E A B ↔ A = B ∨ E A B := by
  constructor
  · exact ordinal_subset_initial hZF hA hB
  · rintro (heq | hmem)
    · subst A
      exact fun _ hx => hx
    · exact hB.1 A hmem

/-- Internal ordinal comparison. A least member of `A \ B`, when the
difference is nonempty, is itself a subset of B and must equal B. -/
theorem ordinal_trichotomy (hZF : ZFModel E) {A B : M}
    (hA : IsOrdinal E A) (hB : IsOrdinal E B) :
    E A B ∨ A = B ∨ E B A := by
  classical
  by_cases hsub : Subset E A B
  · rcases ordinal_subset_initial hZF hA hB hsub with heq | hmem
    · exact Or.inr (Or.inl heq)
    · exact Or.inl hmem
  · have hne : ∃ x : M, E x A ∧ ¬ E x B := by
      by_contra h
      apply hsub
      intro x hxA
      by_contra hxB
      exact h ⟨x, hxA, hxB⟩
    obtain ⟨x, hx, _⟩ := least_difference hZF A hA B hne
    have hxsub : Subset E x B := by
      intro y hyx
      by_contra hyB
      exact hx.2.2 y (hA.1 x hx.1 y hyx) hyB hyx
    rcases ordinal_subset_initial hZF (isOrdinal_of_mem hA hx.1) hB hxsub with
      heq | hxB
    · exact Or.inr (Or.inr (heq ▸ hx.1))
    · exact False.elim (hx.2.1 hxB)

theorem ordinal_subset_total (hZF : ZFModel E) {A B : M}
    (hA : IsOrdinal E A) (hB : IsOrdinal E B) :
    Subset E A B ∨ Subset E B A := by
  rcases ordinal_trichotomy hZF hA hB with hAB | heq | hBA
  · exact Or.inl (hB.1 A hAB)
  · subst A
    exact Or.inl (fun _ hx => hx)
  · exact Or.inr (hA.1 B hBA)

/-- Every member of a ground family is included in its actual union.
This set-theoretic inclusion does not require ordinalhood. -/
theorem subset_union_of_mem (hZF : ZFModel E) {I S : M} (hIS : E I S) :
    Subset E I (union hZF S) := by
  intro x hxI
  exact (mem_union hZF x S).mpr ⟨I, hIS, hxI⟩

theorem union_subset_of_members (hZF : ZFModel E) {S B : M}
    (hbound : ∀ I : M, E I S → Subset E I B) :
    Subset E (union hZF S) B := by
  intro x hx
  obtain ⟨I, hIS, hxI⟩ := (mem_union hZF x S).mp hx
  exact hbound I hIS x hxI

/-- The actual internal union of a ground set of ordinals is an ordinal.
The comparison proof for two of its members uses internal trichotomy. -/
theorem isOrdinal_union (hZF : ZFModel E) {S : M}
    (hS : ∀ I : M, E I S → IsOrdinal E I) :
    IsOrdinal E (union hZF S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hyx
    obtain ⟨I, hIS, hxI⟩ := (mem_union hZF x S).mp hx
    exact (mem_union hZF y S).mpr ⟨I, hIS, (hS I hIS).1 x hxI y hyx⟩
  · intro x hx
    obtain ⟨I, hIS, hxI⟩ := (mem_union hZF x S).mp hx
    exact (hS I hIS).2.1 x hxI
  · intro x hx y hy
    obtain ⟨I, hIS, hxI⟩ := (mem_union hZF x S).mp hx
    obtain ⟨J, hJS, hyJ⟩ := (mem_union hZF y S).mp hy
    exact ordinal_trichotomy hZF (isOrdinal_of_mem (hS I hIS) hxI)
      (isOrdinal_of_mem (hS J hJS) hyJ)

theorem ordinal_mem_union_bound (hZF : ZFModel E) {S I : M}
    (hS : ∀ J : M, E J S → IsOrdinal E J) (hIS : E I S) :
    I = union hZF S ∨ E I (union hZF S) :=
  ordinal_subset_initial hZF (hS I hIS) (isOrdinal_union hZF hS)
    (subset_union_of_mem hZF hIS)

/-- The successor of the union is a strict ordinal bound for every
member of the ground family; this is not a cardinal-size estimate. -/
theorem ordinal_mem_succ_union (hZF : ZFModel E) {S I : M}
    (hS : ∀ J : M, E J S → IsOrdinal E J) (hIS : E I S) :
    E I (succ hZF (union hZF S)) := by
  apply (mem_succ hZF I (union hZF S)).mpr
  rcases ordinal_mem_union_bound hZF hS hIS with heq | hmem
  · exact Or.inr heq
  · exact Or.inl hmem

theorem exists_ordinal_strict_bound (hZF : ZFModel E) {S : M}
    (hS : ∀ I : M, E I S → IsOrdinal E I) :
    ∃ B : M, IsOrdinal E B ∧ ∀ I : M, E I S → E I B :=
  ⟨succ hZF (union hZF S), isOrdinal_succ hZF (isOrdinal_union hZF hS),
    fun _ hIS => ordinal_mem_succ_union hZF hS hIS⟩

end Boffa.InternalOrdinals
