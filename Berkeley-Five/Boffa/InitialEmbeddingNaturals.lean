import Boffa.InitialEmbedding
import Boffa.InternalFiniteSequences

/-!
# Omega and finite-function transport through an initial embedding

Omega is preserved using the internal least-inductive-set characterization
and internal ordinal comparison. The argument does not enumerate the ground
naturals externally. The finite-sequence equivalence concerns images of old
graphs; absence of arbitrary new sequences is a separate forcing theorem.
-/

namespace Boffa.InitialEmbedding

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalOmega InternalFiniteSequences

universe u v
variable {M : Type u} {N : Type v} {E : M → M → Prop} {F : N → N → Prop}
variable (j : InitialEmbedding E F) (hM : ZFModel E) (hN : ZFModel F)
include hM hN

theorem map_succ (a : M) : j (succ hM a) = succ hN (j a) := by
  apply hN.extensionality
  intro z
  rw [j.member_image, mem_succ hN]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_succ hM x a).mp hx with hx | rfl
    · exact Or.inl ((j.mem_iff x a).mpr hx)
    · exact Or.inr rfl
  · rintro (hz | rfl)
    · obtain ⟨x, hx, rfl⟩ := j.members a z hz
      exact ⟨x, (mem_succ hM x a).mpr (Or.inl hx), rfl⟩
    · exact ⟨a, (mem_succ hM a a).mpr (Or.inr rfl), rfl⟩

theorem inductive_iff (A : M) : IsInductive F (j A) ↔ IsInductive E A := by
  rw [isInductive_iff hN, isInductive_iff hM, ← j.map_empty hM hN]
  constructor
  · rintro ⟨he, hs⟩
    refine ⟨(j.mem_iff _ A).mp he, ?_⟩
    intro x hx
    have h := hs (j x) ((j.mem_iff x A).mpr hx)
    rw [← j.map_succ hM hN] at h
    exact (j.mem_iff _ A).mp h
  · rintro ⟨he, hs⟩
    refine ⟨(j.mem_iff _ A).mpr he, ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := j.members A z hz
    rw [← j.map_succ hM hN]
    exact (j.mem_iff _ A).mpr (hs x hx)

theorem map_omega : j (omega hM) = omega hN := by
  have hind : IsInductive F (j (omega hM)) :=
    (j.inductive_iff hM hN _).mpr (omega_inductive hM)
  have hsub := omega_subset_inductive hN hind
  rcases ordinal_subset_initial hN (omega_isOrdinal hN)
      (j.map_isOrdinal (omega_isOrdinal hM)) hsub with heq | hmem
  · exact heq.symm
  · obtain ⟨n, hn, heq⟩ := j.members (omega hM) (omega hN) hmem
    have hnind : IsInductive E n := (j.inductive_iff hM hN n).mp
      (heq ▸ omega_inductive hN)
    exact False.elim (not_mem_self hM n (omega_subset_inductive hM hnind n hn))

theorem natural_iff (n : M) : IsNatural F (j n) ↔ IsNatural E n := by
  rw [← mem_omega hN, ← j.map_omega hM hN, j.mem_iff, mem_omega hM]

theorem relation_iff (f A B : M) :
    IsRelation F (j f) (j A) (j B) ↔ IsRelation E f A B := by
  constructor
  · intro hf z hz
    obtain ⟨x, hx, y, hy, hpair⟩ := hf (j z) ((j.mem_iff z f).mpr hz)
    obtain ⟨a, ha, rfl⟩ := j.members A x hx
    obtain ⟨b, hb, rfl⟩ := j.members B y hy
    exact ⟨a, ha, b, hb, (j.orderedPair_iff hM hN z a b).mp hpair⟩
  · exact j.map_relation hM hN

theorem function_iff (f A B : M) :
    IsFunction F (j f) (j A) (j B) ↔ IsFunction E f A B := by
  constructor
  · intro hf
    refine ⟨⟨(j.relation_iff hM hN f A B).mp hf.1.1, ?_⟩, ?_⟩
    · intro x y z hxy hxz
      apply j.injective
      exact hf.1.2 (j x) (j y) (j z)
        ((j.rel_iff hM hN f x y).mpr hxy) ((j.rel_iff hM hN f x z).mpr hxz)
    · intro x hx
      obtain ⟨y, hxy⟩ := hf.2 (j x) ((j.mem_iff x A).mpr hx)
      obtain ⟨b, _, rfl⟩ := j.members B y (rel_typed hN hf.1.1 hxy).2
      exact ⟨b, (j.rel_iff hM hN f x b).mp hxy⟩
  · exact j.map_function hM hN

theorem finiteSequence_iff (f A : M) :
    IsFiniteSequence F (j f) (j A) ↔ IsFiniteSequence E f A := by
  rw [InternalFiniteSequences.finiteSequence_iff hN,
    InternalFiniteSequences.finiteSequence_iff hM, ← j.map_omega hM hN]
  constructor
  · rintro ⟨n, hn, hf⟩
    obtain ⟨m, hm, rfl⟩ := j.members (omega hM) n hn
    exact ⟨m, hm, (j.function_iff hM hN f m A).mp hf⟩
  · rintro ⟨n, hn, hf⟩
    exact ⟨j n, (j.mem_iff n _).mpr hn, j.map_function hM hN hf⟩

end Boffa.InitialEmbedding
