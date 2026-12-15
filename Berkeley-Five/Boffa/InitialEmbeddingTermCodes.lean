import Boffa.InitialEmbeddingCodes
import Boffa.InternalTermInstructions

/-!
# Initial-embedding transport for actual term programs

Initiality recovers both components of any ordered pair which is already
old. This reflects whole function graphs and the labels of old term
instructions. Term validity and program validity are then preserved and
reflected. These lemmas do not themselves assert that every target program
is old; the concrete forcing-preservation theorem establishes that later.
-/

namespace Boffa.InitialEmbedding

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOmega InternalOrdinals InternalFormulaCodes InternalFiniteSequences
  InternalUnboundedFunctions InternalTermInstructions

universe u v
variable {M : Type u} {N : Type v} {E : M → M → Prop} {F : N → N → Prop}
variable (j : InitialEmbedding E F) (hM : ZFModel E) (hN : ZFModel F)
include hM hN

theorem orderedPair_components_preimage {p : M} {x y : N}
    (hp : IsOrderedPair F (j p) x y) :
    ∃ a b : M, x = j a ∧ y = j b ∧ IsOrderedPair E p a b := by
  have hp' := (isOrderedPair_iff hN (j p) x y).mp hp
  have hxy : F (pair hN x y) (j p) := by
    rw [hp']
    exact (mem_orderedPair hN _ x y).mpr (Or.inr rfl)
  obtain ⟨c, _, hc⟩ := j.members p _ hxy
  have hx : F x (j c) := hc ▸ ((mem_pair hN x x y).mpr (Or.inl rfl))
  have hy : F y (j c) := hc ▸ ((mem_pair hN y x y).mpr (Or.inr rfl))
  obtain ⟨a, _, rfl⟩ := j.members c x hx
  obtain ⟨b, _, rfl⟩ := j.members c y hy
  exact ⟨a, b, rfl, rfl, (j.orderedPair_iff hM hN p a b).mp hp⟩

theorem rel_components_preimage {p : M} {x y : N} (hxy : Rel F (j p) x y) :
    ∃ a b : M, x = j a ∧ y = j b ∧ Rel E p a b := by
  obtain ⟨z, hz, hzp⟩ := hxy
  obtain ⟨q, hqp, rfl⟩ := j.members p z hzp
  obtain ⟨a, b, hxa, hyb, hab⟩ := j.orderedPair_components_preimage hM hN hz
  exact ⟨a, b, hxa, hyb, q, hab, hqp⟩

theorem functionOn_iff (p n : M) : IsFunctionOn F (j p) (j n) ↔ IsFunctionOn E p n := by
  constructor
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, hx, y, hxy⟩ := hp.1 (j z) ((j.mem_iff z p).mpr hz)
      obtain ⟨a, b, rfl, rfl, hab⟩ := j.orderedPair_components_preimage hM hN hxy
      exact ⟨a, (j.mem_iff a n).mp hx, b, hab⟩
    · intro x y z hxy hxz
      exact j.injective (hp.2.1 (j x) (j y) (j z)
        ((j.rel_iff hM hN p x y).mpr hxy) ((j.rel_iff hM hN p x z).mpr hxz))
    · intro x hx
      obtain ⟨y, hxy⟩ := hp.2.2 (j x) ((j.mem_iff x n).mpr hx)
      obtain ⟨a, b, hxa, rfl, hab⟩ := j.rel_components_preimage hM hN hxy
      have hax : a = x := (j.injective hxa).symm
      exact ⟨b, hax ▸ hab⟩
  · exact j.map_functionOn hM hN

omit hM hN in
theorem isOrdinal_iff (a : M) : IsOrdinal F (j a) ↔ IsOrdinal E a := by
  constructor
  · intro ha
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy
      exact (j.mem_iff y a).mp
        (ha.1 (j x) ((j.mem_iff x a).mpr hx) (j y) ((j.mem_iff y x).mpr hy))
    · intro x hx y hy z hz
      exact (j.mem_iff z x).mp
        (ha.2.1 (j x) ((j.mem_iff x a).mpr hx) (j y)
          ((j.mem_iff y x).mpr hy) (j z) ((j.mem_iff z y).mpr hz))
    · intro x hx y hy
      rcases ha.2.2 (j x) ((j.mem_iff x a).mpr hx) (j y)
          ((j.mem_iff y a).mpr hy) with hxy | hxy | hyx
      · exact Or.inl ((j.mem_iff x y).mp hxy)
      · exact Or.inr (Or.inl (j.injective hxy))
      · exact Or.inr (Or.inr ((j.mem_iff y x).mp hyx))
  · exact j.map_isOrdinal

theorem opcode_data_preimage (k : ℕ) {inst : M} {a b : N}
    (hi : Opcode F k (j inst) a b) : ∃ x y : M, a = j x ∧ b = j y := by
  have heq := (opcode_iff_eq hN k (j inst) a b).mp hi
  have houter : IsOrderedPair F (j inst) (numeral hN k) (orderedPair hN a b) :=
    (isOrderedPair_iff hN _ _ _).mpr heq
  obtain ⟨_, q, _, hq, _⟩ := j.orderedPair_components_preimage hM hN houter
  have hinner : IsOrderedPair F (j q) a b :=
    (isOrderedPair_iff hN _ _ _).mpr hq.symm
  obtain ⟨x, y, hax, hby, _⟩ := j.orderedPair_components_preimage hM hN hinner
  exact ⟨x, y, hax, hby⟩

theorem map_term_leaf (x : M) :
    j (InternalTermInstructions.leaf hM x) = InternalTermInstructions.leaf hN (j x) := by
  simp only [InternalTermInstructions.leaf, j.map_instruction hM hN, j.map_numeral hM hN]

theorem term_leaf_iff (inst x : M) : Leaf F (j inst) (j x) ↔ Leaf E inst x :=
  j.opcode_iff hM hN 0 inst x x

theorem map_term_apply (α e r : M) :
    j (InternalTermInstructions.apply hM α e r) =
      InternalTermInstructions.apply hN (j α) (j e) (j r) := by
  simp only [InternalTermInstructions.apply, j.map_instruction hM hN,
    j.map_numeral hM hN, j.map_orderedPair hM hN]

theorem term_apply_iff (inst α e r : M) :
    Apply F (j inst) (j α) (j e) (j r) ↔ Apply E inst α e r := by
  rw [apply_iff_eq hN, ← j.map_term_apply hM hN, j.injective.eq_iff, apply_iff_eq hM]

theorem term_apply_data_preimage {inst : M} {α e r : N}
    (hi : Apply F (j inst) α e r) :
    ∃ a b c : M, α = j a ∧ e = j b ∧ r = j c := by
  obtain ⟨er, her, hi⟩ := hi
  obtain ⟨a, q, hα, herq⟩ := j.opcode_data_preimage hM hN 1 hi
  have her' : IsOrderedPair F (j q) e r := herq ▸ her
  obtain ⟨b, c, he, hr, _⟩ := j.orderedPair_components_preimage hM hN her'
  exact ⟨a, b, c, hα, he, hr⟩

theorem term_validAt_iff (B i inst : M) :
    ValidAt F (j B) (j i) (j inst) ↔ ValidAt E B i inst := by
  constructor
  · rintro (⟨x, hx, hxB⟩ | ⟨α, e, r, hi, hα, he, hr⟩)
    · obtain ⟨a, ha, rfl⟩ := j.members B x hxB
      exact Or.inl ⟨a, (j.term_leaf_iff hM hN inst a).mp hx, ha⟩
    · obtain ⟨a, b, c, rfl, rfl, rfl⟩ := j.term_apply_data_preimage hM hN hi
      exact Or.inr ⟨a, b, c, (j.term_apply_iff hM hN inst a b c).mp hi,
        (j.isOrdinal_iff a).mp hα, (j.code_iff hM hN b).mp he,
        (j.finiteSequence_iff hM hN c i).mp hr⟩
  · rintro (⟨x, hx, hxB⟩ | ⟨α, e, r, hi, hα, he, hr⟩)
    · exact Or.inl ⟨j x, (j.term_leaf_iff hM hN inst x).mpr hx,
        (j.mem_iff x B).mpr hxB⟩
    · exact Or.inr ⟨j α, j e, j r, (j.term_apply_iff hM hN inst α e r).mpr hi,
        j.map_isOrdinal hα, (j.code_iff hM hN e).mpr he,
        (j.finiteSequence_iff hM hN r i).mpr hr⟩

/-- Validity is reflected for already old complete term-program graphs. -/
theorem term_program_iff (B p n : M) :
    InternalTermInstructions.IsProgram F (j B) (j p) (j n) ↔
      InternalTermInstructions.IsProgram E B p n := by
  constructor
  · rintro ⟨hn, hp, hv⟩
    refine ⟨(j.natural_iff hM hN n).mp hn, (j.functionOn_iff hM hN p n).mp hp, ?_⟩
    intro i c hic
    exact (j.term_validAt_iff hM hN B i c).mp
      (hv (j i) (j c) ((j.rel_iff hM hN p i c).mpr hic))
  · rintro ⟨hn, hp, hv⟩
    refine ⟨(j.natural_iff hM hN n).mpr hn, j.map_functionOn hM hN hp, ?_⟩
    intro i c hic
    obtain ⟨a, b, rfl, rfl, hab⟩ := j.rel_components_preimage hM hN hic
    exact (j.term_validAt_iff hM hN B a b).mpr (hv a b hab)

end Boffa.InitialEmbedding
