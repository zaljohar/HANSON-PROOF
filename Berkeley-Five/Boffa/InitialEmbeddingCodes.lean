import Boffa.InitialEmbeddingNaturals
import Boffa.InternalFormulaCodes

/-!
# Instruction and program-code transport through an initial embedding

Actual products, omega, standard numeral tags, instruction triples, and
validity of old program graphs are preserved and reflected. Every target
natural is old by initiality and preserved omega. These lemmas do not
assert that all target program graphs are old: that further conclusion
requires the forcing extension's no-new-finite-sequences theorem.
-/

namespace Boffa.InitialEmbedding

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOmega InternalFormulaCodes

universe u v
variable {M : Type u} {N : Type v} {E : M → M → Prop} {F : N → N → Prop}
variable (j : InitialEmbedding E F) (hM : ZFModel E) (hN : ZFModel F)
include hM hN

theorem map_product (A B : M) : j (product hM A B) = product hN (j A) (j B) := by
  apply hN.extensionality
  intro z
  rw [j.member_image, mem_product hN]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_product hM p A B).mp hp
    exact ⟨j a, (j.mem_iff a A).mpr ha, j b, (j.mem_iff b B).mpr hb,
      j.map_orderedPair hM hN a b⟩
  · rintro ⟨a, ha, b, hb, hz⟩
    obtain ⟨x, hx, rfl⟩ := j.members A a ha
    obtain ⟨y, hy, rfl⟩ := j.members B b hb
    exact ⟨orderedPair hM x y, (mem_product hM _ A B).mpr ⟨x, hx, y, hy, rfl⟩,
      hz.trans (j.map_orderedPair hM hN x y).symm⟩

theorem map_numeral (n : ℕ) : j (numeral hM n) = numeral hN n := by
  induction n with
  | zero => exact j.map_empty hM hN
  | succ n ih =>
    change j (succ hM (numeral hM n)) = succ hN (numeral hN n)
    rw [j.map_succ hM hN, ih]

theorem numeral_iff (k : ℕ) (x : M) : Numeral F k (j x) ↔ Numeral E k x := by
  rw [numeral_iff_eq hN, ← j.map_numeral hM hN, j.injective.eq_iff, numeral_iff_eq hM]

theorem natural_preimage {x : N} (hx : IsNatural F x) :
    ∃ n : M, IsNatural E n ∧ x = j n := by
  have hxω := (mem_omega hN x).mpr hx
  rw [← j.map_omega hM hN] at hxω
  obtain ⟨n, hn, hxn⟩ := j.members (omega hM) x hxω
  exact ⟨n, (mem_omega hM n).mp hn, hxn⟩

theorem successor_iff (s x : M) : IsSuccessor F (j s) (j x) ↔ IsSuccessor E s x := by
  rw [isSuccessor_iff hN, ← j.map_succ hM hN, j.injective.eq_iff, isSuccessor_iff hM]

theorem map_instruction (tag a b : M) :
    j (instruction hM tag a b) = instruction hN (j tag) (j a) (j b) := by
  simp only [instruction, j.map_orderedPair hM hN]

theorem instruction_iff (c tag a b : M) :
    IsInstruction F (j c) (j tag) (j a) (j b) ↔ IsInstruction E c tag a b := by
  rw [isInstruction_iff_eq hN, ← j.map_instruction hM hN,
    j.injective.eq_iff, isInstruction_iff_eq hM]

theorem opcode_iff (k : ℕ) (c a b : M) :
    Opcode F k (j c) (j a) (j b) ↔ Opcode E k c a b := by
  rw [opcode_iff_eq hN, ← j.map_numeral hM hN, ← j.map_instruction hM hN,
    j.injective.eq_iff, opcode_iff_eq hM]

theorem map_instructionSet : j (instructionSet hM) = instructionSet hN := by
  simp only [instructionSet, j.map_product hM hN, j.map_omega hM hN]

/-- Natural variable labels and backward references retain their exact meaning. -/
theorem validInstruction_iff (i c : M) :
    ValidInstruction F (j i) (j c) ↔ ValidInstruction E i c := by
  constructor
  · rintro ⟨a, b, ha, hb, hops⟩
    obtain ⟨a, haGround, rfl⟩ := j.natural_preimage hM hN ha
    obtain ⟨b, hbGround, rfl⟩ := j.natural_preimage hM hN hb
    refine ⟨a, b, haGround, hbGround, ?_⟩
    simpa only [j.opcode_iff hM hN, j.mem_iff] using hops
  · rintro ⟨a, b, ha, hb, hops⟩
    refine ⟨j a, j b, (j.natural_iff hM hN a).mpr ha,
      (j.natural_iff hM hN b).mpr hb, ?_⟩
    simpa only [j.opcode_iff hM hN, j.mem_iff] using hops

/-- Program validity covers every edge of the actual image graph. -/
theorem program_iff (p n : M) : IsProgram F (j p) (j n) ↔ IsProgram E p n := by
  rw [isProgram_iff hN, ← j.map_instructionSet hM hN,
    j.natural_iff hM hN, j.function_iff hM hN, isProgram_iff hM]
  constructor
  · rintro ⟨hn, hp, hv⟩
    refine ⟨hn, hp, ?_⟩
    intro i c hic
    exact (j.validInstruction_iff hM hN i c).mp
      (hv (j i) (j c) ((j.rel_iff hM hN p i c).mpr hic))
  · rintro ⟨hn, hp, hv⟩
    refine ⟨hn, hp, ?_⟩
    intro i c hic
    have htyped := rel_typed hN (j.map_relation hM hN hp.1.1) hic
    obtain ⟨a, _, rfl⟩ := j.members n i htyped.1
    obtain ⟨b, _, rfl⟩ := j.members (instructionSet hM) c htyped.2
    exact (j.validInstruction_iff hM hN a b).mpr
      (hv a b ((j.rel_iff hM hN p a b).mp hic))

/-- This reflects codes already represented by an old graph. It does not
postulate that every target code has such a representative. -/
theorem code_iff (p : M) : IsCode F (j p) ↔ IsCode E p := by
  rw [isCode_iff hN, isCode_iff hM]
  constructor
  · rintro ⟨n, hn, hp⟩
    obtain ⟨n, hn', rfl⟩ := j.natural_preimage hM hN ((mem_omega hN n).mp hn)
    rw [← j.map_succ hM hN] at hp
    exact ⟨n, (mem_omega hM n).mpr hn', (j.program_iff hM hN p _).mp hp⟩
  · rintro ⟨n, hn, hp⟩
    refine ⟨j n, ?_, ?_⟩
    · rw [← j.map_omega hM hN]
      exact (j.mem_iff n (omega hM)).mpr hn
    · rw [← j.map_succ hM hN]
      exact (j.program_iff hM hN p _).mpr hp

theorem map_codes_subset : Subset F (j (codes hM)) (codes hN) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := j.members (codes hM) p hp
  exact (mem_codes hN (j q)).mpr ((j.code_iff hM hN q).mpr ((mem_codes hM q).mp hq))

end Boffa.InitialEmbedding
