import Boffa.InternalFiniteSequences
import Boffa.InternalInfiniteCardinals

/-!
# Actual ground instruction and finite-program codes

Five fixed standard numeral tags identify falsity, equality, membership,
implication, and universal quantification. References and variable labels
range over the model's entire internal omega. Program graphs and their
whole code set are actual ground sets; internal finite lengths need not be
externally standard. The finite family of tags does not restrict the
internally finite program domains to externally finite domains.
-/

namespace Boffa.InternalFormulaCodes

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFiniteSequences InternalOmega InternalOrdinals InternalInfiniteCardinals

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def numeral (hZF : ZFModel E) : ℕ → M
  | 0 => empty hZF
  | n + 1 => succ hZF (numeral hZF n)

def Numeral (E : M → M → Prop) : ℕ → M → Prop
  | 0, x => IsEmpty E x
  | n + 1, x => ∃ y : M, Numeral E n y ∧ IsSuccessor E x y

def numeralFormula : ℕ → Formula 1
  | 0 => emptyFormula
  | n + 1 => (((numeralFormula n).rename (unaryVars 0)).and (successorAt 1 0)).exists_

@[simp] theorem realize_numeralFormula (E : M → M → Prop) (n : ℕ) (env : Fin 1 → M) :
    Realize E (numeralFormula n) env ↔ Numeral E n (env 0) := by
  induction n generalizing env with
  | zero => exact realize_emptyFormula E env
  | succ n ih =>
    simp only [numeralFormula, realize_exists, realize_and, realize_rename, ih,
      realize_successorAt, Numeral]
    rfl

def numeralAt {n : ℕ} (k : ℕ) (x : Fin n) : Formula n :=
  (numeralFormula k).rename (unaryVars x)

@[simp] theorem realize_numeralAt (E : M → M → Prop) {n : ℕ}
    (k : ℕ) (x : Fin n) (env : Fin n → M) :
    Realize E (numeralAt k x) env ↔ Numeral E k (env x) := by
  simp only [numeralAt, realize_rename, realize_numeralFormula]
  rfl

theorem numeral_iff_eq (hZF : ZFModel E) (n : ℕ) (x : M) :
    Numeral E n x ↔ x = numeral hZF n := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun h => empty_unique hZF h, fun h => h.symm ▸ mem_empty hZF⟩
  | succ n ih =>
    simp only [Numeral, ih, isSuccessor_iff hZF, numeral]
    constructor
    · rintro ⟨y, rfl, hx⟩
      exact hx
    · intro hx
      exact ⟨numeral hZF n, rfl, hx⟩

theorem numeral_mem_omega (hZF : ZFModel E) (n : ℕ) : E (numeral hZF n) (omega hZF) := by
  induction n with
  | zero => exact empty_mem_omega hZF
  | succ n ih => exact succ_mem_omega hZF ih

theorem numeral_natural (hZF : ZFModel E) (n : ℕ) : IsNatural E (numeral hZF n) :=
  (mem_omega hZF _).mp (numeral_mem_omega hZF n)

theorem numeral_injective (hZF : ZFModel E) : Function.Injective (numeral hZF) := by
  intro n
  induction n with
  | zero =>
    intro m h
    cases m with
    | zero => rfl
    | succ m => exact False.elim (succ_ne_empty hZF (numeral hZF m) h.symm)
  | succ n ih =>
    intro m h
    cases m with
    | zero => exact False.elim (succ_ne_empty hZF (numeral hZF n) h)
    | succ m =>
      exact congrArg Nat.succ (ih (ordinal_succ_injective hZF
        (natural_isOrdinal hZF (numeral_mem_omega hZF n)) h))

noncomputable def instruction (hZF : ZFModel E) (tag a b : M) : M :=
  orderedPair hZF tag (orderedPair hZF a b)

def IsInstruction (E : M → M → Prop) (c tag a b : M) : Prop :=
  ∃ ab : M, IsOrderedPair E c tag ab ∧ IsOrderedPair E ab a b

def fourVars {n : ℕ} (a b c d : Fin n) : Fin 4 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))

/-- Slots `[c,tag,a,b]`. -/
def instructionFormula : Formula 4 :=
  ((orderedPairAt 1 2 0).and (orderedPairAt 0 3 4)).exists_

@[simp] theorem realize_instructionFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E instructionFormula env ↔
      IsInstruction E (env 0) (env 1) (env 2) (env 3) := by
  simp only [instructionFormula, realize_exists, realize_and,
    realize_orderedPairAt, IsInstruction]
  rfl

def instructionAt {n : ℕ} (c tag a b : Fin n) : Formula n :=
  instructionFormula.rename (fourVars c tag a b)

@[simp] theorem realize_instructionAt (E : M → M → Prop) {n : ℕ}
    (c tag a b : Fin n) (env : Fin n → M) :
    Realize E (instructionAt c tag a b) env ↔
      IsInstruction E (env c) (env tag) (env a) (env b) := by
  simp only [instructionAt, realize_rename, realize_instructionFormula]
  rfl

theorem isInstruction_iff_eq (hZF : ZFModel E) (c tag a b : M) :
    IsInstruction E c tag a b ↔ c = instruction hZF tag a b := by
  constructor
  · rintro ⟨ab, hc, hab⟩
    exact ((isOrderedPair_iff hZF c tag ab).mp hc).trans
      (congrArg (orderedPair hZF tag) ((isOrderedPair_iff hZF ab a b).mp hab))
  · rintro rfl
    exact ⟨orderedPair hZF a b, (isOrderedPair_iff hZF _ _ _).mpr rfl,
      (isOrderedPair_iff hZF _ _ _).mpr rfl⟩

theorem instruction_eq_iff (hZF : ZFModel E) (tag a b tag' a' b' : M) :
    instruction hZF tag a b = instruction hZF tag' a' b' ↔
      tag = tag' ∧ a = a' ∧ b = b' := by
  simp only [instruction, orderedPair_eq_iff]

def Opcode (E : M → M → Prop) (k : ℕ) (c a b : M) : Prop :=
  ∃ tag : M, Numeral E k tag ∧ IsInstruction E c tag a b

/-- Slots `[c,a,b]`; k is one fixed standard tag, not a ground quantifier. -/
def opcodeFormula (k : ℕ) : Formula 3 :=
  ((numeralAt k 0).and (instructionAt 1 0 2 3)).exists_

@[simp] theorem realize_opcodeFormula (E : M → M → Prop) (k : ℕ) (env : Fin 3 → M) :
    Realize E (opcodeFormula k) env ↔ Opcode E k (env 0) (env 1) (env 2) := by
  simp only [opcodeFormula, realize_exists, realize_and, realize_numeralAt,
    realize_instructionAt, Opcode]
  rfl

def opcodeAt {n : ℕ} (k : ℕ) (c a b : Fin n) : Formula n :=
  (opcodeFormula k).rename (ternaryVars c a b)

@[simp] theorem realize_opcodeAt (E : M → M → Prop) {n : ℕ}
    (k : ℕ) (c a b : Fin n) (env : Fin n → M) :
    Realize E (opcodeAt k c a b) env ↔ Opcode E k (env c) (env a) (env b) := by
  simp only [opcodeAt, realize_rename, realize_opcodeFormula]
  rfl

theorem opcode_iff_eq (hZF : ZFModel E) (k : ℕ) (c a b : M) :
    Opcode E k c a b ↔ c = instruction hZF (numeral hZF k) a b := by
  simp only [Opcode, numeral_iff_eq hZF, isInstruction_iff_eq hZF]
  constructor
  · rintro ⟨tag, rfl, hc⟩
    exact hc
  · intro hc
    exact ⟨numeral hZF k, rfl, hc⟩

theorem opcode_injective (hZF : ZFModel E) {k l : ℕ} {c a b a' b' : M}
    (hk : Opcode E k c a b) (hl : Opcode E l c a' b') : k = l ∧ a = a' ∧ b = b' := by
  have heq := ((opcode_iff_eq hZF k c a b).mp hk).symm.trans
    ((opcode_iff_eq hZF l c a' b').mp hl)
  have h := (instruction_eq_iff hZF _ _ _ _ _ _).mp heq
  exact ⟨numeral_injective hZF h.1, h.2⟩

def naturalAt {n : ℕ} (x : Fin n) : Formula n := naturalFormula.rename (unaryVars x)

@[simp] theorem realize_naturalAt (E : M → M → Prop) {n : ℕ}
    (x : Fin n) (env : Fin n → M) :
    Realize E (naturalAt x) env ↔ IsNatural E (env x) := by
  simp only [naturalAt, realize_rename, realize_naturalFormula]
  rfl

/-- All natural tagged instruction triples form an actual ground product. -/
noncomputable def instructionSet (hZF : ZFModel E) : M :=
  product hZF (omega hZF) (product hZF (omega hZF) (omega hZF))

def IsInstructionSet (E : M → M → Prop) (C : M) : Prop :=
  ∀ c : M, E c C ↔ ∃ tag a b : M,
    IsNatural E tag ∧ IsNatural E a ∧ IsNatural E b ∧ IsInstruction E c tag a b

def instructionSetFormula : Formula 1 :=
  .all ((Formula.member 0 1).iff
    (((naturalAt 2).and ((naturalAt 1).and ((naturalAt 0).and
      (instructionAt 3 2 1 0)))).exists_.exists_.exists_))

@[simp] theorem realize_instructionSetFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E instructionSetFormula env ↔ IsInstructionSet E (env 0) := by
  simp only [instructionSetFormula, Realize, realize_iff, realize_exists,
    realize_and, realize_naturalAt, realize_instructionAt, IsInstructionSet]
  rfl

def instructionSetAt {n : ℕ} (C : Fin n) : Formula n :=
  instructionSetFormula.rename (unaryVars C)

@[simp] theorem realize_instructionSetAt (E : M → M → Prop) {n : ℕ}
    (C : Fin n) (env : Fin n → M) :
    Realize E (instructionSetAt C) env ↔ IsInstructionSet E (env C) := by
  simp only [instructionSetAt, realize_rename, realize_instructionSetFormula]
  rfl

theorem instructionSet_isInstructionSet (hZF : ZFModel E) :
    IsInstructionSet E (instructionSet hZF) := by
  intro c
  constructor
  · intro hc
    obtain ⟨tag, htag, ab, hab, hpair⟩ := (mem_product hZF c _ _).mp hc
    obtain ⟨a, ha, b, hb, hab'⟩ := (mem_product hZF ab _ _).mp hab
    exact ⟨tag, a, b, (mem_omega hZF tag).mp htag,
      (mem_omega hZF a).mp ha, (mem_omega hZF b).mp hb, ab,
      (isOrderedPair_iff hZF c tag ab).mpr hpair,
      (isOrderedPair_iff hZF ab a b).mpr hab'⟩
  · rintro ⟨tag, a, b, htag, ha, hb, hc⟩
    apply (mem_product hZF c _ _).mpr
    refine ⟨tag, (mem_omega hZF tag).mpr htag, orderedPair hZF a b,
      (mem_product hZF _ _ _).mpr ⟨a, (mem_omega hZF a).mpr ha,
        b, (mem_omega hZF b).mpr hb, rfl⟩, ?_⟩
    exact (isInstruction_iff_eq hZF c tag a b).mp hc

theorem isInstructionSet_iff_eq (hZF : ZFModel E) (C : M) :
    IsInstructionSet E C ↔ C = instructionSet hZF := by
  constructor
  · intro hC
    exact hZF.extensionality C (instructionSet hZF)
      (fun c => (hC c).trans (instructionSet_isInstructionSet hZF c).symm)
  · rintro rfl
    exact instructionSet_isInstructionSet hZF

theorem opcode_mem_instructionSet (hZF : ZFModel E) {k : ℕ} {c a b : M}
    (ha : IsNatural E a) (hb : IsNatural E b) (hc : Opcode E k c a b) :
    E c (instructionSet hZF) := by
  apply (instructionSet_isInstructionSet hZF c).mpr
  exact ⟨numeral hZF k, a, b, numeral_natural hZF k, ha, hb,
    (isInstruction_iff_eq hZF _ _ _ _).mpr ((opcode_iff_eq hZF _ _ _ _).mp hc)⟩

/-- Implication and universal instructions refer only to earlier positions.
Atomic variable labels range over all internal naturals. -/
def ValidInstruction (E : M → M → Prop) (i c : M) : Prop :=
  ∃ a b : M, IsNatural E a ∧ IsNatural E b ∧
    (Opcode E 0 c a b ∨ Opcode E 1 c a b ∨ Opcode E 2 c a b ∨
      (Opcode E 3 c a b ∧ E a i ∧ E b i) ∨ (Opcode E 4 c a b ∧ E a i))

/-- Slots `[i,c]`. -/
def validInstructionFormula : Formula 2 :=
  ((naturalAt 1).and ((naturalAt 0).and
    ((opcodeAt 0 3 1 0).or ((opcodeAt 1 3 1 0).or ((opcodeAt 2 3 1 0).or
      (((opcodeAt 3 3 1 0).and ((Formula.member 1 2).and (Formula.member 0 2))).or
        ((opcodeAt 4 3 1 0).and (Formula.member 1 2)))))))).exists_.exists_

@[simp] theorem realize_validInstructionFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E validInstructionFormula env ↔ ValidInstruction E (env 0) (env 1) := by
  simp only [validInstructionFormula, realize_exists, realize_and, realize_or,
    Realize, realize_naturalAt, realize_opcodeAt, ValidInstruction]
  rfl

def validInstructionAt {n : ℕ} (i c : Fin n) : Formula n :=
  validInstructionFormula.rename (binaryVars i c)

@[simp] theorem realize_validInstructionAt (E : M → M → Prop) {n : ℕ}
    (i c : Fin n) (env : Fin n → M) :
    Realize E (validInstructionAt i c) env ↔ ValidInstruction E (env i) (env c) := by
  simp only [validInstructionAt, realize_rename, realize_validInstructionFormula]
  rfl

theorem validInstruction_mem_instructionSet (hZF : ZFModel E) {i c : M}
    (hc : ValidInstruction E i c) : E c (instructionSet hZF) := by
  obtain ⟨a, b, ha, hb, hc⟩ := hc
  rcases hc with hc | hc | hc | ⟨hc, _, _⟩ | ⟨hc, _⟩ <;>
    exact opcode_mem_instructionSet hZF ha hb hc

def IsProgram (E : M → M → Prop) (p n : M) : Prop :=
  IsNatural E n ∧ ∃ C : M, IsInstructionSet E C ∧ IsFunction E p n C ∧
    ∀ i c : M, Rel E p i c → ValidInstruction E i c

/-- Slots `[p,n]`; the unique actual instruction set is quantified internally. -/
def programFormula : Formula 2 :=
  (naturalAt 1).and (((instructionSetAt 0).and
    ((functionFormula.rename (ternaryVars 1 2 0)).and
      (.all (.all ((relAt 3 1 0).implies (validInstructionAt 1 0)))))).exists_)

@[simp] theorem realize_programFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E programFormula env ↔ IsProgram E (env 0) (env 1) := by
  simp only [programFormula, realize_and, realize_exists, realize_naturalAt,
    realize_instructionSetAt, realize_rename, realize_functionFormula,
    Realize, realize_relAt, realize_validInstructionAt, IsProgram]
  rfl

def programAt {n : ℕ} (p d : Fin n) : Formula n :=
  programFormula.rename (binaryVars p d)

@[simp] theorem realize_programAt (E : M → M → Prop) {n : ℕ}
    (p d : Fin n) (env : Fin n → M) :
    Realize E (programAt p d) env ↔ IsProgram E (env p) (env d) := by
  simp only [programAt, realize_rename, realize_programFormula]
  rfl

theorem isProgram_iff (hZF : ZFModel E) (p n : M) :
    IsProgram E p n ↔ IsNatural E n ∧ IsFunction E p n (instructionSet hZF) ∧
      ∀ i c : M, Rel E p i c → ValidInstruction E i c := by
  constructor
  · rintro ⟨hn, C, hC, hp, hvalid⟩
    have heq := (isInstructionSet_iff_eq hZF C).mp hC
    exact ⟨hn, heq ▸ hp, hvalid⟩
  · rintro ⟨hn, hp, hvalid⟩
    exact ⟨hn, instructionSet hZF, instructionSet_isInstructionSet hZF, hp, hvalid⟩

theorem program_function (hZF : ZFModel E) {p n : M} (hp : IsProgram E p n) :
    IsFunction E p n (instructionSet hZF) := ((isProgram_iff hZF p n).mp hp).2.1

theorem program_valid {p n i c : M} (hp : IsProgram E p n) (hic : Rel E p i c) :
    ValidInstruction E i c := by
  obtain ⟨_, _, _, _, hvalid⟩ := hp
  exact hvalid i c hic

theorem program_finiteSequence (hZF : ZFModel E) {p n : M} (hp : IsProgram E p n) :
    IsFiniteSequence E p (instructionSet hZF) :=
  ⟨n, hp.1, program_function hZF hp⟩

theorem program_index_natural (hZF : ZFModel E) {p n i c : M}
    (hp : IsProgram E p n) (hic : Rel E p i c) : IsNatural E i := by
  have hin := (rel_typed hZF (program_function hZF hp).1.1 hic).1
  exact (mem_omega hZF i).mp (omega_transitive hZF n ((mem_omega hZF n).mpr hp.1) i hin)

theorem program_length_unique (hZF : ZFModel E) {p n m : M}
    (hn : IsProgram E p n) (hm : IsProgram E p m) : n = m := by
  have hfn := program_function hZF hn
  have hfm := program_function hZF hm
  apply hZF.extensionality
  intro i
  constructor
  · intro hi
    obtain ⟨c, hic⟩ := hfn.2 i hi
    exact (rel_typed hZF hfm.1.1 hic).1
  · intro hi
    obtain ⟨c, hic⟩ := hfm.2 i hi
    exact (rel_typed hZF hfn.1.1 hic).1

/-- A formula program has a nonempty internal finite domain and a last node. -/
def IsCode (E : M → M → Prop) (p : M) : Prop :=
  ∃ n d : M, IsNatural E n ∧ IsSuccessor E d n ∧ IsProgram E p d

def codeFormula : Formula 1 :=
  ((naturalAt 1).and ((successorAt 0 1).and (programAt 2 0))).exists_.exists_

@[simp] theorem realize_codeFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E codeFormula env ↔ IsCode E (env 0) := by
  simp only [codeFormula, realize_exists, realize_and, realize_naturalAt,
    realize_successorAt, realize_programAt, IsCode]
  rfl

def codeAt {n : ℕ} (p : Fin n) : Formula n := codeFormula.rename (unaryVars p)

@[simp] theorem realize_codeAt (E : M → M → Prop) {n : ℕ}
    (p : Fin n) (env : Fin n → M) :
    Realize E (codeAt p) env ↔ IsCode E (env p) := by
  simp only [codeAt, realize_rename, realize_codeFormula]
  rfl

theorem isCode_iff (hZF : ZFModel E) (p : M) :
    IsCode E p ↔ ∃ n : M, E n (omega hZF) ∧ IsProgram E p (succ hZF n) := by
  constructor
  · rintro ⟨n, d, hn, hd, hp⟩
    exact ⟨n, (mem_omega hZF n).mpr hn, (isSuccessor_iff hZF d n).mp hd ▸ hp⟩
  · rintro ⟨n, hn, hp⟩
    exact ⟨n, succ hZF n, (mem_omega hZF n).mp hn, (isSuccessor_iff hZF _ _).mpr rfl, hp⟩

theorem code_finiteSequence (hZF : ZFModel E) {p : M} (hp : IsCode E p) :
    IsFiniteSequence E p (instructionSet hZF) := by
  obtain ⟨_, _, _, _, hp⟩ := hp
  exact program_finiteSequence hZF hp

theorem code_last_index_unique (hZF : ZFModel E) {p n m : M}
    (hn : IsProgram E p (succ hZF n)) (hm : IsProgram E p (succ hZF m))
    (hnω : E n (omega hZF)) : n = m :=
  ordinal_succ_injective hZF (natural_isOrdinal hZF hnω) (program_length_unique hZF hn hm)

def IsCodes (E : M → M → Prop) (C : M) : Prop :=
  ∀ p : M, E p C ↔ IsCode E p

/-- The whole actual program-code set, with its sole output variable `[C]`. -/
def codesFormula : Formula 1 :=
  .all ((Formula.member 0 1).iff (codeAt 0))

@[simp] theorem realize_codesFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E codesFormula env ↔ IsCodes E (env 0) := by
  simp only [codesFormula, Realize, realize_iff, realize_codeAt, IsCodes]
  rfl

def codesAt {n : ℕ} (C : Fin n) : Formula n := codesFormula.rename (unaryVars C)

@[simp] theorem realize_codesAt (E : M → M → Prop) {n : ℕ}
    (C : Fin n) (env : Fin n → M) :
    Realize E (codesAt C) env ↔ IsCodes E (env C) := by
  simp only [codesAt, realize_rename, realize_codesFormula]
  rfl

theorem exists_codes (hZF : ZFModel E) : ∃ C : M, IsCodes E C := by
  obtain ⟨C, hC⟩ := hZF.separation 0 codeFormula Fin.elim0
    (finiteSequences hZF (instructionSet hZF))
  refine ⟨C, ?_⟩
  intro p
  rw [hC p, realize_codeFormula]
  change (E p (finiteSequences hZF (instructionSet hZF)) ∧ IsCode E p) ↔ _
  exact ⟨fun h => h.2,
    fun h => ⟨(mem_finiteSequences hZF _ p).mpr (code_finiteSequence hZF h), h⟩⟩

noncomputable def codes (hZF : ZFModel E) : M := Classical.choose (exists_codes hZF)

theorem codes_isCodes (hZF : ZFModel E) : IsCodes E (codes hZF) :=
  Classical.choose_spec (exists_codes hZF)

theorem mem_codes (hZF : ZFModel E) (p : M) : E p (codes hZF) ↔ IsCode E p :=
  codes_isCodes hZF p

theorem isCodes_iff_eq (hZF : ZFModel E) (C : M) :
    IsCodes E C ↔ C = codes hZF := by
  constructor
  · intro hC
    exact hZF.extensionality C (codes hZF) (fun p => (hC p).trans (mem_codes hZF p).symm)
  · rintro rfl
    exact codes_isCodes hZF

theorem exists_unique_codes (hZF : ZFModel E) : ∃! C : M, IsCodes E C :=
  ⟨codes hZF, codes_isCodes hZF, fun C hC => (isCodes_iff_eq hZF C).mp hC⟩

theorem codes_subset_finiteSequences (hZF : ZFModel E) :
    Subset E (codes hZF) (finiteSequences hZF (instructionSet hZF)) := by
  intro p hp
  exact (mem_finiteSequences hZF _ p).mpr (code_finiteSequence hZF ((mem_codes hZF p).mp hp))

end Boffa.InternalFormulaCodes
