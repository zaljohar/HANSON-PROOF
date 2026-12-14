import Boffa.InternalSatisfactionLaws

/-!
# Actual finite formula-program constructors

Empty programs and one-instruction extensions are actual ground graphs.
The validity proofs keep all variable labels internal and require compound
references to point into the actual earlier domain. The constructors preserve
the entire old graph. Concrete satisfaction of an appended node is governed
by the old actual evaluation history, giving atomic one-node code witnesses
without an assumed semantic or satisfaction callback.
-/

namespace Boffa.InternalFormulaProgramBuilders

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalFunctionRestrictions InternalUnboundedFunctions
  InternalOmega InternalOrdinals InternalFiniteSequences InternalFormulaCodes
  InternalProgramEvaluation InternalSatisfactionStep InternalSatisfactionLaws
  InternalSetSatisfaction

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The empty graph is a valid program of internal length zero. -/
theorem empty_program (hZF : ZFModel E) : IsProgram E (empty hZF) (empty hZF) := by
  apply (isProgram_iff hZF _ _).mpr
  refine ⟨numeral_natural hZF 0, isFunction_empty hZF _, ?_⟩
  intro i c hic
  exact False.elim (not_rel_empty hZF i c hic)

/-- Append a tagged instruction to the actual graph at its old length. -/
noncomputable def append (hZF : ZFModel E) (p n : M) (k : ℕ) (a b : M) : M :=
  update hZF p n (instruction hZF (numeral hZF k) a b)

theorem opcode_instruction (hZF : ZFModel E) (k : ℕ) (a b : M) :
    Opcode E k (instruction hZF (numeral hZF k) a b) a b :=
  (opcode_iff_eq hZF _ _ _ _).mpr rfl

/-- An arbitrary proved valid instruction extends a valid internal program. -/
theorem update_program (hZF : ZFModel E) {p n inst : M}
    (hp : IsProgram E p n) (hinst : ValidInstruction E n inst) :
    IsProgram E (update hZF p n inst) (succ hZF n) := by
  apply (isProgram_iff hZF _ _).mpr
  refine ⟨(mem_omega hZF _).mp (succ_mem_omega hZF ((mem_omega hZF n).mpr hp.1)),
    function_update_on_succ hZF (program_function hZF hp)
      (validInstruction_mem_instructionSet hZF hinst), ?_⟩
  intro i c hic
  rcases (rel_update hZF p n inst i c).mp hic with hold | ⟨rfl, rfl⟩
  · exact program_valid hp hold
  · exact hinst

theorem append_program (hZF : ZFModel E) {p n : M} (k : ℕ) (a b : M)
    (hp : IsProgram E p n)
    (hinst : ValidInstruction E n (instruction hZF (numeral hZF k) a b)) :
    IsProgram E (append hZF p n k a b) (succ hZF n) :=
  update_program hZF hp hinst

theorem append0 (hZF : ZFModel E) {p n a b : M} (hp : IsProgram E p n)
    (ha : IsNatural E a) (hb : IsNatural E b) :
    IsProgram E (append hZF p n 0 a b) (succ hZF n) :=
  append_program hZF 0 a b hp
    ⟨a, b, ha, hb, Or.inl (opcode_instruction hZF 0 a b)⟩

theorem append1 (hZF : ZFModel E) {p n a b : M} (hp : IsProgram E p n)
    (ha : IsNatural E a) (hb : IsNatural E b) :
    IsProgram E (append hZF p n 1 a b) (succ hZF n) :=
  append_program hZF 1 a b hp
    ⟨a, b, ha, hb, Or.inr (Or.inl (opcode_instruction hZF 1 a b))⟩

theorem append2 (hZF : ZFModel E) {p n a b : M} (hp : IsProgram E p n)
    (ha : IsNatural E a) (hb : IsNatural E b) :
    IsProgram E (append hZF p n 2 a b) (succ hZF n) :=
  append_program hZF 2 a b hp
    ⟨a, b, ha, hb, Or.inr (Or.inr (Or.inl (opcode_instruction hZF 2 a b)))⟩

theorem index_natural (hZF : ZFModel E) {p n a : M}
    (hp : IsProgram E p n) (ha : E a n) : IsNatural E a :=
  (mem_omega hZF a).mp (omega_transitive hZF n ((mem_omega hZF n).mpr hp.1) a ha)

theorem append3 (hZF : ZFModel E) {p n a b : M} (hp : IsProgram E p n)
    (ha : E a n) (hb : E b n) :
    IsProgram E (append hZF p n 3 a b) (succ hZF n) :=
  append_program hZF 3 a b hp
    ⟨a, b, index_natural hZF hp ha, index_natural hZF hp hb,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨opcode_instruction hZF 3 a b, ha, hb⟩)))⟩

theorem append4 (hZF : ZFModel E) {p n a b : M} (hp : IsProgram E p n)
    (ha : E a n) (hb : IsNatural E b) :
    IsProgram E (append hZF p n 4 a b) (succ hZF n) :=
  append_program hZF 4 a b hp
    ⟨a, b, index_natural hZF hp ha, hb,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨opcode_instruction hZF 4 a b, ha⟩)))⟩

/-- Every valid one-step extension is a nonempty actual formula code. -/
theorem update_code (hZF : ZFModel E) {p n inst : M}
    (hp : IsProgram E p n) (hinst : ValidInstruction E n inst) :
    IsCode E (update hZF p n inst) :=
  (isCode_iff hZF _).mpr
    ⟨n, (mem_omega hZF n).mpr hp.1, update_program hZF hp hinst⟩

theorem successor_program_code (hZF : ZFModel E) {p n : M}
    (hn : IsNatural E n) (hp : IsProgram E p (succ hZF n)) : IsCode E p :=
  (isCode_iff hZF p).mpr ⟨n, (mem_omega hZF n).mpr hn, hp⟩

theorem append_prefix (hZF : ZFModel E) (p n : M) (k : ℕ) (a b : M) :
    Subset E p (append hZF p n k a b) := update_extends hZF _ _ _

theorem append_isRestriction (hZF : ZFModel E) {p n : M} (hp : IsProgram E p n)
    (k : ℕ) (a b : M) : IsRestriction E p (append hZF p n k a b) n :=
  program_update_prefix hZF (functionOn_of_function (program_function hZF hp))

theorem rel_append (hZF : ZFModel E) (p n : M) (k : ℕ) (a b i c : M) :
    Rel E (append hZF p n k a b) i c ↔
      Rel E p i c ∨ (i = n ∧ c = instruction hZF (numeral hZF k) a b) :=
  rel_update hZF _ _ _ _ _

theorem rel_append_at (hZF : ZFModel E) (p n : M) (k : ℕ) (a b : M) :
    Rel E (append hZF p n k a b) n (instruction hZF (numeral hZF k) a b) :=
  rel_update_at hZF _ _ _

/-- Restricting to a natural initial domain preserves every reference's
original local backward-reference requirement. -/
theorem restrict_program (hZF : ZFModel E) {p n d : M}
    (hp : IsProgram E p n) (hd : IsNatural E d) (hdn : Subset E d n) :
    IsProgram E (restrict hZF p d) d := by
  apply (isProgram_iff hZF _ _).mpr
  refine ⟨hd, restrict_function hZF (program_function hZF hp) hdn, ?_⟩
  intro i c hic
  exact program_valid hp ((rel_restrict hZF p d i c).mp hic).1

/-- The fixed Sat predicate for an appended node reads the entire old
actual evaluation history. This also covers nonstandard finite lengths. -/
theorem append_sat_iff (hZF : ZFModel E) {A p n f : M}
    (hn : IsNatural E n) (hf : IsTruthEvaluation hZF A p n f)
    (k : ℕ) (a b s : M) :
    Sat E A (append hZF p n k a b) s ↔
      IsFiniteSequence E s A ∧
        HoldsStep E (instruction hZF (numeral hZF k) a b) f A s := by
  have hnord := natural_isOrdinal hZF ((mem_omega hZF n).mpr hn)
  have hsucc : IsNatural E (succ hZF n) :=
    (mem_omega hZF _).mp (succ_mem_omega hZF ((mem_omega hZF n).mpr hn))
  have hp' : IsFunctionOn E (append hZF p n k a b) (succ hZF n) :=
    functionOn_update hZF hf.1 (not_mem_self hZF n)
  obtain ⟨g, hg, _⟩ := exists_unique_finite_evaluation hZF operationFormula
    (parameters A (finiteSequences hZF A)) hsucc hp'
    (totalOnProgram hZF A (finiteSequences hZF A) (append hZF p n k a b) (succ hZF n))
  obtain ⟨V, hnV⟩ := hg.2.1.2.2 n ((mem_succ hZF n n).mpr (Or.inr rfl))
  have hlast := sat_iff_last_mem hZF hsucc hg (isSuccessor_iff hZF _ _ |>.mpr rfl) hnV s
  have hnode := node_truth_iff hZF hg (rel_append_at hZF p n k a b) hnV s
  have hhistory : restrict hZF g n = f :=
    evaluation_update_restrict hZF hnord
      (totalOnProgram hZF A (finiteSequences hZF A) p n) hf hg
  exact hlast.trans (hhistory ▸ hnode)

/-- A one-node program is an actual graph, with no external sequence coding. -/
noncomputable def singletonProgram (hZF : ZFModel E) (k : ℕ) (a b : M) : M :=
  append hZF (empty hZF) (empty hZF) k a b

theorem singleton_program0 (hZF : ZFModel E) {a b : M}
    (ha : IsNatural E a) (hb : IsNatural E b) :
    IsProgram E (singletonProgram hZF 0 a b) (succ hZF (empty hZF)) :=
  append0 hZF (empty_program hZF) ha hb

theorem singleton_program1 (hZF : ZFModel E) {a b : M}
    (ha : IsNatural E a) (hb : IsNatural E b) :
    IsProgram E (singletonProgram hZF 1 a b) (succ hZF (empty hZF)) :=
  append1 hZF (empty_program hZF) ha hb

theorem singleton_program2 (hZF : ZFModel E) {a b : M}
    (ha : IsNatural E a) (hb : IsNatural E b) :
    IsProgram E (singletonProgram hZF 2 a b) (succ hZF (empty hZF)) :=
  append2 hZF (empty_program hZF) ha hb

theorem singleton_code0 (hZF : ZFModel E) {a b : M}
    (ha : IsNatural E a) (hb : IsNatural E b) : IsCode E (singletonProgram hZF 0 a b) :=
  successor_program_code hZF (numeral_natural hZF 0) (singleton_program0 hZF ha hb)

theorem singleton_code1 (hZF : ZFModel E) {a b : M}
    (ha : IsNatural E a) (hb : IsNatural E b) : IsCode E (singletonProgram hZF 1 a b) :=
  successor_program_code hZF (numeral_natural hZF 0) (singleton_program1 hZF ha hb)

theorem singleton_code2 (hZF : ZFModel E) {a b : M}
    (ha : IsNatural E a) (hb : IsNatural E b) : IsCode E (singletonProgram hZF 2 a b) :=
  successor_program_code hZF (numeral_natural hZF 0) (singleton_program2 hZF ha hb)

theorem singleton_sat_iff (hZF : ZFModel E) (A : M) (k : ℕ) (a b s : M) :
    Sat E A (singletonProgram hZF k a b) s ↔ IsFiniteSequence E s A ∧
      HoldsStep E (instruction hZF (numeral hZF k) a b) (empty hZF) A s :=
  append_sat_iff hZF (numeral_natural hZF 0)
    (evaluation_empty hZF operationFormula (parameters A (finiteSequences hZF A))) k a b s

theorem singleton_sat_falsum (hZF : ZFModel E) (A a b s : M) :
    Sat E A (singletonProgram hZF 0 a b) s ↔ False := by
  rw [singleton_sat_iff hZF, holdsStep_falsum hZF]
  simp only [and_false]

theorem singleton_sat_equal (hZF : ZFModel E) (A a b s : M) :
    Sat E A (singletonProgram hZF 1 a b) s ↔ IsFiniteSequence E s A ∧ EqualAt E s a b := by
  rw [singleton_sat_iff hZF, holdsStep_equal hZF]

theorem singleton_sat_member (hZF : ZFModel E) (A a b s : M) :
    Sat E A (singletonProgram hZF 2 a b) s ↔ IsFiniteSequence E s A ∧ MemberAt E s a b := by
  rw [singleton_sat_iff hZF, holdsStep_member hZF]

end Boffa.InternalFormulaProgramBuilders
