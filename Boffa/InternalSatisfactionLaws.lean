import Boffa.InternalSatisfactionStep
import Boffa.InternalSetSatisfaction

/-!
# Local Tarski equations for the concrete internal satisfaction operation

Every theorem concerns actual program and evaluation graphs in the supplied
ZF structure. The five opcode laws are exact. For implication and universal
quantification, earlier-reference hypotheses identify prefix lookups with
membership in the actual earlier truth sets. Universal quantification uses
the actual internally finite prepend operation, including at externally
nonstandard finite lengths. These local laws do not by themselves identify
all program codes with an external formula syntax.
-/

namespace Boffa.InternalSatisfactionLaws

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionRestrictions InternalUnboundedFunctions InternalFiniteSequences
  InternalSequenceCons InternalFormulaCodes InternalProgramEvaluation
  InternalSatisfactionStep

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Exactly the concrete operation and the full finite-valuation set. -/
def IsTruthEvaluation (hZF : ZFModel E) (A p n f : M) : Prop :=
  IsEvaluation E operationFormula (parameters A (finiteSequences hZF A)) p n f

/-- Falsity is not one of the four positive truth branches. -/
theorem holdsStep_falsum (hZF : ZFModel E) (a b h A s : M) :
    HoldsStep E (instruction hZF (numeral hZF 0) a b) h A s ↔ False := by
  simp [HoldsStep, opcode_iff_eq hZF, instruction_eq_iff hZF,
    (numeral_injective hZF).eq_iff, and_assoc]

theorem holdsStep_equal (hZF : ZFModel E) (a b h A s : M) :
    HoldsStep E (instruction hZF (numeral hZF 1) a b) h A s ↔ EqualAt E s a b := by
  simp [HoldsStep, opcode_iff_eq hZF, instruction_eq_iff hZF,
    (numeral_injective hZF).eq_iff, and_assoc]

theorem holdsStep_member (hZF : ZFModel E) (a b h A s : M) :
    HoldsStep E (instruction hZF (numeral hZF 2) a b) h A s ↔ MemberAt E s a b := by
  simp [HoldsStep, opcode_iff_eq hZF, instruction_eq_iff hZF,
    (numeral_injective hZF).eq_iff, and_assoc]

theorem holdsStep_implies (hZF : ZFModel E) (a b h A s : M) :
    HoldsStep E (instruction hZF (numeral hZF 3) a b) h A s ↔
      (Lookup E h a s → Lookup E h b s) := by
  simp [HoldsStep, opcode_iff_eq hZF, instruction_eq_iff hZF,
    (numeral_injective hZF).eq_iff, and_assoc]

theorem holdsStep_all (hZF : ZFModel E) (a b h A s : M) :
    HoldsStep E (instruction hZF (numeral hZF 4) a b) h A s ↔
      UniversalAt E A h a s := by
  simp [HoldsStep, opcode_iff_eq hZF, instruction_eq_iff hZF,
    (numeral_injective hZF).eq_iff, and_assoc]

/-- A functional actual history gives an exact truth-set lookup. -/
theorem lookup_iff_mem {h a V : M} (hh : IsFunctional E h) (haV : Rel E h a V) (s : M) :
    Lookup E h a s ↔ E s V := by
  constructor
  · rintro ⟨W, haW, hsW⟩
    exact hh a W V haW haV ▸ hsW
  · intro hsV
    exact ⟨V, haV, hsV⟩

/-- Restriction records exactly the earlier-index condition. -/
theorem lookup_restrict_iff (hZF : ZFModel E) (f i a s : M) :
    Lookup E (restrict hZF f i) a s ↔ E a i ∧ Lookup E f a s := by
  constructor
  · rintro ⟨V, haV, hsV⟩
    have hrel := (rel_restrict hZF f i a V).mp haV
    exact ⟨hrel.2, V, hrel.1, hsV⟩
  · rintro ⟨hai, V, haV, hsV⟩
    exact ⟨V, (rel_restrict hZF f i a V).mpr ⟨haV, hai⟩, hsV⟩

theorem lookup_restrict_iff_mem (hZF : ZFModel E) {f i a V : M}
    (hf : IsFunctional E f) (hai : E a i) (haV : Rel E f a V) (s : M) :
    Lookup E (restrict hZF f i) a s ↔ E s V := by
  rw [lookup_restrict_iff hZF, lookup_iff_mem hf haV]
  exact and_iff_right hai

/-- Equality and membership read actual valuation entries. -/
theorem equalAt_iff {s a b x y : M} (hs : IsFunctional E s)
    (hax : Rel E s a x) (hby : Rel E s b y) : EqualAt E s a b ↔ x = y := by
  constructor
  · rintro ⟨z, haz, hbz⟩
    exact (hs a x z hax haz).trans (hs b y z hby hbz).symm
  · intro hxy
    exact ⟨x, hax, hxy.symm ▸ hby⟩

theorem memberAt_iff {s a b x y : M} (hs : IsFunctional E s)
    (hax : Rel E s a x) (hby : Rel E s b y) : MemberAt E s a b ↔ E x y := by
  constructor
  · rintro ⟨x', y', hax', hby', hxy⟩
    have hx := hs a x' x hax' hax
    have hy := hs b y' y hby' hby
    exact hx ▸ hy ▸ hxy
  · intro hxy
    exact ⟨x, y, hax, hby, hxy⟩

/-- The represented value of every evaluated node satisfies the concrete
operation, with the actual complete earlier evaluation as its history. -/
theorem node_operation (hZF : ZFModel E) {A p n f i inst V : M}
    (hf : IsTruthEvaluation hZF A p n f) (hip : Rel E p i inst) (hiV : Rel E f i V) :
    Operation E operationFormula (parameters A (finiteSequences hZF A))
      inst (restrict hZF f i) V := by
  have hi := functionOn_typed hZF hf.2.1 hiV
  obtain ⟨inst', hip', hstep⟩ :=
    ((evaluation_iff hZF operationFormula (parameters A (finiteSequences hZF A)) p n f).mp hf).2.2
      i V hi hiV
  have heq := hf.1.2.1 i inst' inst hip' hip
  exact heq ▸ hstep

/-- Truth sets contain exactly the internally finite valuations satisfying
that node's concrete operation. -/
theorem node_truth_iff (hZF : ZFModel E) {A p n f i inst V : M}
    (hf : IsTruthEvaluation hZF A p n f) (hip : Rel E p i inst) (hiV : Rel E f i V) (s : M) :
    E s V ↔ IsFiniteSequence E s A ∧ HoldsStep E inst (restrict hZF f i) A s := by
  have hstep := (operation_iff inst _ V A (finiteSequences hZF A)).mp
    (node_operation hZF hf hip hiV)
  exact (hstep s).trans
    (and_congr_left (fun _ => mem_finiteSequences hZF A s))

theorem node_truth_subset (hZF : ZFModel E) {A p n f i V : M}
    (hf : IsTruthEvaluation hZF A p n f) (hiV : Rel E f i V) :
    Subset E V (finiteSequences hZF A) := by
  obtain ⟨inst, hip⟩ := hf.1.2.2 i (functionOn_typed hZF hf.2.1 hiV)
  exact operation_subset (node_operation hZF hf hip hiV)

/-- Local falsity equation, without a standardness assumption on the node. -/
theorem node_falsum_iff (hZF : ZFModel E) {A p n f i a b V : M}
    (hf : IsTruthEvaluation hZF A p n f)
    (hip : Rel E p i (instruction hZF (numeral hZF 0) a b))
    (hiV : Rel E f i V) (s : M) : E s V ↔ False := by
  rw [node_truth_iff hZF hf hip hiV, holdsStep_falsum hZF]
  simp only [and_false]

theorem node_falsum_eq_empty (hZF : ZFModel E) {A p n f i a b V : M}
    (hf : IsTruthEvaluation hZF A p n f)
    (hip : Rel E p i (instruction hZF (numeral hZF 0) a b))
    (hiV : Rel E f i V) : V = empty hZF :=
  empty_unique hZF (fun s hs => (node_falsum_iff hZF hf hip hiV s).mp hs)

theorem node_equal_iff (hZF : ZFModel E) {A p n f i a b V : M}
    (hf : IsTruthEvaluation hZF A p n f)
    (hip : Rel E p i (instruction hZF (numeral hZF 1) a b))
    (hiV : Rel E f i V) (s : M) :
    E s V ↔ IsFiniteSequence E s A ∧ EqualAt E s a b := by
  rw [node_truth_iff hZF hf hip hiV, holdsStep_equal hZF]

theorem node_member_iff (hZF : ZFModel E) {A p n f i a b V : M}
    (hf : IsTruthEvaluation hZF A p n f)
    (hip : Rel E p i (instruction hZF (numeral hZF 2) a b))
    (hiV : Rel E f i V) (s : M) :
    E s V ↔ IsFiniteSequence E s A ∧ MemberAt E s a b := by
  rw [node_truth_iff hZF hf hip hiV, holdsStep_member hZF]

/-- Earlier implication references read the actual earlier truth sets. -/
theorem node_implies_iff (hZF : ZFModel E) {A p n f i a b V Va Vb : M}
    (hf : IsTruthEvaluation hZF A p n f)
    (hip : Rel E p i (instruction hZF (numeral hZF 3) a b))
    (hiV : Rel E f i V) (hai : E a i) (hbi : E b i)
    (haV : Rel E f a Va) (hbV : Rel E f b Vb) (s : M) :
    E s V ↔ IsFiniteSequence E s A ∧ (E s Va → E s Vb) := by
  rw [node_truth_iff hZF hf hip hiV, holdsStep_implies hZF,
    lookup_restrict_iff_mem hZF hf.2.1.2.1 hai haV,
    lookup_restrict_iff_mem hZF hf.2.1.2.1 hbi hbV]

/-- The universal node quantifies over all members of A and the actual cons
graph of each extended valuation. -/
theorem node_all_iff (hZF : ZFModel E) {A p n f i a b V Va : M}
    (hf : IsTruthEvaluation hZF A p n f)
    (hip : Rel E p i (instruction hZF (numeral hZF 4) a b))
    (hiV : Rel E f i V) (hai : E a i) (haV : Rel E f a Va) (s : M) :
    E s V ↔ IsFiniteSequence E s A ∧
      ∀ x : M, E x A → ∃ t : M, Cons E t x s ∧ E t Va := by
  rw [node_truth_iff hZF hf hip hiV, holdsStep_all hZF]
  simp only [UniversalAt, lookup_restrict_iff_mem hZF hf.2.1.2.1 hai haV]

/-- Exact atomic equations at the actual assigned values. -/
theorem node_equal_values_iff (hZF : ZFModel E) {A p n f i a b V s x y : M}
    (hf : IsTruthEvaluation hZF A p n f)
    (hip : Rel E p i (instruction hZF (numeral hZF 1) a b))
    (hiV : Rel E f i V) (hs : IsFunctional E s)
    (hax : Rel E s a x) (hby : Rel E s b y) :
    E s V ↔ IsFiniteSequence E s A ∧ x = y := by
  rw [node_equal_iff hZF hf hip hiV, equalAt_iff hs hax hby]

theorem node_member_values_iff (hZF : ZFModel E) {A p n f i a b V s x y : M}
    (hf : IsTruthEvaluation hZF A p n f)
    (hip : Rel E p i (instruction hZF (numeral hZF 2) a b))
    (hiV : Rel E f i V) (hs : IsFunctional E s)
    (hax : Rel E s a x) (hby : Rel E s b y) :
    E s V ↔ IsFiniteSequence E s A ∧ E x y := by
  rw [node_member_iff hZF hf hip hiV, memberAt_iff hs hax hby]

/-- Cons uniqueness makes the existential extended valuation exactly the
constructed prepend graph. -/
theorem forall_cons_iff_prepend (hZF : ZFModel E) {A s V : M}
    (hs : IsFiniteSequence E s A) :
    (∀ x : M, E x A → ∃ t : M, Cons E t x s ∧ E t V) ↔
      ∀ x : M, ∀ hx : E x A, E (prepend hZF hs hx) V := by
  constructor
  · intro h x hx
    obtain ⟨t, ht, htV⟩ := h x hx
    exact cons_unique hZF ht (cons_prepend hZF hs hx) ▸ htV
  · intro h x hx
    exact ⟨prepend hZF hs hx, cons_prepend hZF hs hx, h x hx⟩

/-- On an actual finite valuation the universal Tarski equation has its
usual prepend form. -/
theorem node_all_prepend_iff (hZF : ZFModel E) {A p n f i a b V Va s : M}
    (hf : IsTruthEvaluation hZF A p n f)
    (hip : Rel E p i (instruction hZF (numeral hZF 4) a b))
    (hiV : Rel E f i V) (hai : E a i) (haV : Rel E f a Va)
    (hs : IsFiniteSequence E s A) :
    E s V ↔ ∀ x : M, ∀ hx : E x A, E (prepend hZF hs hx) Va := by
  rw [node_all_iff hZF hf hip hiV hai haV]
  exact (and_iff_right hs).trans (forall_cons_iff_prepend hZF hs)

/-- The implication equation on an actual finite valuation. -/
theorem node_implies_at (hZF : ZFModel E) {A p n f i a b V Va Vb s : M}
    (hf : IsTruthEvaluation hZF A p n f)
    (hip : Rel E p i (instruction hZF (numeral hZF 3) a b))
    (hiV : Rel E f i V) (hai : E a i) (hbi : E b i)
    (haV : Rel E f a Va) (hbV : Rel E f b Vb)
    (hs : IsFiniteSequence E s A) : E s V ↔ (E s Va → E s Vb) :=
  (node_implies_iff hZF hf hip hiV hai hbi haV hbV s).trans (and_iff_right hs)

/-- The concrete operation evaluates every actual valid finite program. -/
theorem exists_unique_truthEvaluation (hZF : ZFModel E) (A : M) {p n : M}
    (hp : IsProgram E p n) : ∃! f : M, IsTruthEvaluation hZF A p n f :=
  exists_unique_finite_evaluation hZF operationFormula
    (parameters A (finiteSequences hZF A)) hp.1
    (functionOn_of_function (program_function hZF hp))
    (totalOnProgram hZF A (finiteSequences hZF A) p n)

/-- A represented last-node value is the actual truth set used by Sat. -/
theorem truthSet_of_last (hZF : ZFModel E) {A p n f i V : M}
    (hn : InternalOmega.IsNatural E n) (hf : IsTruthEvaluation hZF A p n f)
    (hni : InternalOmega.IsSuccessor E n i) (hiV : Rel E f i V) :
    InternalSetSatisfaction.IsTruthSet E A p V :=
  ⟨n, finiteSequences hZF A, hn, mem_finiteSequences hZF A,
    i, hni, f, hf, hiV⟩

/-- Final-node membership is exactly the fixed standard satisfaction predicate. -/
theorem sat_iff_last_mem (hZF : ZFModel E) {A p n f i V : M}
    (hn : InternalOmega.IsNatural E n) (hf : IsTruthEvaluation hZF A p n f)
    (hni : InternalOmega.IsSuccessor E n i) (hiV : Rel E f i V) (s : M) :
    InternalSetSatisfaction.Sat E A p s ↔ E s V :=
  InternalSetSatisfaction.sat_iff_mem hZF (truthSet_of_last hZF hn hf hni hiV) s

end Boffa.InternalSatisfactionLaws
