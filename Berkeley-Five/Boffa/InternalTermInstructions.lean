import Boffa.InternalDefinableOperation
import Boffa.InternalProgramEvaluation

/-!
# Actual instructions for finite stage-operation terms

Leaves carry actual members of a fixed seed set. Applications carry an
internal ordinal, a valid formula-program code, and an actual internally
finite graph of earlier node references. All predicates are fixed formulas.
This initial syntax does not identify seed leaves with manuscript row data.
-/

namespace Boffa.InternalTermInstructions

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFormulaCodes InternalFiniteSequences InternalOrdinals InternalOmega
  InternalFunctionUpdates InternalUnboundedFunctions

universe u
variable {M : Type u} {E : M → M → Prop}

def Leaf (E : M → M → Prop) (inst x : M) : Prop := Opcode E 0 inst x x

def Apply (E : M → M → Prop) (inst α e r : M) : Prop :=
  ∃ er : M, IsOrderedPair E er e r ∧ Opcode E 1 inst α er

noncomputable def leaf (hZF : ZFModel E) (x : M) : M :=
  instruction hZF (numeral hZF 0) x x

noncomputable def apply (hZF : ZFModel E) (α e r : M) : M :=
  instruction hZF (numeral hZF 1) α (orderedPair hZF e r)

def leafFormula : Formula 2 := opcodeAt 0 0 1 1

@[simp] theorem realize_leafFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E leafFormula env ↔ Leaf E (env 0) (env 1) := by
  simp only [leafFormula, realize_opcodeAt, Leaf]

def leafAt {n : ℕ} (inst x : Fin n) : Formula n :=
  leafFormula.rename (binaryVars inst x)

@[simp] theorem realize_leafAt (E : M → M → Prop) {n : ℕ}
    (inst x : Fin n) (env : Fin n → M) :
    Realize E (leafAt inst x) env ↔ Leaf E (env inst) (env x) := by
  simp only [leafAt, realize_rename, realize_leafFormula]
  rfl

def applyFormula : Formula 4 :=
  ((orderedPairAt 0 3 4).and (opcodeAt 1 1 2 0)).exists_

@[simp] theorem realize_applyFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E applyFormula env ↔ Apply E (env 0) (env 1) (env 2) (env 3) := by
  simp only [applyFormula, realize_exists, realize_and, realize_orderedPairAt,
    realize_opcodeAt, Apply]
  rfl

def applyAt {n : ℕ} (inst α e r : Fin n) : Formula n :=
  applyFormula.rename (fourVars inst α e r)

@[simp] theorem realize_applyAt (E : M → M → Prop) {n : ℕ}
    (inst α e r : Fin n) (env : Fin n → M) :
    Realize E (applyAt inst α e r) env ↔ Apply E (env inst) (env α) (env e) (env r) := by
  simp only [applyAt, realize_rename, realize_applyFormula]
  rfl

theorem leaf_iff_eq (hZF : ZFModel E) (inst x : M) :
    Leaf E inst x ↔ inst = leaf hZF x := opcode_iff_eq hZF 0 inst x x

theorem apply_iff_eq (hZF : ZFModel E) (inst α e r : M) :
    Apply E inst α e r ↔ inst = apply hZF α e r := by
  simp only [Apply, isOrderedPair_iff hZF, opcode_iff_eq hZF]
  constructor
  · rintro ⟨er, rfl, hi⟩
    exact hi
  · intro hi
    exact ⟨orderedPair hZF e r, rfl, hi⟩

theorem leaf_spec (hZF : ZFModel E) (x : M) : Leaf E (leaf hZF x) x :=
  (leaf_iff_eq hZF _ x).mpr rfl

theorem apply_spec (hZF : ZFModel E) (α e r : M) : Apply E (apply hZF α e r) α e r :=
  (apply_iff_eq hZF _ α e r).mpr rfl

theorem leaf_unique (hZF : ZFModel E) {inst x y : M}
    (hx : Leaf E inst x) (hy : Leaf E inst y) : x = y :=
  (opcode_injective hZF hx hy).2.1

theorem apply_unique (hZF : ZFModel E) {inst α e r β d s : M}
    (hα : Apply E inst α e r) (hβ : Apply E inst β d s) :
    α = β ∧ e = d ∧ r = s := by
  obtain ⟨er, her, hi⟩ := hα
  obtain ⟨ds, hds, hj⟩ := hβ
  obtain ⟨_, hαβ, hpair⟩ := opcode_injective hZF hi hj
  have hp : orderedPair hZF e r = orderedPair hZF d s :=
    ((isOrderedPair_iff hZF er e r).mp her).symm.trans
      (hpair.trans ((isOrderedPair_iff hZF ds d s).mp hds))
  exact ⟨hαβ, (orderedPair_eq_iff hZF e r d s).mp hp⟩

theorem leaf_not_apply (hZF : ZFModel E) {inst x α e r : M}
    (hx : Leaf E inst x) (ha : Apply E inst α e r) : False := by
  obtain ⟨er, _, hi⟩ := ha
  have h := (opcode_injective hZF hx hi).1
  cases h

def ValidAt (E : M → M → Prop) (B i inst : M) : Prop :=
  (∃ x : M, Leaf E inst x ∧ E x B) ∨
  (∃ α e r : M, Apply E inst α e r ∧ IsOrdinal E α ∧ IsCode E e ∧
    IsFiniteSequence E r i)

/-- Slots `[B,i,inst]`. -/
def validAtFormula : Formula 3 :=
  (((leafAt 3 0).and (Formula.member 0 1)).exists_).or
    (((applyAt 5 2 1 0).and
      ((ordinalFormula.rename (unaryVars 2)).and
        ((codeAt 1).and (finiteSequenceFormula.rename (binaryVars 0 4))))).exists_.exists_.exists_)

@[simp] theorem realize_validAtFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E validAtFormula env ↔ ValidAt E (env 0) (env 1) (env 2) := by
  simp only [validAtFormula, realize_or, realize_exists, realize_and,
    realize_leafAt, realize_applyAt, realize_rename, realize_ordinalFormula,
    realize_codeAt, realize_finiteSequenceFormula, Realize, ValidAt]
  rfl

def validAt {n : ℕ} (B i inst : Fin n) : Formula n :=
  validAtFormula.rename (ternaryVars B i inst)

@[simp] theorem realize_validAt (E : M → M → Prop) {n : ℕ}
    (B i inst : Fin n) (env : Fin n → M) :
    Realize E (validAt B i inst) env ↔ ValidAt E (env B) (env i) (env inst) := by
  simp only [validAt, realize_rename, realize_validAtFormula]
  rfl

def IsProgram (E : M → M → Prop) (B p n : M) : Prop :=
  IsNatural E n ∧ IsFunctionOn E p n ∧ ∀ i inst : M, Rel E p i inst → ValidAt E B i inst

/-- Slots `[B,p,n]`. -/
def programFormula : Formula 3 :=
  (naturalFormula.rename (unaryVars 2)).and ((functionOnAt 1 2).and
    (.all (.all ((relAt 3 1 0).implies (validAt 2 1 0)))))

@[simp] theorem realize_programFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E programFormula env ↔ IsProgram E (env 0) (env 1) (env 2) := by
  simp only [programFormula, realize_and, realize_rename, realize_naturalFormula,
    realize_functionOnAt, realize_validAt, realize_relAt, Realize, IsProgram]
  rfl

def programAt {n : ℕ} (B p m : Fin n) : Formula n :=
  programFormula.rename (ternaryVars B p m)

@[simp] theorem realize_programAt (E : M → M → Prop) {n : ℕ}
    (B p m : Fin n) (env : Fin n → M) :
    Realize E (programAt B p m) env ↔ IsProgram E (env B) (env p) (env m) := by
  simp only [programAt, realize_rename, realize_programFormula]
  rfl

theorem program_ordinal (hZF : ZFModel E) {B p n : M} (hp : IsProgram E B p n) :
    IsOrdinal E n := natural_isOrdinal hZF ((mem_omega hZF n).mpr hp.1)

theorem empty_program (hZF : ZFModel E) (B : M) :
    IsProgram E B (empty hZF) (empty hZF) := by
  refine ⟨(mem_omega hZF _).mp (empty_mem_omega hZF),
    functionOn_of_function (isFunction_empty hZF (empty hZF)), ?_⟩
  intro i inst hi
  obtain ⟨z, _, hz⟩ := hi
  exact False.elim (mem_empty hZF z hz)

theorem append_program (hZF : ZFModel E) {B p n inst : M}
    (hp : IsProgram E B p n) (hi : ValidAt E B n inst) :
    IsProgram E B (update hZF p n inst) (succ hZF n) := by
  refine ⟨(mem_omega hZF _).mp (succ_mem_omega hZF ((mem_omega hZF n).mpr hp.1)),
    functionOn_update hZF hp.2.1 (not_mem_self hZF n), ?_⟩
  intro j c hjc
  rcases (rel_update hZF p n inst j c).mp hjc with hold | ⟨rfl, rfl⟩
  · exact hp.2.2 j c hold
  · exact hi

theorem append_leaf (hZF : ZFModel E) {B p n x : M}
    (hp : IsProgram E B p n) (hx : E x B) :
    IsProgram E B (update hZF p n (leaf hZF x)) (succ hZF n) :=
  append_program hZF hp (Or.inl ⟨x, leaf_spec hZF x, hx⟩)

theorem append_apply (hZF : ZFModel E) {B p n α e r : M}
    (hp : IsProgram E B p n) (hα : IsOrdinal E α) (he : IsCode E e)
    (hr : IsFiniteSequence E r n) :
    IsProgram E B (update hZF p n (apply hZF α e r)) (succ hZF n) :=
  append_program hZF hp (Or.inr ⟨α, e, r, apply_spec hZF α e r, hα, he, hr⟩)

end Boffa.InternalTermInstructions
