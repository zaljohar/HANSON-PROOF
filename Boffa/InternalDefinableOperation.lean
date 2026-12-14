import Boffa.InternalSatisfactionHierarchy

/-!
# A uniform total operation for stage-defining programs

For actual inputs `A`, `alpha`, `e`, and `s`, the output is the subset of
the alpha stage defined by the actual program `e` and internally finite
parameter sequence `s`. Invalid inputs have the empty set as output.
One fixed standard formula specifies this total functional operation;
existence and uniqueness follow from ZF with no evaluator or closure
callback supplied by the caller.

The codes and satisfaction relation use the concrete instruction-program
convention. Equivalence to another particular manuscript coding convention
and a finite-term representation theorem remain separate obligations.
-/

namespace Boffa.InternalDefinableOperation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOmega InternalFiniteSequences InternalFormulaCodes InternalSetDefinability
  InternalSatisfactionHierarchy

universe u
variable {M : Type u} {E : M → M → Prop}

def GoodInput (E : M → M → Prop) (A α e s : M) : Prop :=
  ∃ V : M, IsLevel E A α V ∧ IsCode E e ∧ IsFiniteSequence E s V

/-- Slots `[A,α,e,s]`. -/
def goodInputFormula : Formula 4 :=
  ((levelAt 2 0 1).and ((codeAt 3).and
    (finiteSequenceFormula.rename (binaryVars 4 0)))).exists_

@[simp] theorem realize_goodInputFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E goodInputFormula env ↔ GoodInput E (env 0) (env 1) (env 2) (env 3) := by
  simp only [goodInputFormula, realize_exists, realize_and, realize_levelAt,
    realize_codeAt, realize_rename, realize_finiteSequenceFormula, GoodInput]
  rfl

def goodInputAt {n : ℕ} (A α e s : Fin n) : Formula n :=
  goodInputFormula.rename (InternalDefinability.fourVars A α e s)

@[simp] theorem realize_goodInputAt (E : M → M → Prop) {n : ℕ}
    (A α e s : Fin n) (env : Fin n → M) :
    Realize E (goodInputAt A α e s) env ↔ GoodInput E (env A) (env α) (env e) (env s) := by
  simp only [goodInputAt, realize_rename, realize_goodInputFormula]
  rfl

/-- The concrete defining-subset predicate, slots `[V,e,s,z]`. -/
def definesFormula : Formula 4 :=
  InternalDefinability.definedAt
    (InternalDefinability.satPrefixFormula InternalSetSatisfaction.satFormula) 3 0 1 2

@[simp] theorem realize_definesFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E definesFormula env ↔ Defines E (env 0) (env 1) (env 2) (env 3) := by
  rw [definesFormula, InternalDefinability.realize_definedAt,
    InternalDefinability.isDefined_satPrefix_iff, isSatDefined_iff]

def definesAt {n : ℕ} (V e s z : Fin n) : Formula n :=
  definesFormula.rename (InternalDefinability.fourVars V e s z)

@[simp] theorem realize_definesAt (E : M → M → Prop) {n : ℕ}
    (V e s z : Fin n) (env : Fin n → M) :
    Realize E (definesAt V e s z) env ↔ Defines E (env V) (env e) (env s) (env z) := by
  simp only [definesAt, realize_rename, realize_definesFormula]
  rfl

/-- A valid defined subset, or the empty default for an invalid input. -/
def Value (E : M → M → Prop) (A α e s z : M) : Prop :=
  (∃ V : M, IsLevel E A α V ∧ IsCode E e ∧ IsFiniteSequence E s V ∧ Defines E V e s z) ∨
  (¬ GoodInput E A α e s ∧ IsEmpty E z)

/-- One standard formula for the whole operation, slots `[A,α,e,s,z]`. -/
def valueFormula : Formula 5 :=
  (((levelAt 2 0 1).and ((codeAt 3).and
    ((finiteSequenceFormula.rename (binaryVars 4 0)).and
      (definesAt 0 3 4 5)))).exists_).or
    ((goodInputAt 0 1 2 3).neg.and (emptyAt 4))

@[simp] theorem realize_valueFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E valueFormula env ↔ Value E (env 0) (env 1) (env 2) (env 3) (env 4) := by
  simp only [valueFormula, realize_or, realize_exists, realize_and,
    realize_levelAt, realize_codeAt, realize_rename, realize_finiteSequenceFormula,
    realize_definesAt, realize_neg, realize_goodInputAt, realize_emptyAt, Value]
  rfl

def valueAt {n : ℕ} (A α e s z : Fin n) : Formula n :=
  valueFormula.rename (InternalDefinabilityHierarchy.fiveVars A α e s z)

@[simp] theorem realize_valueAt (E : M → M → Prop) {n : ℕ}
    (A α e s z : Fin n) (env : Fin n → M) :
    Realize E (valueAt A α e s z) env ↔ Value E (env A) (env α) (env e) (env s) (env z) := by
  simp only [valueAt, realize_rename, realize_valueFormula]
  rfl

theorem goodInput_iff (hZF : ZFModel E) {A α V : M} (hV : IsLevel E A α V) (e s : M) :
    GoodInput E A α e s ↔ IsCode E e ∧ IsFiniteSequence E s V := by
  constructor
  · rintro ⟨W, hW, he, hs⟩
    have heq : W = V := level_unique hZF hW hV
    exact ⟨he, heq ▸ hs⟩
  · exact fun ⟨he, hs⟩ => ⟨V, hV, he, hs⟩

theorem value_valid_iff (hZF : ZFModel E) {A α V e s z : M}
    (hV : IsLevel E A α V) (he : IsCode E e) (hs : IsFiniteSequence E s V) :
    Value E A α e s z ↔ Defines E V e s z := by
  constructor
  · rintro (⟨W, hW, _, _, hz⟩ | ⟨hbad, _⟩)
    · have heq : W = V := level_unique hZF hW hV
      exact heq ▸ hz
    · exact False.elim (hbad ⟨V, hV, he, hs⟩)
  · exact fun hz => Or.inl ⟨V, hV, he, hs, hz⟩

theorem value_invalid_iff {A α e s z : M} (hbad : ¬ GoodInput E A α e s) :
    Value E A α e s z ↔ IsEmpty E z := by
  constructor
  · rintro (⟨V, hV, he, hs, _⟩ | ⟨_, hz⟩)
    · exact False.elim (hbad ⟨V, hV, he, hs⟩)
    · exact hz
  · exact fun hz => Or.inr ⟨hbad, hz⟩

theorem value_unique (hZF : ZFModel E) {A α e s z w : M}
    (hz : Value E A α e s z) (hw : Value E A α e s w) : z = w := by
  rcases hz with ⟨V, hV, he, hs, hz⟩ | ⟨hbad, hz⟩
  · exact defines_unique hZF hz ((value_valid_iff hZF hV he hs).mp hw)
  · have hw' := (value_invalid_iff hbad).mp hw
    exact (empty_unique hZF hz).trans (empty_unique hZF hw').symm

/-- Totality is derived for every actual input, including malformed inputs. -/
theorem exists_unique_value (hZF : ZFModel E) (A α e s : M) :
    ∃! z : M, Value E A α e s z := by
  classical
  by_cases hgood : GoodInput E A α e s
  · obtain ⟨V, hV, he, hs⟩ := hgood
    have hz : Value E A α e s (definedSubset hZF V e s) :=
      Or.inl ⟨V, hV, he, hs, definedSubset_defines hZF V e s⟩
    exact ⟨definedSubset hZF V e s, hz, fun w hw => value_unique hZF hw hz⟩
  · have hz : Value E A α e s (empty hZF) :=
      Or.inr ⟨hgood, fun x => mem_empty hZF x⟩
    exact ⟨empty hZF, hz, fun w hw => value_unique hZF hw hz⟩

/-- The concrete total stage-defining operation F^A_(alpha,e)(s). -/
noncomputable def value (hZF : ZFModel E) (A α e s : M) : M :=
  Classical.choose (exists_unique_value hZF A α e s)

theorem value_spec (hZF : ZFModel E) (A α e s : M) :
    Value E A α e s (value hZF A α e s) :=
  (Classical.choose_spec (exists_unique_value hZF A α e s)).1

theorem value_iff_eq (hZF : ZFModel E) (A α e s z : M) :
    Value E A α e s z ↔ z = value hZF A α e s :=
  ⟨fun hz => value_unique hZF hz (value_spec hZF A α e s),
    fun h => h.symm ▸ value_spec hZF A α e s⟩

theorem value_invalid (hZF : ZFModel E) {A α e s : M}
    (hbad : ¬ GoodInput E A α e s) : value hZF A α e s = empty hZF :=
  empty_unique hZF ((value_invalid_iff hbad).mp (value_spec hZF A α e s))

theorem value_valid (hZF : ZFModel E) {A α V e s : M}
    (hV : IsLevel E A α V) (he : IsCode E e) (hs : IsFiniteSequence E s V) :
    value hZF A α e s = definedSubset hZF V e s :=
  (defines_iff_eq hZF V e s _).mp
    ((value_valid_iff hZF hV he hs).mp (value_spec hZF A α e s))

theorem value_mem_Def (hZF : ZFModel E) {A α V e s : M}
    (hV : IsLevel E A α V) (he : IsCode E e) (hs : IsFiniteSequence E s V) :
    E (value hZF A α e s) (Def hZF V) := by
  rw [value_valid hZF hV he hs]
  exact definedSubset_mem_Def hZF he hs

theorem value_mem_successor (hZF : ZFModel E) {A α V W e s : M}
    (hV : IsLevel E A α V) (hW : IsLevel E A (succ hZF α) W)
    (he : IsCode E e) (hs : IsFiniteSequence E s V) :
    E (value hZF A α e s) W := by
  rw [(isLevel_successor_iff hZF hV W).mp hW]
  exact value_mem_Def hZF hV he hs

/-- Every successor-stage member has an actual valid code and parameter graph. -/
theorem mem_successor_iff_value (hZF : ZFModel E) {A α V W z : M}
    (hV : IsLevel E A α V) (hW : IsLevel E A (succ hZF α) W) :
    E z W ↔ ∃ e s : M, IsCode E e ∧ IsFiniteSequence E s V ∧ Value E A α e s z := by
  rw [(isLevel_successor_iff hZF hV W).mp hW, mem_Def hZF V z]
  constructor
  · rintro ⟨e, he, s, hs, hz⟩
    exact ⟨e, s, he, hs, (value_valid_iff hZF hV he hs).mpr hz⟩
  · rintro ⟨e, s, he, hs, hz⟩
    exact ⟨e, he, s, hs, (value_valid_iff hZF hV he hs).mp hz⟩

theorem mem_successor_iff_eq_value (hZF : ZFModel E) {A α V W z : M}
    (hV : IsLevel E A α V) (hW : IsLevel E A (succ hZF α) W) :
    E z W ↔ ∃ e s : M, IsCode E e ∧ IsFiniteSequence E s V ∧ z = value hZF A α e s := by
  rw [mem_successor_iff_value hZF hV hW]
  simp only [value_iff_eq hZF]

theorem mem_successor_iff_good_value (hZF : ZFModel E) {A α V W z : M}
    (hV : IsLevel E A α V) (hW : IsLevel E A (succ hZF α) W) :
    E z W ↔ ∃ e s : M, GoodInput E A α e s ∧ Value E A α e s z := by
  rw [mem_successor_iff_value hZF hV hW]
  simp only [goodInput_iff hZF hV, and_assoc]

/-- Fixed-formula invariance includes nonstandard program and parameter inputs. -/
theorem goodInput_iso {N : Type u} {F : N → N → Prop}
    (f : MembershipIso E F) (A α e s : M) :
    GoodInput F (f.toEquiv A) (f.toEquiv α) (f.toEquiv e) (f.toEquiv s) ↔
      GoodInput E A α e s := by
  have h := realize_iso f goodInputFormula
    (extend A (extend α (extend e (extend s Fin.elim0))))
  exact (realize_goodInputFormula F _).symm.trans (h.trans (realize_goodInputFormula E _))

theorem value_iso {N : Type u} {F : N → N → Prop}
    (f : MembershipIso E F) (A α e s z : M) :
    Value F (f.toEquiv A) (f.toEquiv α) (f.toEquiv e) (f.toEquiv s) (f.toEquiv z) ↔
      Value E A α e s z := by
  have h := realize_iso f valueFormula
    (extend A (extend α (extend e (extend s (extend z Fin.elim0)))))
  exact (realize_valueFormula F _).symm.trans (h.trans (realize_valueFormula E _))

theorem map_value {N : Type u} {F : N → N → Prop}
    (hZF : ZFModel E) (hZF' : ZFModel F) (f : MembershipIso E F) (A α e s : M) :
    f.toEquiv (value hZF A α e s) =
      value hZF' (f.toEquiv A) (f.toEquiv α) (f.toEquiv e) (f.toEquiv s) :=
  value_unique hZF' ((value_iso f A α e s _).mpr (value_spec hZF A α e s))
    (value_spec hZF' (f.toEquiv A) (f.toEquiv α) (f.toEquiv e) (f.toEquiv s))

end Boffa.InternalDefinableOperation
