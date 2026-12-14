import Boffa.InternalClassRelativization
import Boffa.InternalValuations
import Boffa.InternalCollection

namespace Boffa.InternalTupleCollection
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFormulaCodes InternalFiniteSequences InternalValuations
universe u
variable {M : Type u} {E : M → M → Prop}

def prependValues {k : ℕ} : (n : ℕ) → (Fin n → M) → (Fin k → M) → Fin (k+n) → M
  | 0, _, a => a
  | n+1, b, a => extend (b 0) (prependValues n (fun i => b i.succ) a)

def inputSlot (k : ℕ) {n : ℕ} (i : Fin n) : Fin (k+n) := ⟨i.val,by omega⟩
def paramSlot (n : ℕ) {k : ℕ} (i : Fin k) : Fin (k+n) := ⟨n+i.val,by omega⟩

@[simp] theorem prepend_input {n k} (b : Fin n → M) (a : Fin k → M) (i : Fin n) :
    prependValues n b a (inputSlot k i) = b i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases rfl (fun j => ?_) i
    have h : inputSlot k j.succ = (inputSlot k j).succ := Fin.ext rfl
    rw [h]
    exact ih (fun j => b j.succ) j

@[simp] theorem prepend_param {n k} (b : Fin n → M) (a : Fin k → M) (i : Fin k) :
    prependValues n b a (paramSlot n i) = a i := by
  induction n with
  | zero => simp [prependValues,paramSlot]
  | succ n ih =>
    have h : paramSlot (n+1) i = (paramSlot n i).succ := Fin.ext (by simp [paramSlot]; omega)
    rw [h]
    exact ih (fun j => b j.succ)

def existsInputs {k} : (n : ℕ) → Formula (k+n) → Formula k
  | 0, φ => φ
  | n+1, φ => existsInputs n φ.exists_

theorem realize_existsInputs {k n} (φ : Formula (k+n)) (a : Fin k → M) :
    Realize E (existsInputs n φ) a ↔ ∃ b : Fin n → M, Realize E φ (prependValues n b a) := by
  induction n with
  | zero => exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ n ih =>
    rw [existsInputs,ih]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨x,hx⟩ := (realize_exists _ _).mp hv
      exact ⟨extend x v,hx⟩
    · rintro ⟨v,hv⟩
      exact ⟨fun i => v i.succ,(realize_exists _ _).mpr ⟨v 0,hv⟩⟩

def checkValue {k} (i : ℕ) (s x : Fin k) : Formula k :=
  ((numeralAt i 0).and (relAt s.succ 0 x.succ)).exists_

theorem realize_checkValue (hz : ZFModel E) {k} (i : ℕ) (s x : Fin k) (v : Fin k → M) :
    Realize E (checkValue i s x) v ↔ Rel E (v s) (numeral hz i) (v x) := by
  simp only [checkValue,realize_exists,realize_and,realize_numeralAt,realize_relAt]
  exact ⟨fun ⟨y,hy,h⟩ => (numeral_iff_eq hz _ _).mp hy ▸ h,
    fun h => ⟨_,(numeral_iff_eq hz _ _).mpr rfl,h⟩⟩

def conjunction {k} : {n : ℕ} → (Fin n → Formula k) → Formula k
  | 0, _ => .implies .falsum .falsum
  | _+1, p => (p 0).and (conjunction (fun i => p i.succ))

theorem realize_conjunction {k n} (p : Fin n → Formula k) (a : Fin k → M) :
    Realize E (conjunction p) a ↔ ∀ i, Realize E (p i) a := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ f => f⟩
  | succ n ih =>
    rw [conjunction,realize_and,ih]
    exact ⟨fun ⟨h,hs⟩ i => Fin.cases h hs i,fun h => ⟨h 0,fun i => h i.succ⟩⟩

/-- Interpret a fixed standard formula using the entries of a ground tuple.
The three free slots are the tuple graph, the output and the parameter. -/
def readTuple {n} (φ : Formula (n+2)) : Formula 3 :=
  existsInputs n
    ((conjunction (fun i : Fin n => checkValue i.val (paramSlot n 0) (inputSlot 3 i))).and
      (φ.rename (Fin.cases (paramSlot n 2) (Fin.cases (paramSlot n 1) (inputSlot 3)))))

theorem readTuple_spec (hz : ZFModel E) {n} (φ : Formula (n+2))
    (V s y A : M) (b : Fin n → M) (h : Represents hz V b s) :
    Realize E (readTuple φ) (extend s (extend y (extend A Fin.elim0))) ↔
      Realize E φ (extend A (extend y b)) := by
  simp only [readTuple,realize_existsInputs,realize_and,realize_conjunction,
    realize_checkValue hz,realize_rename,prepend_input,prepend_param]
  have env_eq (c : Fin n → M) :
      (fun i => prependValues n c (extend s (extend y (extend A Fin.elim0)))
        (Fin.cases (paramSlot n 2) (Fin.cases (paramSlot n 1) (inputSlot 3)) i)) =
          extend A (extend y c) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact prepend_param c _ 2
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact prepend_param c _ 1
      · exact prepend_input c _ k
  simp only [env_eq]
  refine ⟨?_,fun hφ => ⟨b,h.2,hφ⟩⟩
  rintro ⟨c,hc,hφ⟩
  have eq : c = b := funext (fun i => h.1.1.2 _ _ _ (hc i) (h.2 i))
  exact eq ▸ hφ

theorem collect_tuple_witnesses (hz : ZFModel E) {n} (φ : Formula (n+2)) (V A : M) :
    ∃ B : M, ∀ b : Fin n → M, (∀ i, E (b i) V) →
      (∃ y, Realize E φ (extend A (extend y b))) →
      ∃ y, E y B ∧ Realize E φ (extend A (extend y b)) := by
  obtain ⟨B,hB⟩ := InternalCollection.partial_collection hz (readTuple φ)
    (extend A Fin.elim0) (finiteSequences hz V)
  refine ⟨B,?_⟩
  rintro b hb ⟨y,hy⟩
  obtain ⟨s,hs⟩ := exists_representation hz V b hb
  have hs' := (mem_finiteSequences hz _ _).mpr (represents_finiteSequence hz hs)
  have spec y := readTuple_spec hz φ V s y A b hs
  obtain ⟨z,hzB,hzφ⟩ := hB s hs' ⟨y,(spec y).mpr hy⟩
  exact ⟨z,hzB,(spec z).mp hzφ⟩

end Boffa.InternalTupleCollection
