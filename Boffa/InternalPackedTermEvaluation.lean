import Boffa.InternalSeedTableDecoding
import Boffa.InternalParameterizedTerms

/-!
# One fixed evaluator with a packed code and a row tuple

A packed code contains a symbolic program, its internal length, its output
position, and an encoded seed table. A single standard formula unpacks
these data, decodes the actual seed-value graph from A and the supplied
row tuple, and evaluates the resulting actual term program.

The formula has exactly the four free arguments A, code, rows, value.
The auxiliary seed bound is existential and cannot affect the output:
two candidate bounds are enlarged to their actual union and uniqueness
of the same evaluator proves agreement. No oldness or symmetry claim is
part of this generic definition.
-/

namespace Boffa.InternalPackedTermEvaluation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSeedTableDecoding InternalFunctionUpdates InternalFunctionRestrictions

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def pack (hZF : ZFModel E) (p m k c : M) : M :=
  orderedPair hZF p (orderedPair hZF m (orderedPair hZF k c))

def Code (E : M → M → Prop) (t p m k c : M) : Prop :=
  ∃ a b : M, IsOrderedPair E t p a ∧ IsOrderedPair E a m b ∧ IsOrderedPair E b k c

/-- Slots `[t,p,m,k,c]`, then `[b,a,t,p,m,k,c]` under the two binders. -/
def codeFormula : Formula 5 :=
  ((orderedPairAt 2 3 1).and ((orderedPairAt 1 4 0).and
    (orderedPairAt 0 5 6))).exists_.exists_

@[simp] theorem realize_codeFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E codeFormula env ↔ Code E (env 0) (env 1) (env 2) (env 3) (env 4) := by
  simp only [codeFormula, realize_exists, realize_and, realize_orderedPairAt, Code]
  rfl

def codeAt {n : ℕ} (t p m k c : Fin n) : Formula n :=
  codeFormula.rename (InternalDefinabilityHierarchy.fiveVars t p m k c)

@[simp] theorem realize_codeAt (E : M → M → Prop) {n : ℕ}
    (t p m k c : Fin n) (env : Fin n → M) :
    Realize E (codeAt t p m k c) env ↔ Code E (env t) (env p) (env m) (env k) (env c) := by
  simp only [codeAt, realize_rename, realize_codeFormula]
  rfl

theorem code_iff_eq (hZF : ZFModel E) (t p m k c : M) :
    Code E t p m k c ↔ t = pack hZF p m k c := by
  constructor
  · rintro ⟨a, b, ha, hb, hc⟩
    have hca := (isOrderedPair_iff hZF b k c).mp hc
    have hba := (isOrderedPair_iff hZF a m b).mp hb
    rw [hca] at hba
    have hta := (isOrderedPair_iff hZF t p a).mp ha
    rw [hba] at hta
    exact hta
  · intro ht
    exact ⟨orderedPair hZF m (orderedPair hZF k c), orderedPair hZF k c,
      (isOrderedPair_iff hZF _ _ _).mpr ht,
      (isOrderedPair_iff hZF _ _ _).mpr rfl, (isOrderedPair_iff hZF _ _ _).mpr rfl⟩

theorem code_unique (hZF : ZFModel E) {t p m k c q n l d : M}
    (hc : Code E t p m k c) (hd : Code E t q n l d) :
    p = q ∧ m = n ∧ k = l ∧ c = d := by
  have heq := ((code_iff_eq hZF t p m k c).mp hc).symm.trans
    ((code_iff_eq hZF t q n l d).mp hd)
  obtain ⟨hp, hrest⟩ := (orderedPair_eq_iff hZF _ _ _ _).mp heq
  obtain ⟨hm, hlast⟩ := (orderedPair_eq_iff hZF _ _ _ _).mp hrest
  obtain ⟨hk, hcd⟩ := (orderedPair_eq_iff hZF _ _ _ _).mp hlast
  exact ⟨hp, hm, hk, hcd⟩

theorem parameterized_nodeValue_seed_mono (hZF : ZFModel E) {A B C m v t n i x : M}
    (hx : InternalParameterizedTerms.NodeValue E A B m v t n i x) (hBC : Subset E B C) :
    InternalParameterizedTerms.NodeValue E A C m v t n i x := by
  obtain ⟨f, ⟨hv, ht, p, hp, hf⟩, hix⟩ := hx
  refine ⟨f, ⟨?_, ht, p, hp, InternalParameterizedTerms.evaluation_seed_mono hZF hf hBC⟩, hix⟩
  exact ⟨partialFunction_mono hv.1 (fun _ h => h) hBC, hv.2⟩

/-- An auxiliary seed-bound witness cannot alter a fixed decoded evaluation. -/
theorem nodeValue_independent_bound (hZF : ZFModel E) {A B C m v t n i x y : M}
    (hx : InternalParameterizedTerms.NodeValue E A B m v t n i x)
    (hy : InternalParameterizedTerms.NodeValue E A C m v t n i y) : x = y := by
  apply InternalParameterizedTerms.nodeValue_unique hZF
    (parameterized_nodeValue_seed_mono hZF hx
      (fun z hz => (mem_binaryUnion hZF z B C).mpr (Or.inl hz)))
  exact parameterized_nodeValue_seed_mono hZF hy
    (fun z hz => (mem_binaryUnion hZF z B C).mpr (Or.inr hz))

def Eval (E : M → M → Prop) (A t s z : M) : Prop :=
  ∃ p m k c v B : M, Code E t p m k c ∧ Decode E A c s v ∧
    InternalParameterizedTerms.NodeValue E A B m v p m k z

/-- The only free arguments are `[A,code,rows,value]`.
The six witnesses give context `[B,v,c,k,m,p,A,code,rows,value]`. -/
def evalFormula : Formula 4 :=
  ((codeAt 7 5 4 3 2).and ((decodeAt 6 2 8 1).and
    (InternalParameterizedTerms.nodeValueAt 6 0 4 1 5 4 3 9))).exists_.exists_.exists_.exists_.exists_.exists_

@[simp] theorem realize_evalFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E evalFormula env ↔ Eval E (env 0) (env 1) (env 2) (env 3) := by
  simp only [evalFormula, realize_exists, realize_and, realize_codeAt,
    realize_decodeAt, InternalParameterizedTerms.realize_nodeValueAt, Eval]
  rfl

def evalAt {n : ℕ} (A t s z : Fin n) : Formula n :=
  evalFormula.rename (InternalDefinability.fourVars A t s z)

@[simp] theorem realize_evalAt (E : M → M → Prop) {n : ℕ}
    (A t s z : Fin n) (env : Fin n → M) :
    Realize E (evalAt A t s z) env ↔ Eval E (env A) (env t) (env s) (env z) := by
  simp only [evalAt, realize_rename, realize_evalFormula]
  rfl

theorem eval_unique (hZF : ZFModel E) {A t s x y : M}
    (hx : Eval E A t s x) (hy : Eval E A t s y) : x = y := by
  obtain ⟨p, m, k, c, v, B, hc, hv, hx⟩ := hx
  obtain ⟨q, n, l, d, w, C, hd, hw, hy⟩ := hy
  obtain ⟨rfl, rfl, rfl, rfl⟩ := code_unique hZF hc hd
  have hvw := decode_unique hZF hv hw
  subst w
  exact nodeValue_independent_bound hZF hx hy

theorem eval_of_nodeValue (hZF : ZFModel E) {A B p m k c s v z : M}
    (hv : Decode E A c s v)
    (hz : InternalParameterizedTerms.NodeValue E A B m v p m k z) :
    Eval E A (pack hZF p m k c) s z :=
  ⟨p, m, k, c, v, B, (code_iff_eq hZF _ _ _ _ _).mpr rfl, hv, hz⟩

theorem eval_iso {N : Type u} {F : N → N → Prop}
    (f : MembershipIso E F) (A t s z : M) :
    Eval F (f.toEquiv A) (f.toEquiv t) (f.toEquiv s) (f.toEquiv z) ↔ Eval E A t s z := by
  have h := realize_iso f evalFormula (extend A (extend t (extend s (extend z Fin.elim0))))
  exact (realize_evalFormula F _).symm.trans (h.trans (realize_evalFormula E _))

end Boffa.InternalPackedTermEvaluation
