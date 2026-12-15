import Boffa.InternalSatisfactionStep

/-!
# One standard satisfaction formula for internal instruction programs

The entire internally finite valuation set and every evaluation graph are
actual objects of the supplied ZF structure. One standard formula describes
the final truth set of a program and another tests membership in that set.
The concrete equality/membership/implication/quantifier operation has its
totality proved by Separation. No satisfaction or recursion callback and
no external standardness of program or valuation length is assumed.

This evaluates instruction programs. The separately defined formula-code
set restricts opcodes and backward references; standard-formula adequacy
and the manuscript's constructible-term evaluator are additional theorems.
-/

namespace Boffa.InternalSetSatisfaction

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalUnboundedFunctions InternalOrdinals InternalOmega InternalFiniteSequences
  InternalProgramEvaluation InternalSatisfactionStep

universe u
variable {M : Type u} {E : M → M → Prop}

def IsValuationSet (E : M → M → Prop) (S A : M) : Prop :=
  ∀ s : M, E s S ↔ IsFiniteSequence E s A

def valuationSetFormula : Formula 2 :=
  .all ((Formula.member 0 1).iff (finiteSequenceFormula.rename (binaryVars 0 2)))

@[simp] theorem realize_valuationSetFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E valuationSetFormula env ↔ IsValuationSet E (env 0) (env 1) := by
  simp only [valuationSetFormula, Realize, realize_iff, realize_rename,
    realize_finiteSequenceFormula, IsValuationSet]
  rfl

def valuationSetAt {n : ℕ} (S A : Fin n) : Formula n :=
  valuationSetFormula.rename (binaryVars S A)

@[simp] theorem realize_valuationSetAt (E : M → M → Prop) {n : ℕ}
    (S A : Fin n) (env : Fin n → M) :
    Realize E (valuationSetAt S A) env ↔ IsValuationSet E (env S) (env A) := by
  simp only [valuationSetAt, realize_rename, realize_valuationSetFormula]
  rfl

theorem isValuationSet_iff_eq (hZF : ZFModel E) (S A : M) :
    IsValuationSet E S A ↔ S = finiteSequences hZF A := by
  constructor
  · intro h
    exact hZF.extensionality S _ (fun s => (h s).trans (mem_finiteSequences hZF A s).symm)
  · intro h
    subst S
    exact mem_finiteSequences hZF A

def IsTruthSet (E : M → M → Prop) (A p V : M) : Prop :=
  ∃ n S : M, IsNatural E n ∧ IsValuationSet E S A ∧
    FinalOutput E operationFormula (parameters A S) p n V

def fiveVars {n : ℕ} (a b c d e : Fin n) : Fin 5 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e))))

theorem truthOutput_valuation (S n : M) (env : Fin 3 → M) :
    (fun k => extend S (extend n env) (fiveVars 3 1 4 2 0 k)) =
      extend (env 1) (extend n (extend (env 2) (parameters (env 0) S))) := by
  funext k
  refine Fin.cases rfl (fun k => ?_) k
  refine Fin.cases rfl (fun k => ?_) k
  refine Fin.cases rfl (fun k => ?_) k
  refine Fin.cases rfl (fun k => ?_) k
  exact Fin.cases rfl (fun k => Fin.elim0 k) k

/-- Free slots `[A,program,truthSet]`; all evaluation data are bound. -/
def truthSetFormula : Formula 3 :=
  ((naturalFormula.rename (unaryVars 1)).and
    ((valuationSetAt 0 2).and
      ((finalOutputFormula operationFormula).rename (fiveVars 3 1 4 2 0)))).exists_.exists_

@[simp] theorem realize_truthSetFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E truthSetFormula env ↔ IsTruthSet E (env 0) (env 1) (env 2) := by
  simp only [truthSetFormula, realize_exists, realize_and, realize_rename,
    realize_naturalFormula, realize_valuationSetAt, truthOutput_valuation,
    realize_finalOutputFormula, IsTruthSet]
  rfl

def truthSetAt {n : ℕ} (A p V : Fin n) : Formula n :=
  truthSetFormula.rename (ternaryVars A p V)

@[simp] theorem realize_truthSetAt (E : M → M → Prop) {n : ℕ}
    (A p V : Fin n) (env : Fin n → M) :
    Realize E (truthSetAt A p V) env ↔ IsTruthSet E (env A) (env p) (env V) := by
  simp only [truthSetAt, realize_rename, realize_truthSetFormula]
  rfl

def Sat (E : M → M → Prop) (A p s : M) : Prop :=
  ∃ V : M, IsTruthSet E A p V ∧ E s V

/-- One fixed standard formula with slots `[A,program,valuation]`. -/
def satFormula : Formula 3 :=
  ((truthSetAt 1 2 0).and (Formula.member 3 0)).exists_

@[simp] theorem realize_satFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E satFormula env ↔ Sat E (env 0) (env 1) (env 2) := by
  simp only [satFormula, realize_exists, realize_and, realize_truthSetAt, Realize, Sat]
  rfl

theorem truthSet_unique (hZF : ZFModel E) {A p V W : M}
    (hV : IsTruthSet E A p V) (hW : IsTruthSet E A p W) : V = W := by
  obtain ⟨n, S, hn, hS, hV⟩ := hV
  obtain ⟨m, T, hm, hT, hW⟩ := hW
  have hS' := (isValuationSet_iff_eq hZF S A).mp hS
  have hT' := (isValuationSet_iff_eq hZF T A).mp hT
  subst S
  subst T
  obtain ⟨i, hi, f, hf, hfi⟩ := hV
  obtain ⟨j, hj, g, hg, hgj⟩ := hW
  have hnm : n = m := domain_unique hZF (functionOn_domain hZF hf.1)
    (functionOn_domain hZF hg.1)
  subst m
  exact finalOutput_unique hZF (natural_isOrdinal hZF ((mem_omega hZF n).mpr hn))
    (totalOnProgram hZF A (finiteSequences hZF A) p n)
    ⟨i, hi, f, hf, hfi⟩ ⟨j, hj, g, hg, hgj⟩

/-- Every nonempty actual finite program has one actual truth set. -/
theorem exists_unique_truthSet (hZF : ZFModel E) (A : M) {p n : M}
    (hn : IsNatural E n) (hne : n ≠ empty hZF) (hp : IsFunctionOn E p n) :
    ∃! V : M, IsTruthSet E A p V := by
  obtain ⟨V, hV, _⟩ := exists_unique_finalOutput hZF operationFormula
    (parameters A (finiteSequences hZF A)) hn hne hp
    (totalOnProgram hZF A (finiteSequences hZF A) p n)
  have hv : IsTruthSet E A p V := ⟨n, finiteSequences hZF A, hn,
    mem_finiteSequences hZF A, hV⟩
  exact ⟨V, hv, fun W hW => truthSet_unique hZF hW hv⟩

theorem truthSet_subset (hZF : ZFModel E) {A p V : M}
    (hV : IsTruthSet E A p V) : Subset E V (finiteSequences hZF A) := by
  obtain ⟨n, S, _, hS, i, _, f, hf, hiV⟩ := hV
  have hS' := (isValuationSet_iff_eq hZF S A).mp hS
  subst S
  have hi := functionOn_typed hZF hf.2.1 hiV
  obtain ⟨inst, _, hop⟩ := (evaluation_iff hZF operationFormula
    (parameters A (finiteSequences hZF A)) p n f).mp hf |>.2.2 i V hi hiV
  exact operation_subset hop

theorem sat_finiteSequence (hZF : ZFModel E) {A p s : M}
    (h : Sat E A p s) : IsFiniteSequence E s A := by
  obtain ⟨V, hV, hs⟩ := h
  exact (mem_finiteSequences hZF A s).mp (truthSet_subset hZF hV s hs)

theorem sat_iff_mem (hZF : ZFModel E) {A p V : M}
    (hV : IsTruthSet E A p V) (s : M) : Sat E A p s ↔ E s V := by
  constructor
  · rintro ⟨W, hW, hs⟩
    exact truthSet_unique hZF hW hV ▸ hs
  · exact fun hs => ⟨V, hV, hs⟩

/-- The full standard satisfaction relation is invariant under every
membership isomorphism, including for its nonstandard code inputs. -/
theorem sat_iso {N : Type u} {F : N → N → Prop}
    (e : MembershipIso E F) (A p s : M) :
    Sat F (e.toEquiv A) (e.toEquiv p) (e.toEquiv s) ↔ Sat E A p s := by
  have h := realize_iso e satFormula (extend A (extend p (extend s Fin.elim0)))
  exact (realize_satFormula F _).symm.trans (h.trans (realize_satFormula E _))

end Boffa.InternalSetSatisfaction
