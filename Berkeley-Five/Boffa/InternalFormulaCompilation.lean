import Boffa.InternalFormulaProgramBuilders
import Boffa.InternalValuations

/-!
# Adequacy of the internal program satisfaction for standard formulas

Every standard membership formula compiles into one actual valid internal
program, independent of the structure A in which it will be evaluated.
Compilation appends to arbitrary actual prefixes. Its semantic invariant
holds in every further actual program extension, so shared and earlier
subformula values have exactly their intended meanings.

This external induction proves the standard-language bridge. The concrete
satisfaction construction itself already covers all internally finite
programs, including nonstandard codes and lengths.
-/

namespace Boffa.InternalFormulaCompilation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates
  InternalUnboundedFunctions InternalOrdinals InternalOmega InternalFiniteSequences
  InternalSequenceCons InternalFormulaCodes InternalProgramEvaluation
  InternalSatisfactionStep InternalSatisfactionLaws InternalSetSatisfaction
  InternalFormulaProgramBuilders InternalValuations

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Standard satisfaction in the set structure with domain A. -/
def RealizeWithin (E : M → M → Prop) (A : M) : {n : ℕ} → Formula n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, env => env i = env j
  | _, .member i j, env => E (env i) (env j)
  | _, .implies p q, env => RealizeWithin E A p env → RealizeWithin E A q env
  | _, .all p, env => ∀ x : M, E x A → RealizeWithin E A p (extend x env)

theorem realizeWithin_iff_carrier (A : M) {n : ℕ} (φ : Formula n)
    (env : Fin n → {x : M // E x A}) :
    RealizeWithin E A φ (fun i => (env i).val) ↔
      Realize (fun x y : {x : M // E x A} => E x.val y.val) φ env := by
  induction φ with
  | falsum => rfl
  | equal i j => exact Subtype.coe_inj
  | member i j => rfl
  | implies p q ihp ihq => exact imp_congr (ihp env) (ihq env)
  | all p ih =>
    constructor
    · intro h x
      apply (ih (extend x env)).mp
      simpa only [map_extend] using h x.val x.property
    · intro h x hx
      have hh := (ih (extend (⟨x, hx⟩ : {x : M // E x A}) env)).mpr (h ⟨x, hx⟩)
      simpa only [map_extend] using hh

/-- The root semantics is valid in any larger actual program containing q. -/
def Compiles (hZF : ZFModel E) {n : ℕ} (φ : Formula n) (q k : M) : Prop :=
  IsProgram E q (succ hZF k) ∧
    ∀ A r d f V : M, Subset E q r → IsTruthEvaluation hZF A r d f →
      Rel E f k V → ∀ (env : Fin n → M) (s : M), Represents hZF A env s →
        (E s V ↔ RealizeWithin E A φ env)

theorem subprogram_root_value (hZF : ZFModel E) {A q k r d f : M}
    (hq : IsProgram E q (succ hZF k)) (hqr : Subset E q r)
    (hf : IsTruthEvaluation hZF A r d f) : ∃ V : M, Rel E f k V := by
  obtain ⟨inst, hinst⟩ := (program_function hZF hq).2 k
    ((mem_succ hZF k k).mpr (Or.inr rfl))
  have hk : E k d := functionOn_typed hZF hf.1 (rel_mono hqr hinst)
  exact hf.2.1.2.2 k hk

/-- Compile after any actual valid prefix, preserving its whole graph. -/
theorem exists_compilation (hZF : ZFModel E) {n : ℕ} (φ : Formula n)
    {p d : M} (hp : IsProgram E p d) :
    ∃ q k : M, IsNatural E k ∧ Subset E d k ∧ Subset E p q ∧ Compiles hZF φ q k := by
  induction φ generalizing p d with
  | falsum =>
    let q := append hZF p d 0 (empty hZF) (empty hZF)
    have hzero := numeral_natural hZF 0
    refine ⟨q, d, hp.1, fun _ h => h, append_prefix hZF p d 0 _ _,
      append0 hZF hp hzero hzero, ?_⟩
    intro A r m f V hqr hf hiV env s hs
    exact node_falsum_iff hZF hf (rel_mono hqr (rel_append_at hZF p d 0 _ _)) hiV s
  | equal i j =>
    let q := append hZF p d 1 (numeral hZF i.val) (numeral hZF j.val)
    refine ⟨q, d, hp.1, fun _ h => h, append_prefix hZF p d 1 _ _,
      append1 hZF hp (numeral_natural hZF i.val) (numeral_natural hZF j.val), ?_⟩
    intro A r m f V hqr hf hiV env s hs
    exact (node_equal_values_iff hZF hf
      (rel_mono hqr (rel_append_at hZF p d 1 _ _)) hiV hs.1.1.2 (hs.2 i) (hs.2 j)).trans
        (and_iff_right (represents_finiteSequence hZF hs))
  | member i j =>
    let q := append hZF p d 2 (numeral hZF i.val) (numeral hZF j.val)
    refine ⟨q, d, hp.1, fun _ h => h, append_prefix hZF p d 2 _ _,
      append2 hZF hp (numeral_natural hZF i.val) (numeral_natural hZF j.val), ?_⟩
    intro A r m f V hqr hf hiV env s hs
    exact (node_member_values_iff hZF hf
      (rel_mono hqr (rel_append_at hZF p d 2 _ _)) hiV hs.1.1.2 (hs.2 i) (hs.2 j)).trans
        (and_iff_right (represents_finiteSequence hZF hs))
  | implies a b iha ihb =>
    obtain ⟨qa, ka, hka, hdka, hpqa, hqa, hsemA⟩ := iha hp
    obtain ⟨qb, kb, hkb, hakb, haqb, hqb, hsemB⟩ := ihb hqa
    let k := succ hZF kb
    let q := append hZF qb k 3 ka kb
    have hak : E ka k := (mem_succ hZF ka kb).mpr (Or.inl
      (hakb ka ((mem_succ hZF ka ka).mpr (Or.inr rfl))))
    have hbk : E kb k := (mem_succ hZF kb kb).mpr (Or.inr rfl)
    have hqbq : Subset E qb q := append_prefix hZF qb k 3 ka kb
    have hqaq : Subset E qa q := fun x hx => hqbq x (haqb x hx)
    have hdk : Subset E d k := by
      intro x hx
      exact (mem_succ hZF x kb).mpr (Or.inl
        (hakb x ((mem_succ hZF x ka).mpr (Or.inl (hdka x hx)))))
    refine ⟨q, k, (mem_omega hZF k).mp
      (succ_mem_omega hZF ((mem_omega hZF kb).mpr hkb)), hdk,
      fun x hx => hqaq x (hpqa x hx), append3 hZF hqb hak hbk, ?_⟩
    intro A r m f V hqr hf hiV env s hs
    have hqar : Subset E qa r := fun x hx => hqr x (hqaq x hx)
    have hqbr : Subset E qb r := fun x hx => hqr x (hqbq x hx)
    obtain ⟨Va, haV⟩ := subprogram_root_value hZF hqa hqar hf
    obtain ⟨Vb, hbV⟩ := subprogram_root_value hZF hqb hqbr hf
    exact (node_implies_at hZF hf
      (rel_mono hqr (rel_append_at hZF qb k 3 ka kb)) hiV hak hbk haV hbV
        (represents_finiteSequence hZF hs)).trans
      (imp_congr (hsemA A r m f Va hqar hf haV env s hs)
        (hsemB A r m f Vb hqbr hf hbV env s hs))
  | all a ih =>
    obtain ⟨qa, ka, hka, hdka, hpqa, hqa, hsemA⟩ := ih hp
    let k := succ hZF ka
    let q := append hZF qa k 4 ka (empty hZF)
    have hak : E ka k := (mem_succ hZF ka ka).mpr (Or.inr rfl)
    have hqaq : Subset E qa q := append_prefix hZF qa k 4 ka (empty hZF)
    refine ⟨q, k, (mem_omega hZF k).mp
      (succ_mem_omega hZF ((mem_omega hZF ka).mpr hka)),
      fun x hx => (mem_succ hZF x ka).mpr (Or.inl (hdka x hx)),
      fun x hx => hqaq x (hpqa x hx), append4 hZF hqa hak (numeral_natural hZF 0), ?_⟩
    intro A r m f V hqr hf hiV env s hs
    have hqar : Subset E qa r := fun x hx => hqr x (hqaq x hx)
    obtain ⟨Va, haV⟩ := subprogram_root_value hZF hqa hqar hf
    have hfinite := represents_finiteSequence hZF hs
    rw [node_all_iff hZF hf (rel_mono hqr (rel_append_at hZF qa k 4 ka _)) hiV hak haV,
      and_iff_right hfinite]
    constructor
    · intro h x hx
      obtain ⟨t, ht, htV⟩ := h x hx
      exact (hsemA A r m f Va hqar hf haV (extend x env) t
        (represents_cons hZF hs hx ht)).mp htV
    · intro h x hx
      obtain ⟨t, ht, _⟩ := exists_unique_cons hZF hfinite hx
      exact ⟨t, ht, (hsemA A r m f Va hqar hf haV (extend x env) t
        (represents_cons hZF hs hx ht)).mpr (h x hx)⟩

/-- A single actual code works for every set structure and every represented
valuation of the standard external formula. -/
theorem exists_code_adequate (hZF : ZFModel E) {n : ℕ} (φ : Formula n) :
    ∃ e : M, E e (codes hZF) ∧ ∀ (A : M) (env : Fin n → M) (s : M),
      Represents hZF A env s → (Sat E A e s ↔ RealizeWithin E A φ env) := by
  obtain ⟨e, k, hk, _, _, he, hsem⟩ := exists_compilation hZF φ (empty_program hZF)
  refine ⟨e, (mem_codes hZF e).mpr
    ((isCode_iff hZF e).mpr ⟨k, (mem_omega hZF k).mpr hk, he⟩), ?_⟩
  intro A env s hs
  obtain ⟨f, hf, _⟩ := exists_unique_truthEvaluation hZF A he
  obtain ⟨V, hV⟩ := subprogram_root_value hZF he (fun _ h => h) hf
  exact (sat_iff_last_mem hZF he.1 hf
    ((isSuccessor_iff hZF _ _).mpr rfl) hV s).trans
      (hsem A e (succ hZF k) f V (fun _ h => h) hf hV env s hs)

end Boffa.InternalFormulaCompilation
