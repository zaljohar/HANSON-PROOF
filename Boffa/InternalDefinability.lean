import Boffa.InternalFiniteSequences
import Boffa.InternalSequenceCons

/-!
# Actual definability sets for one fixed standard defining formula

A fixed formula φ has slots `[x,code,parameters,A]`. For actual ground
sets C and S, Separation constructs the subsets of A that φ defines with
one code in C and one parameter object in S. A second Separation inside
the actual power set of A collects precisely those represented subsets.

Every defining predicate below has a standard whole-code formula suitable
for internal recursion. No quantification over an external family of Lean
formulas is used. This is generic infrastructure: identifying φ with an
internal satisfaction predicate requires a separate concrete instantiation.
-/

namespace Boffa.InternalDefinability

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFiniteSequences

universe u
variable {M : Type u} {E : M → M → Prop}

def env4 {A : Type u} (a b c d : A) : Fin 4 → A :=
  extend a (extend b (extend c (extend d Fin.elim0)))

def fourVars {n : ℕ} (a b c d : Fin n) : Fin 4 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))

/-- X is the entire bounded extension of one fixed formula instance. -/
def IsDefined (E : M → M → Prop) (φ : Formula 4) (A e s X : M) : Prop :=
  ∀ x : M, E x X ↔ E x A ∧ Realize E φ (env4 x e s A)

/-- Slots `[X,A,e,s]`; the defining formula receives `[x,e,s,A]`. -/
def definedFormula (φ : Formula 4) : Formula 4 :=
  .all ((Formula.member 0 1).iff
    ((Formula.member 0 2).and (φ.rename (fourVars 0 3 4 2))))

theorem defined_valuation (x : M) (env : Fin 4 → M) :
    (fun i => extend x env (fourVars 0 3 4 2 i)) = env4 x (env 2) (env 3) (env 1) := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

@[simp] theorem realize_definedFormula (E : M → M → Prop) (φ : Formula 4)
    (env : Fin 4 → M) :
    Realize E (definedFormula φ) env ↔ IsDefined E φ (env 1) (env 2) (env 3) (env 0) := by
  simp only [definedFormula, Realize, realize_iff, realize_and, realize_rename,
    defined_valuation, IsDefined]
  rfl

def definedAt {n : ℕ} (φ : Formula 4) (X A e s : Fin n) : Formula n :=
  (definedFormula φ).rename (fourVars X A e s)

@[simp] theorem realize_definedAt (E : M → M → Prop) (φ : Formula 4) {n : ℕ}
    (X A e s : Fin n) (env : Fin n → M) :
    Realize E (definedAt φ X A e s) env ↔
      IsDefined E φ (env A) (env e) (env s) (env X) := by
  simp only [definedAt, realize_rename, realize_definedFormula]
  rfl

theorem isDefined_subset {φ : Formula 4} {A e s X : M}
    (h : IsDefined E φ A e s X) : Subset E X A :=
  fun x hx => ((h x).mp hx).1

theorem isDefined_unique (hZF : ZFModel E) {φ : Formula 4} {A e s X Y : M}
    (hX : IsDefined E φ A e s X) (hY : IsDefined E φ A e s Y) : X = Y :=
  hZF.extensionality X Y (fun x => (hX x).trans (hY x).symm)

theorem exists_defined (hZF : ZFModel E) (φ : Formula 4) (A e s : M) :
    ∃ X : M, IsDefined E φ A e s X :=
  hZF.separation 3 φ (extend e (extend s (extend A Fin.elim0))) A

theorem exists_unique_defined (hZF : ZFModel E) (φ : Formula 4) (A e s : M) :
    ∃! X : M, IsDefined E φ A e s X := by
  obtain ⟨X, hX⟩ := exists_defined hZF φ A e s
  exact ⟨X, hX, fun Y hY => isDefined_unique hZF hY hX⟩

noncomputable def definedSubset (hZF : ZFModel E) (φ : Formula 4) (A e s : M) : M :=
  Classical.choose (exists_defined hZF φ A e s)

theorem definedSubset_isDefined (hZF : ZFModel E) (φ : Formula 4) (A e s : M) :
    IsDefined E φ A e s (definedSubset hZF φ A e s) :=
  Classical.choose_spec (exists_defined hZF φ A e s)

theorem mem_definedSubset (hZF : ZFModel E) (φ : Formula 4) (A e s x : M) :
    E x (definedSubset hZF φ A e s) ↔ E x A ∧ Realize E φ (env4 x e s A) :=
  definedSubset_isDefined hZF φ A e s x

theorem definedSubset_subset (hZF : ZFModel E) (φ : Formula 4) (A e s : M) :
    Subset E (definedSubset hZF φ A e s) A :=
  isDefined_subset (definedSubset_isDefined hZF φ A e s)

theorem isDefined_iff_eq (hZF : ZFModel E) (φ : Formula 4) (A e s X : M) :
    IsDefined E φ A e s X ↔ X = definedSubset hZF φ A e s :=
  ⟨fun h => isDefined_unique hZF h (definedSubset_isDefined hZF φ A e s),
    fun h => h.symm ▸ definedSubset_isDefined hZF φ A e s⟩

/-- Only actual ground code and parameter objects are quantified here. -/
def Represented (E : M → M → Prop) (φ : Formula 4) (C S A X : M) : Prop :=
  ∃ e : M, E e C ∧ ∃ s : M, E s S ∧ IsDefined E φ A e s X

/-- Slots `[X,A,C,S]`. -/
def representedFormula (φ : Formula 4) : Formula 4 :=
  ((Formula.member 1 4).and ((Formula.member 0 5).and
    (definedAt φ 2 3 1 0))).exists_.exists_

@[simp] theorem realize_representedFormula (E : M → M → Prop) (φ : Formula 4)
    (env : Fin 4 → M) :
    Realize E (representedFormula φ) env ↔
      Represented E φ (env 2) (env 3) (env 1) (env 0) := by
  simp only [representedFormula, realize_exists, realize_and, Realize,
    realize_definedAt, Represented]
  constructor
  · rintro ⟨e, s, he, hs, hX⟩
    exact ⟨e, he, s, hs, hX⟩
  · rintro ⟨e, he, s, hs, hX⟩
    exact ⟨e, s, he, hs, hX⟩

def representedAt {n : ℕ} (φ : Formula 4) (X A C S : Fin n) : Formula n :=
  (representedFormula φ).rename (fourVars X A C S)

@[simp] theorem realize_representedAt (E : M → M → Prop) (φ : Formula 4) {n : ℕ}
    (X A C S : Fin n) (env : Fin n → M) :
    Realize E (representedAt φ X A C S) env ↔
      Represented E φ (env C) (env S) (env A) (env X) := by
  simp only [representedAt, realize_rename, realize_representedFormula]
  rfl

theorem represented_subset {φ : Formula 4} {C S A X : M}
    (h : Represented E φ C S A X) : Subset E X A := by
  obtain ⟨_, _, _, _, hX⟩ := h
  exact isDefined_subset hX

/-- The whole actual set of subsets represented by codes and parameters. -/
def IsDefinability (E : M → M → Prop) (φ : Formula 4) (C S A D : M) : Prop :=
  ∀ X : M, E X D ↔ Represented E φ C S A X

/-- Slots `[D,A,C,S]`. -/
def definabilityFormula (φ : Formula 4) : Formula 4 :=
  .all ((Formula.member 0 1).iff (representedAt φ 0 2 3 4))

@[simp] theorem realize_definabilityFormula (E : M → M → Prop) (φ : Formula 4)
    (env : Fin 4 → M) :
    Realize E (definabilityFormula φ) env ↔
      IsDefinability E φ (env 2) (env 3) (env 1) (env 0) := by
  simp only [definabilityFormula, Realize, realize_iff, realize_representedAt,
    IsDefinability]
  rfl

def definabilityAt {n : ℕ} (φ : Formula 4) (D A C S : Fin n) : Formula n :=
  (definabilityFormula φ).rename (fourVars D A C S)

@[simp] theorem realize_definabilityAt (E : M → M → Prop) (φ : Formula 4) {n : ℕ}
    (D A C S : Fin n) (env : Fin n → M) :
    Realize E (definabilityAt φ D A C S) env ↔
      IsDefinability E φ (env C) (env S) (env A) (env D) := by
  simp only [definabilityAt, realize_rename, realize_definabilityFormula]
  rfl

theorem isDefinability_unique (hZF : ZFModel E) {φ : Formula 4} {C S A D D' : M}
    (hD : IsDefinability E φ C S A D) (hD' : IsDefinability E φ C S A D') : D = D' :=
  hZF.extensionality D D' (fun X => (hD X).trans (hD' X).symm)

theorem exists_definability (hZF : ZFModel E) (φ : Formula 4) (C S A : M) :
    ∃ D : M, IsDefinability E φ C S A D := by
  obtain ⟨D, hD⟩ := hZF.separation 3 (representedFormula φ)
    (extend A (extend C (extend S Fin.elim0))) (power hZF A)
  refine ⟨D, ?_⟩
  intro X
  rw [hD X, realize_representedFormula]
  change (E X (power hZF A) ∧ Represented E φ C S A X) ↔ _
  exact ⟨fun h => h.2,
    fun h => ⟨(mem_power hZF X A).mpr (represented_subset h), h⟩⟩

theorem exists_unique_definability (hZF : ZFModel E) (φ : Formula 4) (C S A : M) :
    ∃! D : M, IsDefinability E φ C S A D := by
  obtain ⟨D, hD⟩ := exists_definability hZF φ C S A
  exact ⟨D, hD, fun D' hD' => isDefinability_unique hZF hD' hD⟩

noncomputable def definability (hZF : ZFModel E) (φ : Formula 4) (C S A : M) : M :=
  Classical.choose (exists_definability hZF φ C S A)

theorem definability_isDefinability (hZF : ZFModel E) (φ : Formula 4) (C S A : M) :
    IsDefinability E φ C S A (definability hZF φ C S A) :=
  Classical.choose_spec (exists_definability hZF φ C S A)

theorem mem_definability (hZF : ZFModel E) (φ : Formula 4) (C S A X : M) :
    E X (definability hZF φ C S A) ↔ Represented E φ C S A X :=
  definability_isDefinability hZF φ C S A X

theorem isDefinability_iff_eq (hZF : ZFModel E) (φ : Formula 4) (C S A D : M) :
    IsDefinability E φ C S A D ↔ D = definability hZF φ C S A :=
  ⟨fun h => isDefinability_unique hZF h (definability_isDefinability hZF φ C S A),
    fun h => h.symm ▸ definability_isDefinability hZF φ C S A⟩

theorem definability_subset_power (hZF : ZFModel E) (φ : Formula 4) (C S A : M) :
    Subset E (definability hZF φ C S A) (power hZF A) := by
  intro X hX
  exact (mem_power hZF X A).mpr (represented_subset ((mem_definability hZF φ C S A X).mp hX))

theorem definedSubset_mem_definability (hZF : ZFModel E) (φ : Formula 4)
    {C S A e s : M} (he : E e C) (hs : E s S) :
    E (definedSubset hZF φ A e s) (definability hZF φ C S A) :=
  (mem_definability hZF φ C S A _).mpr
    ⟨e, he, s, hs, definedSubset_isDefined hZF φ A e s⟩

/-- Enlarging available codes/parameters is valid with the ambient A fixed. -/
theorem definability_mono (hZF : ZFModel E) (φ : Formula 4)
    {C C' S S' A : M} (hC : Subset E C C') (hS : Subset E S S') :
    Subset E (definability hZF φ C S A) (definability hZF φ C' S' A) := by
  intro X hX
  obtain ⟨e, he, s, hs, hdef⟩ := (mem_definability hZF φ C S A X).mp hX
  exact (mem_definability hZF φ C' S' A X).mpr ⟨e, hC e he, s, hS s hs, hdef⟩

theorem definedSubset_congr (hZF : ZFModel E) (φ ψ : Formula 4) (A e s : M)
    (h : ∀ x : M, E x A → (Realize E φ (env4 x e s A) ↔ Realize E ψ (env4 x e s A))) :
    definedSubset hZF φ A e s = definedSubset hZF ψ A e s := by
  apply hZF.extensionality
  intro x
  rw [mem_definedSubset hZF φ, mem_definedSubset hZF ψ]
  exact and_congr_right (h x)

theorem definability_congr (hZF : ZFModel E) (φ ψ : Formula 4) (C S A : M)
    (h : ∀ e : M, E e C → ∀ s : M, E s S → ∀ x : M, E x A →
      (Realize E φ (env4 x e s A) ↔ Realize E ψ (env4 x e s A))) :
    definability hZF φ C S A = definability hZF ψ C S A := by
  apply hZF.extensionality
  intro X
  rw [mem_definability hZF φ, mem_definability hZF ψ]
  constructor
  · rintro ⟨e, he, s, hs, hX⟩
    refine ⟨e, he, s, hs, ?_⟩
    intro x
    exact (hX x).trans (and_congr_right (h e he s hs x))
  · rintro ⟨e, he, s, hs, hX⟩
    refine ⟨e, he, s, hs, ?_⟩
    intro x
    exact (hX x).trans (and_congr_right (fun hx => (h e he s hs x hx).symm))

/-- Representation using the whole internally finite parameter-sequence domain. -/
def SequenceRepresented (E : M → M → Prop) (φ : Formula 4) (C A X : M) : Prop :=
  ∃ e : M, E e C ∧ ∃ s : M, IsFiniteSequence E s A ∧ IsDefined E φ A e s X

/-- Slots `[X,A,C]`; both the code and actual parameter sequence are bound. -/
def sequenceRepresentedFormula (φ : Formula 4) : Formula 3 :=
  ((Formula.member 1 4).and
    ((finiteSequenceFormula.rename (binaryVars 0 3)).and
      (definedAt φ 2 3 1 0))).exists_.exists_

@[simp] theorem realize_sequenceRepresentedFormula (E : M → M → Prop)
    (φ : Formula 4) (env : Fin 3 → M) :
    Realize E (sequenceRepresentedFormula φ) env ↔
      SequenceRepresented E φ (env 2) (env 1) (env 0) := by
  simp only [sequenceRepresentedFormula, realize_exists, realize_and, Realize,
    realize_rename, realize_finiteSequenceFormula, realize_definedAt, SequenceRepresented]
  constructor
  · rintro ⟨e, s, he, hs, hX⟩
    exact ⟨e, he, s, hs, hX⟩
  · rintro ⟨e, he, s, hs, hX⟩
    exact ⟨e, s, he, hs, hX⟩

def sequenceRepresentedAt {n : ℕ} (φ : Formula 4) (X A C : Fin n) : Formula n :=
  (sequenceRepresentedFormula φ).rename (ternaryVars X A C)

@[simp] theorem realize_sequenceRepresentedAt (E : M → M → Prop)
    (φ : Formula 4) {n : ℕ} (X A C : Fin n) (env : Fin n → M) :
    Realize E (sequenceRepresentedAt φ X A C) env ↔
      SequenceRepresented E φ (env C) (env A) (env X) := by
  simp only [sequenceRepresentedAt, realize_rename, realize_sequenceRepresentedFormula]
  rfl

def IsSequenceDefinability (E : M → M → Prop) (φ : Formula 4) (C A D : M) : Prop :=
  ∀ X : M, E X D ↔ SequenceRepresented E φ C A X

/-- Slots `[D,A,C]`; no parameter-set object remains free. -/
def sequenceDefinabilityFormula (φ : Formula 4) : Formula 3 :=
  .all ((Formula.member 0 1).iff (sequenceRepresentedAt φ 0 2 3))

@[simp] theorem realize_sequenceDefinabilityFormula (E : M → M → Prop)
    (φ : Formula 4) (env : Fin 3 → M) :
    Realize E (sequenceDefinabilityFormula φ) env ↔
      IsSequenceDefinability E φ (env 2) (env 1) (env 0) := by
  simp only [sequenceDefinabilityFormula, Realize, realize_iff,
    realize_sequenceRepresentedAt, IsSequenceDefinability]
  rfl

def sequenceDefinabilityAt {n : ℕ} (φ : Formula 4) (D A C : Fin n) : Formula n :=
  (sequenceDefinabilityFormula φ).rename (ternaryVars D A C)

@[simp] theorem realize_sequenceDefinabilityAt (E : M → M → Prop)
    (φ : Formula 4) {n : ℕ} (D A C : Fin n) (env : Fin n → M) :
    Realize E (sequenceDefinabilityAt φ D A C) env ↔
      IsSequenceDefinability E φ (env C) (env A) (env D) := by
  simp only [sequenceDefinabilityAt, realize_rename, realize_sequenceDefinabilityFormula]
  rfl

noncomputable def sequenceDefinability (hZF : ZFModel E) (φ : Formula 4) (C A : M) : M :=
  definability hZF φ C (finiteSequences hZF A) A

theorem mem_sequenceDefinability (hZF : ZFModel E) (φ : Formula 4) (C A X : M) :
    E X (sequenceDefinability hZF φ C A) ↔ SequenceRepresented E φ C A X := by
  rw [sequenceDefinability, mem_definability hZF φ C (finiteSequences hZF A) A X]
  constructor
  · rintro ⟨e, he, s, hs, hX⟩
    exact ⟨e, he, s, (mem_finiteSequences hZF A s).mp hs, hX⟩
  · rintro ⟨e, he, s, hs, hX⟩
    exact ⟨e, he, s, (mem_finiteSequences hZF A s).mpr hs, hX⟩

theorem sequenceDefinability_isSequenceDefinability (hZF : ZFModel E)
    (φ : Formula 4) (C A : M) :
    IsSequenceDefinability E φ C A (sequenceDefinability hZF φ C A) :=
  mem_sequenceDefinability hZF φ C A

theorem isSequenceDefinability_unique (hZF : ZFModel E) {φ : Formula 4} {C A D D' : M}
    (hD : IsSequenceDefinability E φ C A D)
    (hD' : IsSequenceDefinability E φ C A D') : D = D' :=
  hZF.extensionality D D' (fun X => (hD X).trans (hD' X).symm)

theorem isSequenceDefinability_iff_eq (hZF : ZFModel E) (φ : Formula 4) (C A D : M) :
    IsSequenceDefinability E φ C A D ↔ D = sequenceDefinability hZF φ C A :=
  ⟨fun h => isSequenceDefinability_unique hZF h
      (sequenceDefinability_isSequenceDefinability hZF φ C A),
    fun h => h.symm ▸ sequenceDefinability_isSequenceDefinability hZF φ C A⟩

theorem exists_unique_sequenceDefinability (hZF : ZFModel E) (φ : Formula 4) (C A : M) :
    ∃! D : M, IsSequenceDefinability E φ C A D :=
  ⟨sequenceDefinability hZF φ C A, sequenceDefinability_isSequenceDefinability hZF φ C A,
    fun D hD => (isSequenceDefinability_iff_eq hZF φ C A D).mp hD⟩

theorem sequenceDefinability_subset_power (hZF : ZFModel E) (φ : Formula 4) (C A : M) :
    Subset E (sequenceDefinability hZF φ C A) (power hZF A) :=
  definability_subset_power hZF φ C (finiteSequences hZF A) A

theorem sequenceDefinability_mono_codes (hZF : ZFModel E) (φ : Formula 4)
    {C C' A : M} (hC : Subset E C C') :
    Subset E (sequenceDefinability hZF φ C A) (sequenceDefinability hZF φ C' A) :=
  definability_mono hZF φ hC (fun _ h => h)

/-- Given a standard whole-code predicate χ(C), this formula has only
the output D and input A free. Concrete uniqueness of χ is a separate input. -/
def packagedDefinabilityFormula (φ : Formula 4) (χ : Formula 1) : Formula 2 :=
  ((χ.rename (unaryVars 0)).and (sequenceDefinabilityAt φ 1 2 0)).exists_

@[simp] theorem realize_packagedDefinabilityFormula (E : M → M → Prop)
    (φ : Formula 4) (χ : Formula 1) (env : Fin 2 → M) :
    Realize E (packagedDefinabilityFormula φ χ) env ↔
      ∃ C : M, Realize E χ (fun _ : Fin 1 => C) ∧
        IsSequenceDefinability E φ C (env 1) (env 0) := by
  simp only [packagedDefinabilityFormula, realize_exists, realize_and,
    realize_rename, realize_sequenceDefinabilityAt]
  rfl

theorem packagedDefinability_iff_eq (hZF : ZFModel E) (φ : Formula 4) (χ : Formula 1)
    (C : M) (hC : ∀ C' : M, Realize E χ (fun _ : Fin 1 => C') ↔ C' = C) (D A : M) :
    Realize E (packagedDefinabilityFormula φ χ) (params2 D A) ↔
      D = sequenceDefinability hZF φ C A := by
  rw [realize_packagedDefinabilityFormula]
  constructor
  · rintro ⟨C', hC', hD⟩
    have heq := (hC C').mp hC'
    subst C'
    exact (isSequenceDefinability_iff_eq hZF φ C A D).mp hD
  · intro hD
    exact ⟨C, (hC C).mpr rfl, (isSequenceDefinability_iff_eq hZF φ C A D).mpr hD⟩

/-- The valuation for the supplied one standard satisfaction formula. -/
def satEnv {A : Type u} (a e t : A) : Fin 3 → A :=
  extend a (extend e (extend t Fin.elim0))

/-- Slots `[x,e,s,A]`: prepend x to s and apply Sat with slots `[A,e,t]`. -/
def satPrefixFormula (Sat : Formula 3) : Formula 4 :=
  ((InternalSequenceCons.consAt 0 1 3).and
    (Sat.rename (ternaryVars 4 2 0))).exists_

theorem satPrefix_valuation (t : M) (env : Fin 4 → M) :
    (fun i => extend t env (ternaryVars 4 2 0 i)) = satEnv (env 3) (env 1) t := by
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  refine Fin.cases rfl (fun i => ?_) i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

@[simp] theorem realize_satPrefixFormula (E : M → M → Prop)
    (Sat : Formula 3) (env : Fin 4 → M) :
    Realize E (satPrefixFormula Sat) env ↔
      ∃ t : M, InternalSequenceCons.Cons E t (env 0) (env 2) ∧
        Realize E Sat (satEnv (env 3) (env 1) t) := by
  simp only [satPrefixFormula, realize_exists, realize_and,
    InternalSequenceCons.realize_consAt, realize_rename, satPrefix_valuation]
  rfl

def IsSatDefined (E : M → M → Prop) (Sat : Formula 3) (A e s X : M) : Prop :=
  ∀ x : M, E x X ↔ E x A ∧ ∃ t : M, InternalSequenceCons.Cons E t x s ∧
    Realize E Sat (satEnv A e t)

theorem isDefined_satPrefix_iff (E : M → M → Prop) (Sat : Formula 3) (A e s X : M) :
    IsDefined E (satPrefixFormula Sat) A e s X ↔ IsSatDefined E Sat A e s X := by
  simp only [IsDefined, realize_satPrefixFormula, IsSatDefined, env4]
  rfl

noncomputable def satDefinedSubset (hZF : ZFModel E) (Sat : Formula 3) (A e s : M) : M :=
  definedSubset hZF (satPrefixFormula Sat) A e s

theorem satDefinedSubset_isSatDefined (hZF : ZFModel E) (Sat : Formula 3) (A e s : M) :
    IsSatDefined E Sat A e s (satDefinedSubset hZF Sat A e s) :=
  (isDefined_satPrefix_iff E Sat A e s _).mp
    (definedSubset_isDefined hZF (satPrefixFormula Sat) A e s)

theorem mem_satDefinedSubset (hZF : ZFModel E) (Sat : Formula 3) (A e s x : M) :
    E x (satDefinedSubset hZF Sat A e s) ↔ E x A ∧
      ∃ t : M, InternalSequenceCons.Cons E t x s ∧ Realize E Sat (satEnv A e t) :=
  satDefinedSubset_isSatDefined hZF Sat A e s x

/-- Within A the membership equation has exactly the intended Cons/Sat form. -/
theorem mem_satDefinedSubset_of_mem (hZF : ZFModel E) (Sat : Formula 3)
    {A e s x : M} (hx : E x A) :
    E x (satDefinedSubset hZF Sat A e s) ↔
      ∃ t : M, InternalSequenceCons.Cons E t x s ∧ Realize E Sat (satEnv A e t) := by
  rw [mem_satDefinedSubset hZF Sat A e s x]
  exact and_iff_right hx

theorem isSatDefined_unique (hZF : ZFModel E) {Sat : Formula 3} {A e s X Y : M}
    (hX : IsSatDefined E Sat A e s X) (hY : IsSatDefined E Sat A e s Y) : X = Y :=
  isDefined_unique hZF ((isDefined_satPrefix_iff E Sat A e s X).mpr hX)
    ((isDefined_satPrefix_iff E Sat A e s Y).mpr hY)

theorem exists_unique_satDefinedSubset (hZF : ZFModel E) (Sat : Formula 3) (A e s : M) :
    ∃! X : M, IsSatDefined E Sat A e s X :=
  ⟨satDefinedSubset hZF Sat A e s, satDefinedSubset_isSatDefined hZF Sat A e s,
    fun _ hX => isSatDefined_unique hZF hX (satDefinedSubset_isSatDefined hZF Sat A e s)⟩

/-- DefSat uses one actual code set and all actual internally finite parameters. -/
noncomputable def defSat (hZF : ZFModel E) (Sat : Formula 3) (C A : M) : M :=
  sequenceDefinability hZF (satPrefixFormula Sat) C A

def IsDefSat (E : M → M → Prop) (Sat : Formula 3) (C A D : M) : Prop :=
  ∀ X : M, E X D ↔ ∃ e : M, E e C ∧ ∃ s : M,
    IsFiniteSequence E s A ∧ IsSatDefined E Sat A e s X

theorem isSequenceDefinability_satPrefix_iff (E : M → M → Prop) (Sat : Formula 3)
    (C A D : M) :
    IsSequenceDefinability E (satPrefixFormula Sat) C A D ↔ IsDefSat E Sat C A D := by
  simp only [IsSequenceDefinability, SequenceRepresented, isDefined_satPrefix_iff, IsDefSat]

/-- Whole-code DefSat formula, slots `[D,A,C]`. -/
def defSatFormula (Sat : Formula 3) : Formula 3 :=
  sequenceDefinabilityFormula (satPrefixFormula Sat)

@[simp] theorem realize_defSatFormula (E : M → M → Prop) (Sat : Formula 3)
    (env : Fin 3 → M) :
    Realize E (defSatFormula Sat) env ↔ IsDefSat E Sat (env 2) (env 1) (env 0) :=
  (realize_sequenceDefinabilityFormula E (satPrefixFormula Sat) env).trans
    (isSequenceDefinability_satPrefix_iff E Sat _ _ _)

theorem defSat_isDefSat (hZF : ZFModel E) (Sat : Formula 3) (C A : M) :
    IsDefSat E Sat C A (defSat hZF Sat C A) :=
  (isSequenceDefinability_satPrefix_iff E Sat C A _).mp
    (sequenceDefinability_isSequenceDefinability hZF (satPrefixFormula Sat) C A)

theorem mem_defSat (hZF : ZFModel E) (Sat : Formula 3) (C A X : M) :
    E X (defSat hZF Sat C A) ↔ ∃ e : M, E e C ∧ ∃ s : M,
      IsFiniteSequence E s A ∧ IsSatDefined E Sat A e s X :=
  defSat_isDefSat hZF Sat C A X

theorem isDefSat_iff_eq (hZF : ZFModel E) (Sat : Formula 3) (C A D : M) :
    IsDefSat E Sat C A D ↔ D = defSat hZF Sat C A :=
  (isSequenceDefinability_satPrefix_iff E Sat C A D).symm.trans
    (isSequenceDefinability_iff_eq hZF (satPrefixFormula Sat) C A D)

theorem exists_unique_defSat (hZF : ZFModel E) (Sat : Formula 3) (C A : M) :
    ∃! D : M, IsDefSat E Sat C A D :=
  ⟨defSat hZF Sat C A, defSat_isDefSat hZF Sat C A,
    fun D hD => (isDefSat_iff_eq hZF Sat C A D).mp hD⟩

theorem defSat_subset_power (hZF : ZFModel E) (Sat : Formula 3) (C A : M) :
    Subset E (defSat hZF Sat C A) (power hZF A) :=
  sequenceDefinability_subset_power hZF (satPrefixFormula Sat) C A

theorem defSat_mono_codes (hZF : ZFModel E) (Sat : Formula 3)
    {C C' A : M} (hC : Subset E C C') :
    Subset E (defSat hZF Sat C A) (defSat hZF Sat C' A) :=
  sequenceDefinability_mono_codes hZF (satPrefixFormula Sat) hC

theorem satDefinedSubset_mem_defSat (hZF : ZFModel E) (Sat : Formula 3)
    {C A e s : M} (he : E e C) (hs : IsFiniteSequence E s A) :
    E (satDefinedSubset hZF Sat A e s) (defSat hZF Sat C A) :=
  (mem_defSat hZF Sat C A _).mpr ⟨e, he, s, hs, satDefinedSubset_isSatDefined hZF Sat A e s⟩

/-- On valid parameters every Cons witness passed to Sat is itself a valid
internally finite sequence over A, including nonstandard finite lengths. -/
theorem sat_argument_finiteSequence (hZF : ZFModel E) {A e s x t : M}
    (Sat : Formula 3) (hs : IsFiniteSequence E s A) (hx : E x A)
    (ht : InternalSequenceCons.Cons E t x s) (_hSat : Realize E Sat (satEnv A e t)) :
    IsFiniteSequence E t A :=
  InternalSequenceCons.cons_finiteSequence hZF hs hx ht

end Boffa.InternalDefinability
