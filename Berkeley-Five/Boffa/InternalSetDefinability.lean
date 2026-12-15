import Boffa.InternalSetSatisfaction
import Boffa.InternalFormulaCodes
import Boffa.InternalDefinability
import Boffa.InternalFormulaProgramBuilders

/-!
# Concrete internal definability from actual formula-program satisfaction

The satisfaction formula and the complete actual program-code set are
fixed constructions, not callbacks. Separation inside A constructs each
defined subset; Separation inside the actual power set of A collects all
subsets represented by a code and an internally finite parameter sequence.
A standard two-slot formula specifies the entire Def output uniquely.

This is definability for the concrete instruction-program semantics.
Standard-formula adequacy and later constructible-hierarchy claims are
separate theorems.
-/

namespace Boffa.InternalSetDefinability

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOmega InternalUnboundedFunctions InternalInfiniteCardinals
  InternalFiniteSequences InternalSequenceCons InternalFormulaCodes

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def definedSubset (hZF : ZFModel E) (A e s : M) : M :=
  InternalDefinability.satDefinedSubset hZF InternalSetSatisfaction.satFormula A e s

def Defines (E : M → M → Prop) (A e s X : M) : Prop :=
  ∀ x : M, E x X ↔ E x A ∧ ∃ t : M, Cons E t x s ∧ InternalSetSatisfaction.Sat E A e t

theorem isSatDefined_iff (A e s X : M) :
    InternalDefinability.IsSatDefined E InternalSetSatisfaction.satFormula A e s X ↔
      Defines E A e s X := by
  simp only [InternalDefinability.IsSatDefined, InternalSetSatisfaction.realize_satFormula,
    Defines, InternalDefinability.satEnv]
  rfl

theorem definedSubset_defines (hZF : ZFModel E) (A e s : M) :
    Defines E A e s (definedSubset hZF A e s) :=
  (isSatDefined_iff A e s _).mp
    (InternalDefinability.satDefinedSubset_isSatDefined hZF InternalSetSatisfaction.satFormula A e s)

theorem mem_definedSubset (hZF : ZFModel E) (A e s x : M) :
    E x (definedSubset hZF A e s) ↔ E x A ∧
      ∃ t : M, Cons E t x s ∧ InternalSetSatisfaction.Sat E A e t :=
  definedSubset_defines hZF A e s x

theorem definedSubset_subset (hZF : ZFModel E) (A e s : M) :
    Subset E (definedSubset hZF A e s) A :=
  InternalDefinability.definedSubset_subset hZF
    (InternalDefinability.satPrefixFormula InternalSetSatisfaction.satFormula) A e s

theorem defines_unique (hZF : ZFModel E) {A e s X Y : M}
    (hX : Defines E A e s X) (hY : Defines E A e s Y) : X = Y :=
  hZF.extensionality X Y (fun x => (hX x).trans (hY x).symm)

theorem defines_iff_eq (hZF : ZFModel E) (A e s X : M) :
    Defines E A e s X ↔ X = definedSubset hZF A e s :=
  ⟨fun h => defines_unique hZF h (definedSubset_defines hZF A e s),
    fun h => h.symm ▸ definedSubset_defines hZF A e s⟩

theorem exists_unique_definedSubset (hZF : ZFModel E) (A e s : M) :
    ∃! X : M, Defines E A e s X :=
  ⟨definedSubset hZF A e s, definedSubset_defines hZF A e s,
    fun X hX => (defines_iff_eq hZF A e s X).mp hX⟩

noncomputable def Def (hZF : ZFModel E) (A : M) : M :=
  InternalDefinability.defSat hZF InternalSetSatisfaction.satFormula (codes hZF) A

def IsDef (E : M → M → Prop) (A D : M) : Prop :=
  ∀ X : M, E X D ↔ ∃ e : M, IsCode E e ∧ ∃ s : M,
    IsFiniteSequence E s A ∧ Defines E A e s X

theorem mem_Def (hZF : ZFModel E) (A X : M) :
    E X (Def hZF A) ↔ ∃ e : M, IsCode E e ∧ ∃ s : M,
      IsFiniteSequence E s A ∧ Defines E A e s X := by
  rw [Def, InternalDefinability.mem_defSat hZF InternalSetSatisfaction.satFormula (codes hZF) A X]
  simp only [mem_codes hZF, isSatDefined_iff]

theorem Def_isDef (hZF : ZFModel E) (A : M) : IsDef E A (Def hZF A) := mem_Def hZF A

theorem isDef_unique (hZF : ZFModel E) {A D D' : M}
    (hD : IsDef E A D) (hD' : IsDef E A D') : D = D' :=
  hZF.extensionality D D' (fun X => (hD X).trans (hD' X).symm)

theorem isDef_iff_eq (hZF : ZFModel E) (A D : M) : IsDef E A D ↔ D = Def hZF A :=
  ⟨fun h => isDef_unique hZF h (Def_isDef hZF A), fun h => h.symm ▸ Def_isDef hZF A⟩

theorem exists_unique_Def (hZF : ZFModel E) (A : M) : ∃! D : M, IsDef E A D :=
  ⟨Def hZF A, Def_isDef hZF A, fun D hD => (isDef_iff_eq hZF A D).mp hD⟩

/-- Both the satisfaction predicate and the whole code-set definition are
concrete. The only free slots are `[output,input] = [D,A]`. -/
def defFormula : Formula 2 :=
  InternalDefinability.packagedDefinabilityFormula
    (InternalDefinability.satPrefixFormula InternalSetSatisfaction.satFormula) codesFormula

theorem realize_defFormula_eq (hZF : ZFModel E) (env : Fin 2 → M) :
    Realize E defFormula env ↔ env 0 = Def hZF (env 1) := by
  have henv : env = params2 (env 0) (env 1) := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [henv]
  exact InternalDefinability.packagedDefinability_iff_eq hZF _ _ (codes hZF)
    (fun C => (realize_codesFormula E _).trans (isCodes_iff_eq hZF C)) (env 0) (env 1)

theorem realize_defFormula (hZF : ZFModel E) (env : Fin 2 → M) :
    Realize E defFormula env ↔ IsDef E (env 1) (env 0) :=
  (realize_defFormula_eq hZF env).trans (isDef_iff_eq hZF (env 1) (env 0)).symm

def defAt {n : ℕ} (D A : Fin n) : Formula n := defFormula.rename (binaryVars D A)

theorem realize_defAt (hZF : ZFModel E) {n : ℕ} (D A : Fin n) (env : Fin n → M) :
    Realize E (defAt D A) env ↔ IsDef E (env A) (env D) := by
  rw [defAt, realize_rename, realize_defFormula hZF]
  rfl

theorem Def_subset_power (hZF : ZFModel E) (A : M) :
    Subset E (Def hZF A) (power hZF A) :=
  InternalDefinability.defSat_subset_power hZF InternalSetSatisfaction.satFormula (codes hZF) A

theorem definedSubset_mem_Def (hZF : ZFModel E) {A e s : M}
    (he : IsCode E e) (hs : IsFiniteSequence E s A) :
    E (definedSubset hZF A e s) (Def hZF A) :=
  (mem_Def hZF A _).mpr ⟨e, he, s, hs, definedSubset_defines hZF A e s⟩

/-- Every member of the actual code set has a unique actual truth set.
No satisfaction-existence premise remains in the concrete Def construction. -/
theorem code_exists_unique_truthSet (hZF : ZFModel E) (A : M) {e : M} (he : IsCode E e) :
    ∃! V : M, InternalSetSatisfaction.IsTruthSet E A e V := by
  obtain ⟨n, hn, hp⟩ := (isCode_iff hZF e).mp he
  exact InternalSetSatisfaction.exists_unique_truthSet hZF A hp.1
    (succ_ne_empty hZF n) (functionOn_of_function (program_function hZF hp))

theorem member_code_exists_unique_truthSet (hZF : ZFModel E) (A : M) {e : M}
    (he : E e (codes hZF)) :
    ∃! V : M, InternalSetSatisfaction.IsTruthSet E A e V :=
  code_exists_unique_truthSet hZF A ((mem_codes hZF e).mp he)

theorem empty_parameter_sequence (hZF : ZFModel E) (A : M) :
    IsFiniteSequence E (empty hZF) A :=
  ⟨empty hZF, numeral_natural hZF 0, isFunction_empty hZF A⟩

/-- A genuine one-node falsity program represents the empty subset. -/
theorem empty_mem_Def (hZF : ZFModel E) (A : M) : E (empty hZF) (Def hZF A) := by
  let e := InternalFormulaProgramBuilders.singletonProgram hZF 0 (numeral hZF 0) (numeral hZF 0)
  refine (mem_Def hZF A _).mpr ⟨e,
    InternalFormulaProgramBuilders.singleton_code0 hZF (numeral_natural hZF 0)
      (numeral_natural hZF 0), empty hZF, empty_parameter_sequence hZF A, ?_⟩
  intro x
  constructor
  · intro hx
    exact False.elim (mem_empty hZF x hx)
  · rintro ⟨_, t, _, hsat⟩
    exact False.elim ((InternalFormulaProgramBuilders.singleton_sat_falsum hZF A
      (numeral hZF 0) (numeral hZF 0) t).mp hsat)

/-- The genuine equality program x=x represents the whole ambient set. -/
theorem self_mem_Def (hZF : ZFModel E) (A : M) : E A (Def hZF A) := by
  let e := InternalFormulaProgramBuilders.singletonProgram hZF 1 (numeral hZF 0) (numeral hZF 0)
  have hs := empty_parameter_sequence hZF A
  refine (mem_Def hZF A A).mpr ⟨e,
    InternalFormulaProgramBuilders.singleton_code1 hZF (numeral_natural hZF 0)
      (numeral_natural hZF 0), empty hZF, hs, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨t, ht, _⟩ := exists_unique_cons hZF hs hx
    refine ⟨hx, t, ht, ?_⟩
    apply (InternalFormulaProgramBuilders.singleton_sat_equal hZF A
      (numeral hZF 0) (numeral hZF 0) t).mpr
    exact ⟨cons_finiteSequence hZF hs hx ht, x,
      (rel_cons_empty hZF ht x).mpr rfl, (rel_cons_empty hZF ht x).mpr rfl⟩
  · exact fun h => h.1

/-- On the empty ambient set the sole represented subset is the empty set. -/
theorem Def_empty (hZF : ZFModel E) : Def hZF (empty hZF) = singleton hZF (empty hZF) := by
  apply hZF.extensionality
  intro X
  rw [mem_singleton hZF]
  constructor
  · intro hX
    have hsub := (mem_power hZF X _).mp (Def_subset_power hZF _ X hX)
    exact empty_unique hZF (fun x hx => mem_empty hZF x (hsub x hx))
  · rintro rfl
    exact empty_mem_Def hZF _

/-- Membership with one actual parameter defines A ∩ a. For transitive A
and a∈A this is exactly a, without a definability-completeness assumption. -/
theorem mem_Def_of_mem_of_transitive (hZF : ZFModel E) {A a : M}
    (hA : InternalOrdinals.Transitive E A) (ha : E a A) : E a (Def hZF A) := by
  let e := InternalFormulaProgramBuilders.singletonProgram hZF 2 (numeral hZF 0) (numeral hZF 1)
  have hnil := empty_parameter_sequence hZF A
  obtain ⟨s, hscons, _⟩ := exists_unique_cons hZF hnil ha
  have hs := cons_finiteSequence hZF hnil ha hscons
  have hs0 : Rel E s (empty hZF) a := (rel_cons_empty hZF hscons a).mpr rfl
  refine (mem_Def hZF A a).mpr ⟨e,
    InternalFormulaProgramBuilders.singleton_code2 hZF (numeral_natural hZF 0)
      (numeral_natural hZF 1), s, hs, ?_⟩
  intro x
  constructor
  · intro hxa
    have hx := hA a ha x hxa
    obtain ⟨t, ht, _⟩ := exists_unique_cons hZF hs hx
    refine ⟨hx, t, ht, ?_⟩
    apply (InternalFormulaProgramBuilders.singleton_sat_member hZF A
      (numeral hZF 0) (numeral hZF 1) t).mpr
    exact ⟨cons_finiteSequence hZF hs hx ht, x, a,
      (rel_cons_empty hZF ht x).mpr rfl,
      (rel_cons_succ hZF (InternalOrdinals.isOrdinal_empty hZF) ht a).mpr hs0, hxa⟩
  · rintro ⟨_, t, ht, hsat⟩
    obtain ⟨htseq, hmem⟩ := (InternalFormulaProgramBuilders.singleton_sat_member hZF A
      (numeral hZF 0) (numeral hZF 1) t).mp hsat
    obtain ⟨n, _, htf⟩ := htseq
    exact (InternalSatisfactionLaws.memberAt_iff htf.1.2
      ((rel_cons_empty hZF ht x).mpr rfl)
      ((rel_cons_succ hZF (InternalOrdinals.isOrdinal_empty hZF) ht a).mpr hs0)).mp hmem

theorem subset_Def_of_transitive (hZF : ZFModel E) {A : M}
    (hA : InternalOrdinals.Transitive E A) : Subset E A (Def hZF A) :=
  fun _ ha => mem_Def_of_mem_of_transitive hZF hA ha

theorem Def_transitive (hZF : ZFModel E) {A : M}
    (hA : InternalOrdinals.Transitive E A) : InternalOrdinals.Transitive E (Def hZF A) := by
  intro X hX x hx
  have hXA := (mem_power hZF X A).mp (Def_subset_power hZF A X hX)
  exact subset_Def_of_transitive hZF hA x (hXA x hx)

end Boffa.InternalSetDefinability
