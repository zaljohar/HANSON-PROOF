import Boffa.InternalOmegaSquared
import Boffa.BerkeleyDefinition
import Boffa.BoffaConsistency

/-! A closed sentence in the pure membership language, with the same proof
calculus and notion of consistency as BoffaTheory. All satisfaction tests
used for elementary embeddings are programs *in* the structure. -/
namespace Berkeley
open Boffa MembershipLanguage InternalFunctionFormulas InternalOmega
  InternalOmegaSquared InternalOrdinals InternalCardinals InternalSetSatisfaction InternalFormulaCodes
  BoffaTheory

variable {M : Type} {E : M → M → Prop}

/-- Context after the four binders is d,t,s,p,T,e. -/
def elementaryFormula : Formula 2 :=
  .all <| .all <| .all <| .all <|
    .implies (codeAt 3) <| .implies (naturalAt 0) <|
    .implies (functionFormula.rename (ternaryVars 2 0 4)) <|
    .implies (functionFormula.rename (ternaryVars 1 0 4)) <|
    .implies (.all (.all (.all (.implies (relAt 5 2 1)
      (.implies (relAt 4 2 0) (relAt 8 1 0)))))) <|
    .iff (satFormula.rename (ternaryVars 4 3 2)) (satFormula.rename (ternaryVars 4 3 1))

theorem elementary_spec (a : Fin 2 → M) :
    Realize E elementaryFormula a ↔ Elementary E (a 0) (a 1) := by
  simp only [elementaryFormula, Realize, realize_codeAt, realize_naturalAt,
    realize_rename, realize_functionFormula, realize_relAt, realize_iff, realize_satFormula]
  rfl

/-- The two existential witnesses under T, ξ are the critical point and
the graph of the map. The last context is e,ρ,ξ,T,δ. -/
def berkeleyFormula : Formula 1 :=
  .and cardinalFormula <| .and
    (.exists_ (.and (omegaSetFormula.rename (unaryVars 0)) (.member 0 1))) <|
    .all <| .implies (transitiveAt 0) <| .implies (.member 1 0) <|
    .all <| .implies (.member 0 2) <| .exists_ <| .exists_ <|
    .and (.member 2 1) <| .and (.member 1 4) <|
    .and (functionFormula.rename (ternaryVars 0 3 3)) <|
    .and (.neg (relAt 0 1 1)) <|
    .and (.all (.implies (.member 0 2) (relAt 1 0 0))) <|
    elementaryFormula.rename (binaryVars 3 0)

theorem berkeley_spec (hz : ZFModel E) (a : Fin 1 → M) :
    Realize E berkeleyFormula a ↔ IsBerkeley E hz (a 0) := by
  simp only [berkeleyFormula, realize_and, realize_cardinalFormula, realize_exists,
    realize_rename, realize_omegaSetFormula, omegaSet_iff_eq hz, Realize,
    realize_transitiveAt, realize_functionFormula, realize_neg, realize_relAt,
    elementary_spec, unaryVars, extend, Fin.cases_zero, exists_eq_left]
  rfl

def twoSentence : Formula 0 :=
  .exists_ <| .exists_ <| .and (.member 1 0) <|
    .and (berkeleyFormula.rename (unaryVars 1)) (berkeleyFormula.rename (unaryVars 0))

def Two (E : M → M → Prop) (hz : ZFModel E) : Prop :=
  ∃ δ Δ, E δ Δ ∧ IsBerkeley E hz δ ∧ IsBerkeley E hz Δ

theorem two_spec (hz : ZFModel E) :
    Realize E twoSentence Fin.elim0 ↔ Two E hz := by
  simp only [twoSentence, realize_exists, realize_and, Realize, realize_rename, berkeley_spec hz]
  rfl

def theoryTwo : RelationalLogic.Theory Unit :=
  zf () ∪ {RelationalLogic.pure () twoSentence}

def ConTwo : Prop := RelationalLogic.Consistent theoryTwo

def CountableTwo : Prop :=
  ∃ (W : Type) (_ : Countable W) (R : W → W → Prop) (hz : ZFModel R), Two R hz

open RelationalLogic in
theorem models_two (D : Unit → M → M → Prop) (c : ℕ → M) :
    (∀ p ∈ theoryTwo, Holds D c p) ↔ ∃ hz : ZFModel (D ()), Two (D ()) hz := by
  constructor
  · intro h
    have hz := (zf_spec (r := ()) D c).mp (fun p hp => h p (.inl hp))
    exact ⟨hz, (two_spec hz).mp ((pure_spec () c twoSentence _).mp (h _ (.inr rfl)))⟩
  · rintro ⟨hz, ht⟩ p (hp | hp)
    · exact (zf_spec (r := ()) D c).mpr hz p hp
    · cases hp
      exact (pure_spec () c twoSentence _).mpr ((two_spec hz).mpr ht)

open RelationalLogic in
theorem conTwo_iff : ConTwo ↔ CountableTwo := by
  constructor
  · intro h
    have free : ∀ p ∈ theoryTwo, constants p = ∅ := by
      rintro p (hp | hp)
      · exact zf_constant_free () p hp
      · cases hp
        exact constants_pure () twoSentence
    obtain ⟨W, hW, D, c, hc⟩ := countable_model free h
    exact ⟨W, hW, D (), (models_two D c).mp hc⟩
  · rintro ⟨W, _, R, hz, ht⟩
    obtain ⟨x, _⟩ := hz.empty_set
    exact consistent_of_model (fun _ => R) (fun _ => x)
      ((models_two _ _).mpr ⟨hz, ht⟩)

theorem forgetTwo (h : ConTwo) : ConZF :=
  fun contradiction => h (contradiction.mono (fun _ hp => Or.inl hp))

end Berkeley
