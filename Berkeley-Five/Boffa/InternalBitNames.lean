import Boffa.InternalFunctionFormulas

/-!
# Actual internal codes for coordinate names and a distinguished set name

The two Boolean values and the tags used for names are actual objects of
the arbitrary ZF structure. Kuratowski-pair injectivity proves injectivity
of the name coding. The name domain and coordinate-membership predicate
are expressed by concrete formulas in the pure membership language.

This is a coordinate/distinguished-set name structure. It does not assert
that these names form the full set-name universe or a model of ZF. The
formulas and their correctness are constructed without definability
callbacks or external well-foundedness of the ground membership relation.
-/

namespace Boffa.InternalBitNames

open MembershipLanguage InternalSets InternalFunctionFormulas

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def zero (hZF : ZFModel E) : M := empty hZF

noncomputable def one (hZF : ZFModel E) : M := singleton hZF (zero hZF)

noncomputable def booleans (hZF : ZFModel E) : M := pair hZF (zero hZF) (one hZF)

theorem zero_ne_one (hZF : ZFModel E) : zero hZF ≠ one hZF :=
  empty_ne_singleton hZF (empty hZF)

noncomputable def codeBool (hZF : ZFModel E) : Bool → M
  | false => zero hZF
  | true => one hZF

theorem codeBool_injective (hZF : ZFModel E) : Function.Injective (codeBool hZF) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact False.elim (zero_ne_one hZF h)
  · exact False.elim (zero_ne_one hZF h.symm)
  · rfl

@[simp]
theorem mem_booleans (hZF : ZFModel E) (x : M) :
    E x (booleans hZF) ↔ x = zero hZF ∨ x = one hZF :=
  mem_pair hZF x (zero hZF) (one hZF)

theorem codeBool_mem (hZF : ZFModel E) (b : Bool) : E (codeBool hZF b) (booleans hZF) := by
  cases b with
  | false => exact (mem_booleans hZF _).mpr (Or.inl rfl)
  | true => exact (mem_booleans hZF _).mpr (Or.inr rfl)

theorem mem_booleans_iff_codeBool (hZF : ZFModel E) (x : M) :
    E x (booleans hZF) ↔ ∃ b : Bool, codeBool hZF b = x := by
  constructor
  · intro hx
    rcases (mem_booleans hZF x).mp hx with hx | hx
    · exact ⟨false, hx.symm⟩
    · exact ⟨true, hx.symm⟩
  · rintro ⟨b, rfl⟩
    exact codeBool_mem hZF b

abbrev Coordinate (E : M → M → Prop) (A : M) := {x : M // E x A}

abbrev Name (E : M → M → Prop) (A : M) := Option (Coordinate E A)

/-- The distinguished name has tag one; coordinate names have tag zero. -/
noncomputable def code (hZF : ZFModel E) (A : M) : Name E A → M
  | none => orderedPair hZF (one hZF) (zero hZF)
  | some c => orderedPair hZF (zero hZF) c.val

theorem code_some_ne_none (hZF : ZFModel E) (A : M) (c : Coordinate E A) :
    code hZF A (some c) ≠ code hZF A none := by
  intro h
  exact zero_ne_one hZF
    ((orderedPair_eq_iff hZF (zero hZF) c.val (one hZF) (zero hZF)).mp h).1

theorem code_injective (hZF : ZFModel E) (A : M) : Function.Injective (code hZF A) := by
  intro a b h
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some d => exact False.elim (code_some_ne_none hZF A d h.symm)
  | some c =>
      cases b with
      | none => exact False.elim (code_some_ne_none hZF A c h)
      | some d =>
          have hcd : c.val = d.val :=
            ((orderedPair_eq_iff hZF (zero hZF) c.val (zero hZF) d.val).mp h).2
          exact congrArg Option.some (Subtype.ext hcd)

/-- Slots `[n,A,zero,one]`: either the distinguished name, or a coordinate
name whose coordinate belongs to the actual bound A. -/
def nameFormula : Formula 4 :=
  (orderedPairAt 0 3 2).or
    ((Formula.member 0 2).and (orderedPairAt 1 3 0)).exists_

theorem realize_nameFormula_raw (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E nameFormula env ↔
      IsOrderedPair E (env 0) (env 3) (env 2) ∨
        ∃ c : M, E c (env 1) ∧ IsOrderedPair E (env 0) (env 2) c := by
  simp only [nameFormula, realize_or, realize_exists, realize_and,
    realize_orderedPairAt, Realize]
  rfl

noncomputable def nameValuation (hZF : ZFModel E) (A x : M) : Fin 4 → M :=
  extend x (extend A (extend (zero hZF) (extend (one hZF) Fin.elim0)))

/-- The concrete name formula defines exactly the image of the constructed
name coding, with both domain directions proved. -/
theorem realize_nameFormula (hZF : ZFModel E) (A x : M) :
    Realize E nameFormula (nameValuation hZF A x) ↔
      ∃ a : Name E A, code hZF A a = x := by
  rw [realize_nameFormula_raw E]
  change (IsOrderedPair E x (one hZF) (zero hZF) ∨
    ∃ c : M, E c A ∧ IsOrderedPair E x (zero hZF) c) ↔ _
  constructor
  · rintro (h | ⟨c, hc, h⟩)
    · exact ⟨none, ((isOrderedPair_iff hZF x (one hZF) (zero hZF)).mp h).symm⟩
    · exact ⟨some ⟨c, hc⟩, ((isOrderedPair_iff hZF x (zero hZF) c).mp h).symm⟩
  · rintro ⟨a, rfl⟩
    cases a with
    | none => exact Or.inl ((isOrderedPair_iff hZF _ _ _).mpr rfl)
    | some c => exact Or.inr ⟨c.val, c.property, (isOrderedPair_iff hZF _ _ _).mpr rfl⟩

/-- The coordinate-membership relation to be used by the concrete forcing
instance. Every other shape of membership is false. -/
def Member (hZF : ZFModel E) {A : M} (p : M) : Name E A → Name E A → Prop
  | some c, none => Rel E p c.val (one hZF)
  | _, _ => False

/-- Slots `[p,a,b,A,zero,one]`: b is distinguished and a codes a coordinate
assigned one by the actual internal relation p. -/
def memberFormula : Formula 6 :=
  (orderedPairAt 2 5 4).and
    ((Formula.member 0 4).and
      ((orderedPairAt 2 5 0).and (relAt 1 0 6))).exists_

theorem realize_memberFormula_raw (E : M → M → Prop) (env : Fin 6 → M) :
    Realize E memberFormula env ↔
      IsOrderedPair E (env 2) (env 5) (env 4) ∧
        ∃ c : M, E c (env 3) ∧
          IsOrderedPair E (env 1) (env 4) c ∧ Rel E (env 0) c (env 5) := by
  simp only [memberFormula, realize_and, realize_exists, realize_orderedPairAt,
    realize_relAt, Realize]
  rfl

noncomputable def memberValuation (hZF : ZFModel E) (A p a b : M) : Fin 6 → M :=
  extend p (extend a (extend b
    (extend A (extend (zero hZF) (extend (one hZF) Fin.elim0)))))

/-- Atomic membership has an actual defining formula on all coded names.
The tags and pair injectivity prove that no other name shapes qualify. -/
theorem realize_memberFormula (hZF : ZFModel E) (A p : M) (a b : Name E A) :
    Realize E memberFormula (memberValuation hZF A p (code hZF A a) (code hZF A b)) ↔
      Member hZF p a b := by
  rw [realize_memberFormula_raw E]
  change (IsOrderedPair E (code hZF A b) (one hZF) (zero hZF) ∧
    ∃ c : M, E c A ∧ IsOrderedPair E (code hZF A a) (zero hZF) c ∧
      Rel E p c (one hZF)) ↔ _
  constructor
  · rintro ⟨hb, c, hc, ha, hrel⟩
    have hb' : code hZF A b = code hZF A none :=
      (isOrderedPair_iff hZF _ _ _).mp hb
    have ha' : code hZF A a = code hZF A (some ⟨c, hc⟩) :=
      (isOrderedPair_iff hZF _ _ _).mp ha
    have hbn := code_injective hZF A hb'
    have has := code_injective hZF A ha'
    subst b
    subst a
    exact hrel
  · intro h
    cases a with
    | none => exact h.elim
    | some c =>
        cases b with
        | some d => exact h.elim
        | none =>
            exact ⟨(isOrderedPair_iff hZF _ _ _).mpr rfl, c.val, c.property,
              (isOrderedPair_iff hZF _ _ _).mpr rfl, h⟩

end Boffa.InternalBitNames
