import Boffa.InternalFreshRows
import Boffa.InternalNoNewSubsets

/-!
# Actual generic row names in the full manuscript extension

Each row is a genuine ground set name. Replacement first collects all
check names of members of the exact manuscript κ. Separation inside that
set times the actual condition set selects precisely the pairs whose
condition assigns bit one at the requested row coordinate. Its definition
has a fixed standard formula and no name-existence callback.

The membership equation is proved in the same full-name quotient used by
the ZF extension. Genericity meets an actual definable dense set separating
any two different row keys; neither external well-foundedness nor external
finiteness of the conditions is used.
-/

namespace Boffa.InternalGenericRows

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalFreshRows InternalChoice InternalRankReservoir
  InternalFullNameDecisions InternalNoNewSubsets GroundNameMap GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

def RowEntry (E : M → M → Prop) (κ t one x i c p : M) : Prop :=
  ∃ ξ : M, E ξ κ ∧ InternalCheckNames.IsCheck E t ξ c ∧
    AssignedCoordinate E p x i ξ one

/-- Slots `[c,p,x,i,κ,t,one]`. -/
def rowEntryFormula : Formula 7 :=
  ((Formula.member 0 5).and ((InternalCheckNames.checkAt 0 1 6).and
    (assignedCoordinateAt 2 3 4 0 7))).exists_

@[simp] theorem realize_rowEntryFormula (E : M → M → Prop) (env : Fin 7 → M) :
    Realize E rowEntryFormula env ↔
      RowEntry E (env 4) (env 5) (env 6) (env 2) (env 3) (env 0) (env 1) := by
  simp only [rowEntryFormula, realize_exists, realize_and, Realize,
    InternalCheckNames.realize_checkAt, realize_assignedCoordinateAt, RowEntry]
  rfl

def sevenVars {n : ℕ} (a b c d e f g : Fin n) : Fin 7 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d
    (Fin.cases e (Fin.cases f (Fin.cases g Fin.elim0))))))

def rowEntryAt {n : ℕ} (c p x i κ t one : Fin n) : Formula n :=
  rowEntryFormula.rename (sevenVars c p x i κ t one)

@[simp] theorem realize_rowEntryAt (E : M → M → Prop) {n : ℕ}
    (c p x i κ t one : Fin n) (env : Fin n → M) :
    Realize E (rowEntryAt c p x i κ t one) env ↔
      RowEntry E (env κ) (env t) (env one) (env x) (env i) (env c) (env p) := by
  simp only [rowEntryAt, realize_rename, realize_rowEntryFormula]
  rfl

def IsRowCode (E : M → M → Prop) (P κ t one x i ρ : M) : Prop :=
  ∀ z : M, E z ρ ↔ ∃ c p : M, IsOrderedPair E z c p ∧
    E p P ∧ RowEntry E κ t one x i c p

/-- Slots `[ρ,x,i,κ,P,t,one]`; the entire name code is specified. -/
def rowCodeFormula : Formula 7 :=
  .all ((Formula.member 0 1).iff
    (((orderedPairAt 2 1 0).and ((Formula.member 0 7).and
      (rowEntryAt 1 0 4 5 6 8 9))).exists_.exists_))

@[simp] theorem realize_rowCodeFormula (E : M → M → Prop) (env : Fin 7 → M) :
    Realize E rowCodeFormula env ↔
      IsRowCode E (env 4) (env 3) (env 5) (env 6) (env 1) (env 2) (env 0) := by
  simp only [rowCodeFormula, realize_iff, realize_exists, realize_and,
    Realize, realize_orderedPairAt, realize_rowEntryAt, IsRowCode]
  rfl

def rowCodeAt {n : ℕ} (ρ x i κ P t one : Fin n) : Formula n :=
  rowCodeFormula.rename (sevenVars ρ x i κ P t one)

@[simp] theorem realize_rowCodeAt (E : M → M → Prop) {n : ℕ}
    (ρ x i κ P t one : Fin n) (env : Fin n → M) :
    Realize E (rowCodeAt ρ x i κ P t one) env ↔
      IsRowCode E (env P) (env κ) (env t) (env one) (env x) (env i) (env ρ) := by
  simp only [rowCodeAt, realize_rename, realize_rowCodeFormula]
  rfl

theorem rowCode_unique (hZF : ZFModel E) {P κ t one x i ρ σ : M}
    (hρ : IsRowCode E P κ t one x i ρ) (hσ : IsRowCode E P κ t one x i σ) :
    ρ = σ := hZF.extensionality ρ σ (fun z => (hρ z).trans (hσ z).symm)

/-- The check-image of κ is an actual ground set obtained by Replacement. -/
noncomputable def checkImage (hZF : ZFModel E) (hAC : Choice E) (I : M) : M :=
  Classical.choose (exists_name_image hZF (checkDefinable hZF hAC I (kappa hZF hAC)))

theorem mem_checkImage (hZF : ZFModel E) (hAC : Choice E) (I c : M) :
    E c (checkImage hZF hAC I) ↔
      ∃ ξ : M, E ξ (kappa hZF hAC) ∧
        (checkName hZF hAC I ξ).val = c := by
  rw [checkImage, Classical.choose_spec
    (exists_name_image hZF (checkDefinable hZF hAC I (kappa hZF hAC))) c]
  constructor
  · rintro ⟨ξ, hξ⟩
    exact ⟨ξ.val, ξ.property, hξ⟩
  · rintro ⟨ξ, hξ, hc⟩
    exact ⟨⟨ξ, hξ⟩, hc⟩

theorem checkImage_names (hZF : ZFModel E) (hAC : Choice E) (I : M) :
    ∀ c : M, E c (checkImage hZF hAC I) →
      InternalSetNames.IsName E (InternalManuscriptDecisions.forcing hZF hAC I).carrier c := by
  intro c hc
  obtain ⟨ξ, _, hξ⟩ := (mem_checkImage hZF hAC I c).mp hc
  exact hξ ▸ (checkName hZF hAC I ξ).property

noncomputable def rowParameters (hZF : ZFModel E) (hAC : Choice E) (x i : M) : Fin 5 → M :=
  extend x (extend i (extend (kappa hZF hAC)
    (extend (empty hZF) (extend (InternalBitNames.one hZF) Fin.elim0))))

/-- The actual ground row name, with its hereditary namehood proved. -/
noncomputable def rowName (hZF : ZFModel E) (hAC : Choice E) (I x i : M) :
    Name hZF hAC I :=
  ⟨graph hZF rowEntryFormula (rowParameters hZF hAC x i)
      (checkImage hZF hAC I) (InternalManuscriptDecisions.forcing hZF hAC I).carrier,
    InternalSetNames.name_of_relation_to_names hZF (checkImage_names hZF hAC I)
      (graph_relation hZF _ _ _ _)⟩

theorem rel_rowName (hZF : ZFModel E) (hAC : Choice E) (I x i c p : M) :
    Rel E (rowName hZF hAC I x i).val c p ↔
      E p (InternalManuscriptDecisions.forcing hZF hAC I).carrier ∧
        ∃ ξ : M, E ξ (kappa hZF hAC) ∧ (checkName hZF hAC I ξ).val = c ∧
          Rel E p (InternalTripleForcing.triple hZF x i ξ) (InternalBitNames.one hZF) := by
  change Rel E (graph hZF rowEntryFormula (rowParameters hZF hAC x i)
    (checkImage hZF hAC I) (InternalManuscriptDecisions.forcing hZF hAC I).carrier) c p ↔ _
  rw [rel_graph hZF, realize_rowEntryFormula]
  change (E c (checkImage hZF hAC I) ∧
    E p (InternalManuscriptDecisions.forcing hZF hAC I).carrier ∧
      RowEntry E (kappa hZF hAC) (empty hZF) (InternalBitNames.one hZF) x i c p) ↔ _
  constructor
  · rintro ⟨_, hp, ξ, hξ, hc, hb⟩
    exact ⟨hp, ξ, hξ, ((InternalCheckNames.isCheck_iff_eq hZF _ _ _).mp hc).symm,
      (assignedCoordinate_iff hZF _ _ _ _ _).mp hb⟩
  · rintro ⟨hp, ξ, hξ, hc, hb⟩
    exact ⟨(mem_checkImage hZF hAC I c).mpr ⟨ξ, hξ, hc⟩, hp,
      ξ, hξ, (InternalCheckNames.isCheck_iff_eq hZF _ _ _).mpr hc.symm,
      (assignedCoordinate_iff hZF _ _ _ _ _).mpr hb⟩

theorem rowName_isRowCode (hZF : ZFModel E) (hAC : Choice E) (I x i : M) :
    IsRowCode E (InternalManuscriptDecisions.forcing hZF hAC I).carrier
      (kappa hZF hAC) (empty hZF) (InternalBitNames.one hZF) x i
      (rowName hZF hAC I x i).val := by
  intro z
  constructor
  · intro hz
    obtain ⟨c, _, p, hp, hzc⟩ := (graph_relation hZF rowEntryFormula
      (rowParameters hZF hAC x i) (checkImage hZF hAC I)
      (InternalManuscriptDecisions.forcing hZF hAC I).carrier) z hz
    have hrel : Rel E (rowName hZF hAC I x i).val c p := ⟨z, hzc, hz⟩
    obtain ⟨_, ξ, hξ, hc, hb⟩ := (rel_rowName hZF hAC I x i c p).mp hrel
    exact ⟨c, p, hzc, hp, ξ, hξ,
      (InternalCheckNames.isCheck_iff_eq hZF _ _ _).mpr hc.symm,
      (assignedCoordinate_iff hZF _ _ _ _ _).mpr hb⟩
  · rintro ⟨c, p, hzc, hp, ξ, hξ, hc, hb⟩
    have hrel := (rel_rowName hZF hAC I x i c p).mpr
      ⟨hp, ξ, hξ, ((InternalCheckNames.isCheck_iff_eq hZF _ _ _).mp hc).symm,
        (assignedCoordinate_iff hZF _ _ _ _ _).mp hb⟩
    have hz' := (rel_iff_mem_orderedPair hZF _ c p).mp hrel
    exact ((isOrderedPair_iff hZF z c p).mp hzc).symm ▸ hz'

theorem rowCode_iff_eq (hZF : ZFModel E) (hAC : Choice E) (I x i ρ : M) :
    IsRowCode E (InternalManuscriptDecisions.forcing hZF hAC I).carrier
      (kappa hZF hAC) (empty hZF) (InternalBitNames.one hZF) x i ρ ↔
      ρ = (rowName hZF hAC I x i).val :=
  ⟨fun h => rowCode_unique hZF h (rowName_isRowCode hZF hAC I x i),
    fun h => h.symm ▸ rowName_isRowCode hZF hAC I x i⟩

/-- The row assignment on κ has an exact fixed first-order graph. -/
noncomputable def rowDefinable (hZF : ZFModel E) (hAC : Choice E) (I x : M) :
    DefinableNames Subtype.val
      (fun i : Domain E (kappa hZF hAC) => rowName hZF hAC I x i.val) where
  arity := 5
  graph := rowCodeAt 1 2 0 3 4 5 6
  params := extend x (extend (kappa hZF hAC)
    (extend (InternalManuscriptDecisions.forcing hZF hAC I).carrier
      (extend (empty hZF) (extend (InternalBitNames.one hZF) Fin.elim0))))
  graph_iff := by
    intro i ρ
    exact (realize_rowCodeAt E 1 2 0 3 4 5 6 _).trans
      (rowCode_iff_eq hZF hAC I x i.val ρ)

/-- The row as an element of the existing full-name quotient. -/
noncomputable def row (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x i : M) : Carrier (atomic hZF hAC I) G hG.filter :=
  nameClass (atomic hZF hAC I) G hG.filter (rowName hZF hAC I x i)

def GenericBit (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I)) (x i ξ : M) (b : Bool) : Prop :=
  ∃ p ∈ G, Rel E p.val (InternalTripleForcing.triple hZF x i ξ)
    (InternalBitNames.codeBool hZF b)

/-- Exact membership, for every object of the full quotient. -/
theorem member_row (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x i : M) (z : Carrier (atomic hZF hAC I) G hG.filter) :
    relation (atomic hZF hAC I) G hG.filter z (row hZF hAC I G hG x i) ↔
      ∃ ξ : M, E ξ (kappa hZF hAC) ∧ z = embedding hZF hAC I G hG ξ ∧
        GenericBit hZF hAC I G x i ξ true := by
  obtain ⟨a, rfl⟩ := nameClass_surjective (atomic hZF hAC I) G hG.filter z
  refine (InternalNameInterpretation.generic_occurrence hZF
    (InternalManuscriptDecisions.forcing hZF hAC I) (orderGraph hZF hAC I)
    (order_representation hZF hAC I) G hG a (rowName hZF hAC I x i)).trans ?_
  constructor
  · rintro ⟨c, p, hcp, hpG, hac⟩
    obtain ⟨_, ξ, hξ, hc, hb⟩ := (rel_rowName hZF hAC I x i c.val p.val).mp hcp
    have hc' : checkName hZF hAC I ξ = c := Subtype.ext hc
    refine ⟨ξ, hξ, ?_, p, hpG, hb⟩
    exact hac.trans (congrArg (nameClass (atomic hZF hAC I) G hG.filter) hc'.symm)
  · rintro ⟨ξ, hξ, haξ, p, hpG, hp⟩
    exact ⟨checkName hZF hAC I ξ, p,
      (rel_rowName hZF hAC I x i _ p.val).mpr ⟨p.property, ξ, hξ, rfl, hp⟩,
      hpG, haξ⟩

theorem checked_member_row (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x i ξ : M) :
    relation (atomic hZF hAC I) G hG.filter
      (embedding hZF hAC I G hG ξ) (row hZF hAC I G hG x i) ↔
      E ξ (kappa hZF hAC) ∧ GenericBit hZF hAC I G x i ξ true := by
  rw [member_row]
  constructor
  · rintro ⟨η, hη, heq, hb⟩
    have hξη := embedding_injective hZF hAC I G hG heq
    exact hξη.symm ▸ ⟨hη, hb⟩
  · rintro ⟨hξ, hb⟩
    exact ⟨ξ, hξ, rfl, hb⟩

theorem row_subset_kappa (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x i : M) :
    Subset (relation (atomic hZF hAC I) G hG.filter) (row hZF hAC I G hG x i)
      (embedding hZF hAC I G hG (kappa hZF hAC)) := by
  intro z hz
  obtain ⟨ξ, hξ, rfl, _⟩ := (member_row hZF hAC I G hG x i z).mp hz
  exact (embedding_member hZF hAC I G hG ξ _).mpr hξ

theorem genericBit_functional (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    {x i ξ : M} {a b : Bool}
    (ha : GenericBit hZF hAC I G x i ξ a)
    (hb : GenericBit hZF hAC I G x i ξ b) : a = b :=
  InternalBitNames.codeBool_injective hZF
    (InternalGenericFunction.unionRel_functional hZF hG ha hb)

theorem genericBit_total (hZF : ZFModel E) (hAC : Choice E) {I : M}
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    {x i ξ : M} (hx : E x I) (hi : E i (kappa hZF hAC))
    (hξ : E ξ (kappa hZF hAC)) : ∃ b : Bool, GenericBit hZF hAC I G x i ξ b := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses hZF hAC
  obtain ⟨b, hb⟩ := InternalGenericFunction.unionRel_total hZF
    (InternalForcingCardinals.witnesses_successorClosed hZF hw)
    (show ∃ b : M, E b (InternalBitNames.booleans hZF) from
      ⟨InternalBitNames.zero hZF, InternalBitNames.codeBool_mem hZF false⟩)
    hG (InternalTripleForcing.triple hZF x i ξ)
    (InternalTripleForcing.triple_mem_coordinates hZF hx hi hξ)
  obtain ⟨v, hv⟩ := (InternalBitNames.mem_booleans_iff_codeBool hZF b).mp
    (InternalGenericFunction.unionRel_typed hZF hb).2
  refine ⟨v, ?_⟩
  unfold GenericBit
  rw [hv]
  exact hb

/-- The total Boolean generic function belongs to this very same generic filter. -/
noncomputable def genericBit (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x : Domain E I) (i ξ : Domain E (kappa hZF hAC)) : Bool :=
  Classical.choose (genericBit_total hZF hAC G hG x.property i.property ξ.property)

theorem genericBit_iff (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x : Domain E I) (i ξ : Domain E (kappa hZF hAC)) (b : Bool) :
    GenericBit hZF hAC I G x.val i.val ξ.val b ↔ genericBit hZF hAC I G hG x i ξ = b := by
  have hv : GenericBit hZF hAC I G x.val i.val ξ.val
      (genericBit hZF hAC I G hG x i ξ) :=
    Classical.choose_spec (genericBit_total hZF hAC G hG x.property i.property ξ.property)
  exact ⟨fun hb => genericBit_functional hZF hAC I G hG hv hb, fun hb => hb ▸ hv⟩

theorem member_row_iff_genericBit (hZF : ZFModel E) (hAC : Choice E) (I : M)
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (x : Domain E I) (i : Domain E (kappa hZF hAC))
    (z : Carrier (atomic hZF hAC I) G hG.filter) :
    relation (atomic hZF hAC I) G hG.filter z (row hZF hAC I G hG x.val i.val) ↔
      ∃ ξ : Domain E (kappa hZF hAC), z = embedding hZF hAC I G hG ξ.val ∧
        genericBit hZF hAC I G hG x i ξ = true := by
  rw [member_row]
  constructor
  · rintro ⟨ξ, hξ, hz, hb⟩
    exact ⟨⟨ξ, hξ⟩, hz, (genericBit_iff hZF hAC I G hG x i ⟨ξ, hξ⟩ true).mp hb⟩
  · rintro ⟨ξ, hz, hb⟩
    exact ⟨ξ.val, ξ.property, hz, (genericBit_iff hZF hAC I G hG x i ξ true).mpr hb⟩

/-- Genericity meets the actual internally coded dense disagreement test. -/
theorem generic_rows_disagree (hZF : ZFModel E) (hAC : Choice E) {I : M}
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    {x i y j : M} (hx : E x I) (hi : E i (kappa hZF hAC))
    (hy : E y I) (hj : E j (kappa hZF hAC)) (hne : ¬ (x = y ∧ i = j)) :
    ∃ ξ : M, E ξ (kappa hZF hAC) ∧
      ((GenericBit hZF hAC I G x i ξ false ∧ GenericBit hZF hAC I G y j ξ true) ∨
        (GenericBit hZF hAC I G x i ξ true ∧ GenericBit hZF hAC I G y j ξ false)) := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses hZF hAC
  let params : Fin 7 → M := extend x (extend i (extend y (extend j
    (extend (kappa hZF hAC) (extend (InternalBitNames.zero hZF)
      (extend (InternalBitNames.one hZF) Fin.elim0))))))
  obtain ⟨p, hpG, ξ, hξ, hbits⟩ := hG.meets_definable hZF disagreementFormula params
    (fun p : Condition hZF hAC I => Disagrees hZF (kappa hZF hAC) p.val x i y j)
    (fun p => (realize_disagreementFormula hZF (kappa hZF hAC) p.val x i y j).symm)
    (disagreement_dense hZF (kappa_isCardinal hZF hAC)
      (InternalForcingCardinals.witnesses_successorClosed hZF hw) hx hi hy hj hne)
  refine ⟨ξ, hξ, ?_⟩
  rcases hbits with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact Or.inl ⟨⟨p, hpG, h0⟩, ⟨p, hpG, h1⟩⟩
  · exact Or.inr ⟨⟨p, hpG, h1⟩, ⟨p, hpG, h0⟩⟩

theorem row_ne_of_keys_ne (hZF : ZFModel E) (hAC : Choice E) {I : M}
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    {x i y j : M} (hx : E x I) (hi : E i (kappa hZF hAC))
    (hy : E y I) (hj : E j (kappa hZF hAC)) (hne : ¬ (x = y ∧ i = j)) :
    row hZF hAC I G hG x i ≠ row hZF hAC I G hG y j := by
  intro heq
  obtain ⟨ξ, hξ, hbits⟩ := generic_rows_disagree hZF hAC G hG hx hi hy hj hne
  rcases hbits with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · have hyξ := (checked_member_row hZF hAC I G hG y j ξ).mpr ⟨hξ, h1⟩
    have hxξ := (checked_member_row hZF hAC I G hG x i ξ).mp (heq.symm ▸ hyξ)
    have hfalse := genericBit_functional hZF hAC I G hG h0 hxξ.2
    exact Bool.false_ne_true hfalse
  · have hxξ := (checked_member_row hZF hAC I G hG x i ξ).mpr ⟨hξ, h1⟩
    have hyξ := (checked_member_row hZF hAC I G hG y j ξ).mp (heq ▸ hxξ)
    have hfalse := genericBit_functional hZF hAC I G hG h0 hyξ.2
    exact Bool.false_ne_true hfalse

theorem row_eq_iff (hZF : ZFModel E) (hAC : Choice E) {I : M}
    (G : Set (Condition hZF hAC I))
    (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    {x i y j : M} (hx : E x I) (hi : E i (kappa hZF hAC))
    (hy : E y I) (hj : E j (kappa hZF hAC)) :
    row hZF hAC I G hG x i = row hZF hAC I G hG y j ↔ x = y ∧ i = j := by
  classical
  constructor
  · intro heq
    by_contra hne
    exact row_ne_of_keys_ne hZF hAC G hG hx hi hy hj hne heq
  · rintro ⟨rfl, rfl⟩
    rfl

end Boffa.InternalGenericRows
