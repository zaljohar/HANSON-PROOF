import Boffa.InternalRawForcing

/-!
# Definable atomic forcing for the full ground set-name carrier

Equality is witnessed by an actual postfixed relation in an actual closed
name family. Its fixed first-order definition permits Separation to restrict
it to any such family. The standard equality-clause operator applied to
that actual restriction is again postfixed, which proves the recursive
equation. No external well-founded recursion is used.

Actual diagonal and composite relations prove reflexivity and transitivity.
The remaining atomic laws then follow from the standard forcing clauses.
The ground condition order is supplied as an actual relation representing
the given ground poset's order; no atomic forcing law is assumed.
-/

namespace Boffa.InternalSetNameForcing

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalNameRelations InternalSetNameForcingFormulas

universe u
variable {M : Type u} {E : M → M → Prop}

def Eqv (E : M → M → Prop) (P r p a b : M) : Prop :=
  ∃ D R : M, ClosedNames E P D ∧ E a D ∧ E b D ∧
    IsPostfixed E P D r R ∧ TripleRel E R p a b

/-- Slots `[p,a,b,P,r]`. -/
def eqvFormula : Formula 5 :=
  ((closedNamesAt 5 1).and ((Formula.member 3 1).and ((Formula.member 4 1).and
    ((postfixedAt 0 5 1 6).and (tripleAt 0 2 3 4))))).exists_.exists_

@[simp] theorem realize_eqvFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E eqvFormula env ↔ Eqv E (env 3) (env 4) (env 0) (env 1) (env 2) := by
  simp only [eqvFormula, realize_exists, realize_and, realize_closedNamesAt,
    realize_postfixedAt, realize_tripleAt, Realize, Eqv]
  rfl

def fiveVars {n : ℕ} (a b c d e : Fin n) : Fin 5 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e))))

def eqvAt {n : ℕ} (p a b P r : Fin n) : Formula n :=
  eqvFormula.rename (fiveVars p a b P r)

@[simp] theorem realize_eqvAt (E : M → M → Prop) {n : ℕ}
    (p a b P r : Fin n) (env : Fin n → M) :
    Realize E (eqvAt p a b P r) env ↔
      Eqv E (env P) (env r) (env p) (env a) (env b) := by
  simp only [eqvAt, realize_rename, realize_eqvFormula]
  rfl

theorem eqv_typed (hZF : ZFModel E) {P r p a b : M}
    (h : Eqv E P r p a b) : E p P ∧ IsName E P a ∧ IsName E P b := by
  obtain ⟨D, R, hD, ha, hb, hR, hab⟩ := h
  exact ⟨(triple_typed hZF hR.1 hab).1, ⟨D, ha, hD⟩, ⟨D, hb, hD⟩⟩

theorem eqv_of_postfixed (hZF : ZFModel E) {P D r R p a b : M}
    (hD : ClosedNames E P D) (hR : IsPostfixed E P D r R)
    (h : TripleRel E R p a b) : Eqv E P r p a b := by
  have ht := triple_typed hZF hR.1 h
  exact ⟨D, R, hD, ht.2.1, ht.2.2, hR, h⟩

/-- The union, expressed by existential witnesses, of all actual postfixed
relations is itself postfixed at every represented tuple. -/
theorem eqv_postfixed (hZF : ZFModel E) {P r p a b : M}
    (h : Eqv E P r p a b) : RawEqualityOf E P r (Eqv E P r) p a b := by
  obtain ⟨D, R, hD, ha, hb, hR, hab⟩ := h
  have hp := (triple_typed hZF hR.1 hab).1
  exact rawEqualityOf_mono (fun _ _ _ ht => eqv_of_postfixed hZF hD hR ht)
    (hR.2 p a b hp ha hb hab)

/-- The actual ground restriction of the definable equality class. -/
noncomputable def eqvGraph (hZF : ZFModel E) (P D r : M) : M :=
  tripleGraph hZF eqvFormula (params2 P r) P D D

theorem eqvGraph_typed (hZF : ZFModel E) (P D r : M) :
    IsTripleRelation E (eqvGraph hZF P D r) P D D :=
  tripleGraph_typed hZF _ _ _ _ _

theorem triple_eqvGraph (hZF : ZFModel E) (P D r p a b : M) :
    TripleRel E (eqvGraph hZF P D r) p a b ↔
      E p P ∧ E a D ∧ E b D ∧ Eqv E P r p a b := by
  rw [eqvGraph, triple_tripleGraph, realize_eqvFormula]
  rfl

theorem triple_eqvGraph_iff (hZF : ZFModel E) {P D r p a b : M}
    (hp : E p P) (ha : E a D) (hb : E b D) :
    TripleRel E (eqvGraph hZF P D r) p a b ↔ Eqv E P r p a b := by
  rw [triple_eqvGraph hZF]
  exact ⟨fun h => h.2.2.2, fun h => ⟨hp, ha, hb, h⟩⟩

theorem eqvGraph_postfixed (hZF : ZFModel E) {P D r : M}
    (hD : ClosedNames E P D) : IsPostfixed E P D r (eqvGraph hZF P D r) := by
  refine ⟨eqvGraph_typed hZF P D r, ?_⟩
  intro p a b hp ha hb hab
  have hglob := (triple_eqvGraph_iff hZF hp ha hb).mp hab
  apply (rawEqualityOf_congr_on hZF hD
    (fun p a b hp ha hb => (triple_eqvGraph_iff hZF hp ha hb).symm) ha hb).mp
  exact eqv_postfixed hZF hglob

/-- The equality clause applied to the actual restriction is again an
actual ground graph, with no assumed recursive existence principle. -/
noncomputable def clauseGraph (hZF : ZFModel E) (P D r : M) : M :=
  tripleGraph hZF equalityFormula
    (extend P (extend r (extend (eqvGraph hZF P D r) Fin.elim0))) P D D

theorem clauseGraph_typed (hZF : ZFModel E) (P D r : M) :
    IsTripleRelation E (clauseGraph hZF P D r) P D D :=
  tripleGraph_typed hZF _ _ _ _ _

theorem triple_clauseGraph (hZF : ZFModel E) (P D r p a b : M) :
    TripleRel E (clauseGraph hZF P D r) p a b ↔ E p P ∧ E a D ∧ E b D ∧
      rawEquality E P r (eqvGraph hZF P D r) p a b := by
  rw [clauseGraph, triple_tripleGraph, realize_equalityFormula]
  rfl

theorem clauseGraph_postfixed (hZF : ZFModel E) {P D r : M}
    (hD : ClosedNames E P D) : IsPostfixed E P D r (clauseGraph hZF P D r) := by
  have hQ := eqvGraph_postfixed hZF (r := r) hD
  refine ⟨clauseGraph_typed hZF P D r, ?_⟩
  intro p a b hp ha hb hab
  have hcl := ((triple_clauseGraph hZF P D r p a b).mp hab).2.2.2
  apply rawEqualityOf_mono (T := TripleRel E (clauseGraph hZF P D r)) ?_ hcl
  intro q x y hxy
  have ht := triple_typed hZF hQ.1 hxy
  exact (triple_clauseGraph hZF P D r q x y).mpr
    ⟨ht.1, ht.2.1, ht.2.2, hQ.2 q x y ht.1 ht.2.1 ht.2.2 hxy⟩

/-- The recursive equality equation is derived on every closed name
family by applying the clause graph as a new actual postfixed witness. -/
theorem eqv_iff_rawEquality_of_closed (hZF : ZFModel E) {P D r p a b : M}
    (hD : ClosedNames E P D) (hp : E p P) (ha : E a D) (hb : E b D) :
    Eqv E P r p a b ↔ RawEqualityOf E P r (Eqv E P r) p a b := by
  constructor
  · exact eqv_postfixed hZF
  · intro h
    have h' := (rawEqualityOf_congr_on hZF hD
      (fun p a b hp ha hb => (triple_eqvGraph_iff hZF hp ha hb).symm) ha hb).mp h
    exact eqv_of_postfixed hZF hD (clauseGraph_postfixed hZF hD)
      ((triple_clauseGraph hZF P D r p a b).mpr ⟨hp, ha, hb, h'⟩)

theorem exists_closed_pair (hZF : ZFModel E) {P a b : M}
    (ha : IsName E P a) (hb : IsName E P b) :
    ∃ D : M, ClosedNames E P D ∧ E a D ∧ E b D := by
  obtain ⟨A, haA, hA⟩ := ha
  obtain ⟨B, hbB, hB⟩ := hb
  exact ⟨binaryUnion hZF A B, closedNames_binaryUnion hZF hA hB,
    (mem_binaryUnion hZF a A B).mpr (Or.inl haA),
    (mem_binaryUnion hZF b A B).mpr (Or.inr hbB)⟩

theorem exists_closed_triple (hZF : ZFModel E) {P a b c : M}
    (ha : IsName E P a) (hb : IsName E P b) (hc : IsName E P c) :
    ∃ D : M, ClosedNames E P D ∧ E a D ∧ E b D ∧ E c D := by
  obtain ⟨A, hA, haA, hbA⟩ := exists_closed_pair hZF ha hb
  obtain ⟨B, hcB, hB⟩ := hc
  exact ⟨binaryUnion hZF A B, closedNames_binaryUnion hZF hA hB,
    (mem_binaryUnion hZF a A B).mpr (Or.inl haA),
    (mem_binaryUnion hZF b A B).mpr (Or.inl hbA),
    (mem_binaryUnion hZF c A B).mpr (Or.inr hcB)⟩

theorem eqv_iff_rawEquality (hZF : ZFModel E) {P r p a b : M}
    (hp : E p P) (ha : IsName E P a) (hb : IsName E P b) :
    Eqv E P r p a b ↔ RawEqualityOf E P r (Eqv E P r) p a b := by
  obtain ⟨D, hD, haD, hbD⟩ := exists_closed_pair hZF ha hb
  exact eqv_iff_rawEquality_of_closed hZF hD hp haD hbD

/-- Atomic membership is the usual dense-equal-child clause for the
constructed global equality relation. -/
def Member (E : M → M → Prop) (P r p a b : M) : Prop :=
  RawMemberOf E P r (Eqv E P r) p a b

/-- Slots `[p,a,b,P,r]`. -/
def memberFormula : Formula 5 :=
  .all ((Formula.member 0 4).implies ((relAt 5 0 1).implies
    ((Formula.member 0 5).and ((relAt 6 0 1).and
      (((Formula.member 0 7).and ((relAt 6 1 0).and
        ((relAt 8 2 0).and (eqvAt 2 5 1 7 8)))).exists_).exists_)).exists_))

@[simp] theorem realize_memberFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E memberFormula env ↔ Member E (env 3) (env 4) (env 0) (env 1) (env 2) := by
  simp only [memberFormula, Realize, realize_exists, realize_and, realize_relAt,
    realize_eqvAt, Member, RawMemberOf]
  rfl

def memberAt {n : ℕ} (p a b P r : Fin n) : Formula n :=
  memberFormula.rename (fiveVars p a b P r)

@[simp] theorem realize_memberAt (E : M → M → Prop) {n : ℕ}
    (p a b P r : Fin n) (env : Fin n → M) :
    Realize E (memberAt p a b P r) env ↔
      Member E (env P) (env r) (env p) (env a) (env b) := by
  simp only [memberAt, realize_rename, realize_memberFormula]
  rfl

end Boffa.InternalSetNameForcing
