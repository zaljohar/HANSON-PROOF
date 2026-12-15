import Boffa.InternalNameRelations
import Boffa.InternalSetNames

/-!
# Exact first-order formulas for the set-name atomic clauses

The conditions, order, and ternary candidate relation are actual ground
sets. All quantifiers range over the same membership structure. The clause
formulas do not assume a forcing relation or an ambient well-founded name
universe. Their algebraic counterparts are linked explicitly below.
-/

namespace Boffa.InternalSetNameForcingFormulas

open MembershipLanguage InternalSets InternalFunctionFormulas InternalNameRelations

universe u v
variable {M : Type u} {E : M → M → Prop}

/-- Raw dense-child membership, allowing any supplied ternary predicate Q. -/
def RawMemberOf (E : M → M → Prop) (P r : M) (Q : M → M → M → Prop)
    (p a b : M) : Prop :=
  ∀ q : M, E q P → Rel E r q p → ∃ t : M, E t P ∧ Rel E r t q ∧
    ∃ c : M, ∃ s : M, E s P ∧ Rel E b c s ∧ Rel E r t s ∧ Q t a c

/-- Raw forced inclusion. -/
def RawSubsetOf (E : M → M → Prop) (P r : M) (Q : M → M → M → Prop)
    (p a b : M) : Prop :=
  ∀ c s : M, E s P → Rel E a c s → ∀ q : M,
    E q P → Rel E r q p → Rel E r q s → RawMemberOf E P r Q q c b

/-- Raw equality is mutual forced inclusion. -/
def RawEqualityOf (E : M → M → Prop) (P r : M) (Q : M → M → M → Prop)
    (p a b : M) : Prop :=
  RawSubsetOf E P r Q p a b ∧ RawSubsetOf E P r Q p b a

def rawMember (E : M → M → Prop) (P r R p a b : M) : Prop :=
  RawMemberOf E P r (TripleRel E R) p a b

def rawSubset (E : M → M → Prop) (P r R p a b : M) : Prop :=
  RawSubsetOf E P r (TripleRel E R) p a b

def rawEquality (E : M → M → Prop) (P r R p a b : M) : Prop :=
  RawEqualityOf E P r (TripleRel E R) p a b

/-- The candidate is an actual correctly typed ternary ground relation. -/
def IsPostfixed (E : M → M → Prop) (P D r R : M) : Prop :=
  IsTripleRelation E R P D D ∧
    ∀ p a b : M, E p P → E a D → E b D →
      TripleRel E R p a b → rawEquality E P r R p a b

def sixVars {n : ℕ} (a b c d e f : Fin n) : Fin 6 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (fun _ => f)))))

/-- Slots `[p,a,b,P,r,R]`. -/
def memberFormula : Formula 6 :=
  .all ((Formula.member 0 4).implies ((relAt 5 0 1).implies
    ((Formula.member 0 5).and ((relAt 6 0 1).and
      (((Formula.member 0 7).and ((relAt 6 1 0).and
        ((relAt 8 2 0).and (tripleAt 9 2 5 1)))).exists_).exists_)).exists_))

@[simp] theorem realize_memberFormula (E : M → M → Prop) (env : Fin 6 → M) :
    Realize E memberFormula env ↔
      rawMember E (env 3) (env 4) (env 5) (env 0) (env 1) (env 2) := by
  simp only [memberFormula, Realize, realize_exists, realize_and,
    realize_relAt, realize_tripleAt, rawMember, RawMemberOf]
  rfl

def memberAt {n : ℕ} (p a b P r R : Fin n) : Formula n :=
  memberFormula.rename (sixVars p a b P r R)

@[simp] theorem realize_memberAt (E : M → M → Prop) {n : ℕ}
    (p a b P r R : Fin n) (env : Fin n → M) :
    Realize E (memberAt p a b P r R) env ↔
      rawMember E (env P) (env r) (env R) (env p) (env a) (env b) := by
  simp only [memberAt, realize_rename, realize_memberFormula]
  rfl

/-- Slots `[p,a,b,P,r,R]`. -/
def subsetFormula : Formula 6 :=
  .all (.all ((Formula.member 0 5).implies ((relAt 3 1 0).implies
    (.all ((Formula.member 0 6).implies ((relAt 7 0 3).implies
      ((relAt 7 0 1).implies (memberAt 0 2 5 6 7 8))))))))

@[simp] theorem realize_subsetFormula (E : M → M → Prop) (env : Fin 6 → M) :
    Realize E subsetFormula env ↔
      rawSubset E (env 3) (env 4) (env 5) (env 0) (env 1) (env 2) := by
  simp only [subsetFormula, Realize, realize_relAt, realize_memberAt,
    rawSubset, RawSubsetOf, rawMember]
  rfl

def subsetAt {n : ℕ} (p a b P r R : Fin n) : Formula n :=
  subsetFormula.rename (sixVars p a b P r R)

@[simp] theorem realize_subsetAt (E : M → M → Prop) {n : ℕ}
    (p a b P r R : Fin n) (env : Fin n → M) :
    Realize E (subsetAt p a b P r R) env ↔
      rawSubset E (env P) (env r) (env R) (env p) (env a) (env b) := by
  simp only [subsetAt, realize_rename, realize_subsetFormula]
  rfl

/-- Slots `[p,a,b,P,r,R]`. -/
def equalityFormula : Formula 6 :=
  subsetFormula.and (subsetAt 0 2 1 3 4 5)

@[simp] theorem realize_equalityFormula (E : M → M → Prop) (env : Fin 6 → M) :
    Realize E equalityFormula env ↔
      rawEquality E (env 3) (env 4) (env 5) (env 0) (env 1) (env 2) := by
  simp only [equalityFormula, realize_and, realize_subsetFormula,
    realize_subsetAt, rawEquality, RawEqualityOf, rawSubset]

def equalityAt {n : ℕ} (p a b P r R : Fin n) : Formula n :=
  equalityFormula.rename (sixVars p a b P r R)

@[simp] theorem realize_equalityAt (E : M → M → Prop) {n : ℕ}
    (p a b P r R : Fin n) (env : Fin n → M) :
    Realize E (equalityAt p a b P r R) env ↔
      rawEquality E (env P) (env r) (env R) (env p) (env a) (env b) := by
  simp only [equalityAt, realize_rename, realize_equalityFormula]
  rfl

/-- Slots `[R,P,D,r]`. -/
def postfixedFormula : Formula 4 :=
  (tripleRelationAt 0 1 2 2).and
    (.all (.all (.all ((Formula.member 2 4).implies
      ((Formula.member 1 5).implies ((Formula.member 0 5).implies
        ((tripleAt 3 2 1 0).implies (equalityAt 2 1 0 4 6 3))))))))

@[simp] theorem realize_postfixedFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E postfixedFormula env ↔
      IsPostfixed E (env 1) (env 2) (env 3) (env 0) := by
  simp only [postfixedFormula, realize_and, Realize, realize_tripleRelationAt,
    realize_tripleAt, realize_equalityAt, IsPostfixed]
  rfl

def fourVars {n : ℕ} (a b c d : Fin n) : Fin 4 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

def postfixedAt {n : ℕ} (R P D r : Fin n) : Formula n :=
  postfixedFormula.rename (fourVars R P D r)

@[simp] theorem realize_postfixedAt (E : M → M → Prop) {n : ℕ}
    (R P D r : Fin n) (env : Fin n → M) :
    Realize E (postfixedAt R P D r) env ↔
      IsPostfixed E (env P) (env D) (env r) (env R) := by
  simp only [postfixedAt, realize_rename, realize_postfixedFormula]
  rfl

/-- Monotonicity in an arbitrary raw recursive relation. -/
theorem rawMemberOf_mono {P r p a b : M} {Q T : M → M → M → Prop}
    (hQT : ∀ p a b, Q p a b → T p a b)
    (h : RawMemberOf E P r Q p a b) : RawMemberOf E P r T p a b := by
  intro q hq hqp
  obtain ⟨t, ht, htq, c, s, hs, hcs, hts, hac⟩ := h q hq hqp
  exact ⟨t, ht, htq, c, s, hs, hcs, hts, hQT t a c hac⟩

theorem rawSubsetOf_mono {P r p a b : M} {Q T : M → M → M → Prop}
    (hQT : ∀ p a b, Q p a b → T p a b)
    (h : RawSubsetOf E P r Q p a b) : RawSubsetOf E P r T p a b := by
  intro c s hs hcs q hq hqp hqs
  exact rawMemberOf_mono hQT (h c s hs hcs q hq hqp hqs)

theorem rawEqualityOf_mono {P r p a b : M} {Q T : M → M → M → Prop}
    (hQT : ∀ p a b, Q p a b → T p a b)
    (h : RawEqualityOf E P r Q p a b) : RawEqualityOf E P r T p a b :=
  ⟨rawSubsetOf_mono hQT h.1, rawSubsetOf_mono hQT h.2⟩

/-- A relation comparison is needed only on the actual closed family. -/
theorem rawMemberOf_mono_on (hZF : ZFModel E) {P D r : M}
    (hD : InternalSetNames.ClosedNames E P D) {Q T : M → M → M → Prop}
    (hQT : ∀ p a b, E p P → E a D → E b D → Q p a b → T p a b)
    {p a b : M} (ha : E a D) (hb : E b D)
    (h : RawMemberOf E P r Q p a b) : RawMemberOf E P r T p a b := by
  intro q hq hqp
  obtain ⟨t, ht, htq, c, s, hs, hcs, hts, hac⟩ := h q hq hqp
  have hc := (InternalSetNames.child_mem_closed hZF hD hb hcs).1
  exact ⟨t, ht, htq, c, s, hs, hcs, hts, hQT t a c ht ha hc hac⟩

theorem rawSubsetOf_mono_on (hZF : ZFModel E) {P D r : M}
    (hD : InternalSetNames.ClosedNames E P D) {Q T : M → M → M → Prop}
    (hQT : ∀ p a b, E p P → E a D → E b D → Q p a b → T p a b)
    {p a b : M} (ha : E a D) (hb : E b D)
    (h : RawSubsetOf E P r Q p a b) : RawSubsetOf E P r T p a b := by
  intro c s hs hcs q hq hqp hqs
  have hc := (InternalSetNames.child_mem_closed hZF hD ha hcs).1
  exact rawMemberOf_mono_on hZF hD hQT hc hb (h c s hs hcs q hq hqp hqs)

theorem rawEqualityOf_mono_on (hZF : ZFModel E) {P D r : M}
    (hD : InternalSetNames.ClosedNames E P D) {Q T : M → M → M → Prop}
    (hQT : ∀ p a b, E p P → E a D → E b D → Q p a b → T p a b)
    {p a b : M} (ha : E a D) (hb : E b D)
    (h : RawEqualityOf E P r Q p a b) : RawEqualityOf E P r T p a b :=
  ⟨rawSubsetOf_mono_on hZF hD hQT ha hb h.1,
    rawSubsetOf_mono_on hZF hD hQT hb ha h.2⟩

theorem rawMemberOf_congr_on (hZF : ZFModel E) {P D r : M}
    (hD : InternalSetNames.ClosedNames E P D) {Q T : M → M → M → Prop}
    (hQT : ∀ p a b, E p P → E a D → E b D → (Q p a b ↔ T p a b))
    {p a b : M} (ha : E a D) (hb : E b D) :
    RawMemberOf E P r Q p a b ↔ RawMemberOf E P r T p a b :=
  ⟨rawMemberOf_mono_on hZF hD (fun p a b hp ha hb => (hQT p a b hp ha hb).mp) ha hb,
    rawMemberOf_mono_on hZF hD (fun p a b hp ha hb => (hQT p a b hp ha hb).mpr) ha hb⟩

theorem rawSubsetOf_congr_on (hZF : ZFModel E) {P D r : M}
    (hD : InternalSetNames.ClosedNames E P D) {Q T : M → M → M → Prop}
    (hQT : ∀ p a b, E p P → E a D → E b D → (Q p a b ↔ T p a b))
    {p a b : M} (ha : E a D) (hb : E b D) :
    RawSubsetOf E P r Q p a b ↔ RawSubsetOf E P r T p a b :=
  ⟨rawSubsetOf_mono_on hZF hD (fun p a b hp ha hb => (hQT p a b hp ha hb).mp) ha hb,
    rawSubsetOf_mono_on hZF hD (fun p a b hp ha hb => (hQT p a b hp ha hb).mpr) ha hb⟩

theorem rawEqualityOf_congr_on (hZF : ZFModel E) {P D r : M}
    (hD : InternalSetNames.ClosedNames E P D) {Q T : M → M → M → Prop}
    (hQT : ∀ p a b, E p P → E a D → E b D → (Q p a b ↔ T p a b))
    {p a b : M} (ha : E a D) (hb : E b D) :
    RawEqualityOf E P r Q p a b ↔ RawEqualityOf E P r T p a b :=
  ⟨rawEqualityOf_mono_on hZF hD (fun p a b hp ha hb => (hQT p a b hp ha hb).mp) ha hb,
    rawEqualityOf_mono_on hZF hD (fun p a b hp ha hb => (hQT p a b hp ha hb).mpr) ha hb⟩

end Boffa.InternalSetNameForcingFormulas
