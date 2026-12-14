import Boffa.InternalCheckTransport
import Boffa.InternalCardinalProducts

/-!
# Definable pair and ordered-pair operations on actual ground names

The raw codes are actual ground products, and their defining formulas have
unique outputs. Their generic classes are the ordinary unordered and
Kuratowski ordered pairs in the full quotient. These operations support
Replacement of families of mixed check-name and generic-name pairs.
-/

namespace Boffa.InternalNameOperations

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalSetNames InternalSetNameQuotient InternalSetNameForcing
  GroundPoset GenericQuotient InternalCardinalProducts

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable def pairCode (hZF : ZFModel E) (P a b : M) : M :=
  product hZF (pair hZF a b) P

def IsPairCode (E : M → M → Prop) (P a b z : M) : Prop :=
  ∃ A : M, IsPair E A a b ∧ IsProduct E z A P

def pairAt {n : ℕ} (z a b : Fin n) : Formula n :=
  pairFormula.rename (ternaryVars z a b)

@[simp] theorem realize_pairAt (E : M → M → Prop) {n : ℕ}
    (z a b : Fin n) (env : Fin n → M) :
    Realize E (pairAt z a b) env ↔ IsPair E (env z) (env a) (env b) := by
  simp only [pairAt, realize_rename, realize_pairFormula]
  rfl

/-- Slots `[z,a,b,P]`. -/
def pairCodeFormula : Formula 4 :=
  ((pairAt 0 2 3).and (productAt 1 0 4)).exists_

@[simp] theorem realize_pairCodeFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E pairCodeFormula env ↔ IsPairCode E (env 3) (env 1) (env 2) (env 0) := by
  simp only [pairCodeFormula, realize_exists, realize_and, realize_pairAt,
    realize_productAt, IsPairCode]
  rfl

def fourVars {n : ℕ} (a b c d : Fin n) : Fin 4 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

def pairCodeAt {n : ℕ} (z a b P : Fin n) : Formula n :=
  pairCodeFormula.rename (fourVars z a b P)

@[simp] theorem realize_pairCodeAt (E : M → M → Prop) {n : ℕ}
    (z a b P : Fin n) (env : Fin n → M) :
    Realize E (pairCodeAt z a b P) env ↔ IsPairCode E (env P) (env a) (env b) (env z) := by
  simp only [pairCodeAt, realize_rename, realize_pairCodeFormula]
  rfl

theorem isPairCode_iff_eq (hZF : ZFModel E) (P a b z : M) :
    IsPairCode E P a b z ↔ z = pairCode hZF P a b := by
  constructor
  · rintro ⟨A, hA, hz⟩
    have hA' := (isPair_iff hZF A a b).mp hA
    subst A
    exact (isProduct_iff_eq hZF z _ P).mp hz
  · intro hz
    refine ⟨pair hZF a b, isPair_pair hZF a b, ?_⟩
    exact (isProduct_iff_eq hZF z _ P).mpr hz

noncomputable def orderedPairCode (hZF : ZFModel E) (P a b : M) : M :=
  pairCode hZF P (pairCode hZF P a a) (pairCode hZF P a b)

def IsOrderedPairCode (E : M → M → Prop) (P a b z : M) : Prop :=
  ∃ s d : M, IsPairCode E P a a s ∧ IsPairCode E P a b d ∧ IsPairCode E P s d z

/-- Slots `[z,a,b,P]`. -/
def orderedPairCodeFormula : Formula 4 :=
  ((pairCodeAt 1 3 3 5).and
    ((pairCodeAt 0 3 4 5).and (pairCodeAt 2 1 0 5))).exists_.exists_

@[simp] theorem realize_orderedPairCodeFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E orderedPairCodeFormula env ↔
      IsOrderedPairCode E (env 3) (env 1) (env 2) (env 0) := by
  simp only [orderedPairCodeFormula, realize_exists, realize_and,
    realize_pairCodeAt, IsOrderedPairCode]
  rfl

def orderedPairCodeAt {n : ℕ} (z a b P : Fin n) : Formula n :=
  orderedPairCodeFormula.rename (fourVars z a b P)

@[simp] theorem realize_orderedPairCodeAt (E : M → M → Prop) {n : ℕ}
    (z a b P : Fin n) (env : Fin n → M) :
    Realize E (orderedPairCodeAt z a b P) env ↔
      IsOrderedPairCode E (env P) (env a) (env b) (env z) := by
  simp only [orderedPairCodeAt, realize_rename, realize_orderedPairCodeFormula]
  rfl

theorem isOrderedPairCode_iff_eq (hZF : ZFModel E) (P a b z : M) :
    IsOrderedPairCode E P a b z ↔ z = orderedPairCode hZF P a b := by
  constructor
  · rintro ⟨s, d, hs, hd, hz⟩
    have hs' := (isPairCode_iff_eq hZF P a a s).mp hs
    have hd' := (isPairCode_iff_eq hZF P a b d).mp hd
    subst s
    subst d
    exact (isPairCode_iff_eq hZF _ _ _ _).mp hz
  · intro hz
    exact ⟨pairCode hZF P a a, pairCode hZF P a b,
      (isPairCode_iff_eq hZF _ _ _ _).mpr rfl,
      (isPairCode_iff_eq hZF _ _ _ _).mpr rfl,
      (isPairCode_iff_eq hZF _ _ _ _).mpr hz⟩

noncomputable def orderedPairName (hZF : ZFModel E) (P : M) (a b : Name E P) : Name E P :=
  pairName hZF P (pairName hZF P a a) (pairName hZF P a b)

theorem orderedPairName_val (hZF : ZFModel E) (P : M) (a b : Name E P) :
    (orderedPairName hZF P a b).val = orderedPairCode hZF P a.val b.val := rfl

/-- Pair-name interpretation covers every element of the full quotient. -/
theorem class_pairName (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G) (a b : Name E S.carrier) :
    nameClass (atomic hZF S r horder) G hG.filter (pairName hZF S.carrier a b) =
      pair (InternalSetNameZF.zfModel hZF S r horder t htop G hG)
        (nameClass (atomic hZF S r horder) G hG.filter a)
        (nameClass (atomic hZF S r horder) G hG.filter b) := by
  let F := atomic hZF S r horder
  let hQ := InternalSetNameZF.zfModel hZF S r horder t htop G hG
  apply (isPair_iff hQ _ _ _).mp
  intro x
  obtain ⟨x, rfl⟩ := nameClass_surjective F G hG.filter x
  rw [InternalNameInterpretation.generic_occurrence hZF S r horder G hG]
  constructor
  · rintro ⟨c, p, hcp, _, hxc⟩
    rcases (pairName_occurrence hZF S a b c p).mp hcp with rfl | rfl
    · exact Or.inl hxc
    · exact Or.inr hxc
  · intro hx
    obtain ⟨p, hpG⟩ := hG.filter.nonempty
    rcases hx with hxa | hxb
    · exact ⟨a, p, (pairName_occurrence hZF S a b a p).mpr (Or.inl rfl), hpG, hxa⟩
    · exact ⟨b, p, (pairName_occurrence hZF S a b b p).mpr (Or.inr rfl), hpG, hxb⟩

/-- The mixed ordered-pair name becomes the actual Kuratowski pair in Q. -/
theorem class_orderedPairName (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
    (G : Set (Condition S)) (hG : Generic S G) (a b : Name E S.carrier) :
    nameClass (atomic hZF S r horder) G hG.filter (orderedPairName hZF S.carrier a b) =
      orderedPair (InternalSetNameZF.zfModel hZF S r horder t htop G hG)
        (nameClass (atomic hZF S r horder) G hG.filter a)
        (nameClass (atomic hZF S r horder) G hG.filter b) := by
  unfold orderedPairName
  rw [class_pairName hZF S r horder t htop G hG,
    class_pairName hZF S r horder t htop G hG,
    class_pairName hZF S r horder t htop G hG]
  rfl

end Boffa.InternalNameOperations
