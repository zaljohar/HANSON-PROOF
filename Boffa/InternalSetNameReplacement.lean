import Boffa.InternalCollection
import Boffa.InternalSetNameSeparation
import Boffa.InternalSetNameQuotient

/-!
# Collection and functional Replacement in the full-name generic quotient

Ground Collection bounds names witnessing stronger forcing conditions for
all pairs from one actual hereditary name family and the condition set.
A fixed definable dense test ensures that the bounded witnesses are met by
the given generic filter. The quotient's already proved Separation then
cuts out the exact functional image. No internal or global Choice is used.
-/

namespace Boffa.InternalSetNameReplacement

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalSetNames InternalSetNameForcing
  GroundPoset ForcingSemantics GenericQuotient ForcingTranslation

universe u
variable {M : Type u} {E : M → M → Prop}

def RawForces (E : M → M → Prop) (P r : M) {n : ℕ} (φ : Formula (n + 2))
    (env : Fin n → M) (p x y : M) : Prop :=
  Realize E (InternalSetNameRepresentation.language.translate φ)
    (valuation (InternalSetNameRepresentation.parameters P r) p (extend x (extend y env)))

def forceVariables {n m : ℕ} (p P r x y : Fin m) (vars : Fin n → Fin m) :
    Fin (2 + (n + 2) + 1) → Fin m :=
  Fin.cases p (Fin.addCases (Fin.cases P (fun _ => r)) (Fin.cases x (Fin.cases y vars)))

def forceAt {n m : ℕ} (φ : Formula (n + 2)) (p P r x y : Fin m)
    (vars : Fin n → Fin m) : Formula m :=
  (InternalSetNameRepresentation.language.translate φ).rename (forceVariables p P r x y vars)

theorem force_valuation {n m : ℕ} (p P r x y : Fin m) (vars : Fin n → Fin m)
    (env : Fin m → M) :
    (fun i => env (forceVariables p P r x y vars i)) =
      valuation (InternalSetNameRepresentation.parameters (env P) (env r)) (env p)
        (extend (env x) (extend (env y) (fun i => env (vars i)))) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [forceVariables, Fin.cases_succ, Fin.addCases_left]
        rfl
      · have hi : i = 0 := by omega
        subst i
        simp only [forceVariables, Fin.cases_succ, Fin.addCases_left]
        rfl
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [forceVariables, Fin.cases_succ, Fin.addCases_right]
        rfl
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [forceVariables, valuation, InternalSetNameRepresentation.parameters, params2, extend]
          rfl
        · simp [forceVariables, valuation, InternalSetNameRepresentation.parameters, params2, extend]

@[simp] theorem realize_forceAt (E : M → M → Prop) {n m : ℕ} (φ : Formula (n + 2))
    (p P r x y : Fin m) (vars : Fin n → Fin m) (env : Fin m → M) :
    Realize E (forceAt φ p P r x y vars) env ↔
      RawForces E (env P) (env r) φ (fun i => env (vars i)) (env p) (env x) (env y) := by
  simp only [forceAt, realize_rename, force_valuation, RawForces]

theorem rawForces_iff (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    {n : ℕ} (φ : Formula (n + 2)) (env : Fin n → Name E S.carrier)
    (p : Condition S) (x y : Name E S.carrier) :
    RawForces E S.carrier r φ (fun i => (env i).val) p.val x.val y.val ↔
      Forces (atomic hZF S r horder) p φ (extend x (extend y env)) := by
  simpa only [RawForces, map_extend] using
    InternalSetNameRepresentation.realize_forcing hZF S r horder p φ (extend x (extend y env))

/-- The input i encodes a name and a condition; the output is a name with
a stronger condition forcing the requested binary formula. -/
def Witness (E : M → M → Prop) (P r : M) {n : ℕ} (φ : Formula (n + 2))
    (env : Fin n → M) (i y : M) : Prop :=
  ∃ c p q : M, IsName E P y ∧ IsOrderedPair E i c p ∧ E q P ∧ Rel E r q p ∧
    RawForces E P r φ env q c y

/-- Slots `[i,y,P,r,params]`. -/
def witnessFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 4) :=
  ((nameAt 5 4).and ((orderedPairAt 3 2 1).and ((Formula.member 0 5).and
    ((relAt 6 0 1).and (forceAt φ 0 5 6 2 4
      (fun i => i.succ.succ.succ.succ.succ.succ.succ)))))).exists_.exists_.exists_

@[simp] theorem realize_witnessFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (env : Fin n → M) (i y P r : M) :
    Realize E (witnessFormula φ) (extend i (extend y (extend P (extend r env)))) ↔
      Witness E P r φ env i y := by
  simp only [witnessFormula, realize_exists, realize_and, realize_nameAt,
    realize_orderedPairAt, Realize, realize_relAt, realize_forceAt, Witness]
  rfl

theorem witness_iff (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    {n : ℕ} (φ : Formula (n + 2)) (env : Fin n → Name E S.carrier)
    (c : Name E S.carrier) (p : Condition S) (y : M) :
    Witness E S.carrier r φ (fun i => (env i).val) (orderedPair hZF c.val p.val) y ↔
      ∃ z : Name E S.carrier, z.val = y ∧ ∃ q : Condition S, q ≤ p ∧
        Forces (atomic hZF S r horder) q φ (extend c (extend z env)) := by
  constructor
  · rintro ⟨c', p', q, hy, hpair, hq, hqp, hφ⟩
    have heq := (isOrderedPair_iff hZF _ c' p').mp hpair
    obtain ⟨hc, hp⟩ := (orderedPair_eq_iff hZF c.val p.val c' p').mp heq
    subst c'
    subst p'
    let z : Name E S.carrier := ⟨y, hy⟩
    let q' : Condition S := ⟨q, hq⟩
    exact ⟨z, rfl, q', (horder q' p).mp hqp, (rawForces_iff hZF S r horder φ env q' c z).mp hφ⟩
  · rintro ⟨z, rfl, q, hqp, hφ⟩
    exact ⟨c.val, p.val, q.val, z.property, (isOrderedPair_iff hZF _ _ _).mpr rfl,
      q.property, (horder q p).mpr hqp, (rawForces_iff hZF S r horder φ env q c z).mpr hφ⟩

/-- One actual ground set bounds potential witnesses for every represented
name-condition pair. The stronger witnessing condition is not presumed to
belong to the chosen generic filter. -/
theorem exists_witness_bound (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    {n : ℕ} (φ : Formula (n + 2)) (env : Fin n → Name E S.carrier) (D : M) :
    ∃ B : M, ∀ c : Name E S.carrier, E c.val D → ∀ p : Condition S,
      (∃ q : Condition S, q ≤ p ∧ ∃ y : Name E S.carrier,
        Forces (atomic hZF S r horder) q φ (extend c (extend y env))) →
      ∃ y : Name E S.carrier, E y.val B ∧ ∃ q : Condition S, q ≤ p ∧
        Forces (atomic hZF S r horder) q φ (extend c (extend y env)) := by
  let params := extend S.carrier (extend r (fun i => (env i).val))
  obtain ⟨B, hB⟩ := InternalCollection.partial_collection hZF (witnessFormula φ)
    params (product hZF D S.carrier)
  refine ⟨B, ?_⟩
  intro c hc p hsome
  have hi : E (orderedPair hZF c.val p.val) (product hZF D S.carrier) :=
    (mem_product hZF _ D S.carrier).mpr ⟨c.val, hc, p.val, p.property, rfl⟩
  have hreal : ∃ y : M, Realize E (witnessFormula φ)
      (extend (orderedPair hZF c.val p.val) (extend y params)) := by
    obtain ⟨q, hqp, y, hφ⟩ := hsome
    exact ⟨y.val, (realize_witnessFormula E φ _ _ _ _ _).mpr
      ((witness_iff hZF S r horder φ env c p y.val).mpr ⟨y, rfl, q, hqp, hφ⟩)⟩
  obtain ⟨y, hyB, hy⟩ := hB _ hi hreal
  obtain ⟨z, hzy, q, hqp, hφ⟩ := (witness_iff hZF S r horder φ env c p y).mp
    ((realize_witnessFormula E φ _ _ _ _ _).mp hy)
  exact ⟨z, hzy ▸ hyB, q, hqp, hφ⟩

/-- No named witness can be forced below this condition. -/
def NoWitness (E : M → M → Prop) (P r : M) {n : ℕ} (φ : Formula (n + 2))
    (env : Fin n → M) (p c : M) : Prop :=
  ∀ q : M, E q P → Rel E r q p → ∀ y : M, IsName E P y →
    ¬ RawForces E P r φ env q c y

/-- A witness from the actual bound is forced at the current condition. -/
def BoundWitness (E : M → M → Prop) (P r : M) {n : ℕ} (φ : Formula (n + 2))
    (env : Fin n → M) (B p c : M) : Prop :=
  ∃ y : M, E y B ∧ IsName E P y ∧ RawForces E P r φ env p c y

/-- Slots `[p,c,B,P,r,params]`. -/
def noWitnessFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 5) :=
  .all ((Formula.member 0 4).implies ((relAt 5 0 1).implies
    (.all ((nameAt 5 0).implies
      (forceAt φ 1 5 6 3 0 (fun i => i.succ.succ.succ.succ.succ.succ.succ)).neg))))

def boundWitnessFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 5) :=
  ((Formula.member 0 3).and ((nameAt 4 0).and
    (forceAt φ 1 4 5 2 0 (fun i => i.succ.succ.succ.succ.succ.succ)))).exists_

def denseTestFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 5) :=
  (noWitnessFormula φ).or (boundWitnessFormula φ)

@[simp] theorem realize_noWitnessFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (env : Fin n → M) (p c B P r : M) :
    Realize E (noWitnessFormula φ) (extend p (extend c (extend B (extend P (extend r env))))) ↔
      NoWitness E P r φ env p c := by
  simp only [noWitnessFormula, Realize, realize_relAt, realize_nameAt,
    realize_neg, realize_forceAt, NoWitness]
  rfl

@[simp] theorem realize_boundWitnessFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (env : Fin n → M) (p c B P r : M) :
    Realize E (boundWitnessFormula φ) (extend p (extend c (extend B (extend P (extend r env))))) ↔
      BoundWitness E P r φ env B p c := by
  simp only [boundWitnessFormula, realize_exists, realize_and, Realize,
    realize_nameAt, realize_forceAt, BoundWitness]
  rfl

@[simp] theorem realize_denseTestFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (env : Fin n → M) (p c B P r : M) :
    Realize E (denseTestFormula φ) (extend p (extend c (extend B (extend P (extend r env))))) ↔
      NoWitness E P r φ env p c ∨ BoundWitness E P r φ env B p c := by
  simp only [denseTestFormula, realize_or, realize_noWitnessFormula, realize_boundWitnessFormula]

/-- The witness bound yields a genuine definable dense predicate. -/
theorem boundedWitness_dense (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    {n : ℕ} (φ : Formula (n + 2)) (env : Fin n → Name E S.carrier)
    (B : M) (c : Name E S.carrier)
    (hB : ∀ p : Condition S,
      (∃ q : Condition S, q ≤ p ∧ ∃ y : Name E S.carrier,
        Forces (atomic hZF S r horder) q φ (extend c (extend y env))) →
      ∃ y : Name E S.carrier, E y.val B ∧ ∃ q : Condition S, q ≤ p ∧
        Forces (atomic hZF S r horder) q φ (extend c (extend y env))) :
    Dense (fun p : Condition S =>
      NoWitness E S.carrier r φ (fun i => (env i).val) p.val c.val ∨
      BoundWitness E S.carrier r φ (fun i => (env i).val) B p.val c.val) := by
  classical
  intro p
  by_cases hs : ∃ q : Condition S, q ≤ p ∧ ∃ y : Name E S.carrier,
      Forces (atomic hZF S r horder) q φ (extend c (extend y env))
  · obtain ⟨y, hyB, q, hqp, hqφ⟩ := hB p hs
    exact ⟨q, hqp, Or.inr ⟨y.val, hyB, y.property,
      (rawForces_iff hZF S r horder φ env q c y).mpr hqφ⟩⟩
  · refine ⟨p, le_rfl, Or.inl ?_⟩
    intro q hq hqp y hy hφ
    let q' : Condition S := ⟨q, hq⟩
    let y' : Name E S.carrier := ⟨y, hy⟩
    exact hs ⟨q', (horder q' p).mp hqp, y',
      (rawForces_iff hZF S r horder φ env q' c y').mp hφ⟩

/-- The dense bounded-witness test is met by this generic filter. A
forcing witness already in the filter rules out the negative alternative. -/
theorem exists_bound_generic_witness (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : Generic S G)
    {n : ℕ} (φ : Formula (n + 2)) (env : Fin n → Name E S.carrier)
    (B : M) (c : Name E S.carrier)
    (hB : ∀ p : Condition S,
      (∃ q : Condition S, q ≤ p ∧ ∃ y : Name E S.carrier,
        Forces (atomic hZF S r horder) q φ (extend c (extend y env))) →
      ∃ y : Name E S.carrier, E y.val B ∧ ∃ q : Condition S, q ≤ p ∧
        Forces (atomic hZF S r horder) q φ (extend c (extend y env)))
    (hsome : ∃ p ∈ G, ∃ y : Name E S.carrier,
      Forces (atomic hZF S r horder) p φ (extend c (extend y env))) :
    ∃ p ∈ G, ∃ y : Name E S.carrier, E y.val B ∧
      Forces (atomic hZF S r horder) p φ (extend c (extend y env)) := by
  let params := extend c.val (extend B (extend S.carrier (extend r (fun i => (env i).val))))
  obtain ⟨p, hpG, hp⟩ := hG.meets_definable hZF (denseTestFormula φ) params
    (fun p : Condition S =>
      NoWitness E S.carrier r φ (fun i => (env i).val) p.val c.val ∨
      BoundWitness E S.carrier r φ (fun i => (env i).val) B p.val c.val)
    (fun p => (realize_denseTestFormula E φ _ _ _ _ _ _).symm)
    (boundedWitness_dense hZF S r horder φ env B c hB)
  rcases hp with hno | ⟨y, hyB, hy, hφ⟩
  · obtain ⟨q, hqG, z, hqφ⟩ := hsome
    obtain ⟨s, _, hsp, hsq⟩ := hG.filter.directed p hpG q hqG
    have hsφ := forces_mono (atomic hZF S r horder) hsq φ (extend c (extend z env)) hqφ
    exact False.elim (hno s.val s.property ((horder s p).mpr hsp) z.val z.property
      ((rawForces_iff hZF S r horder φ env s c z).mpr hsφ))
  · let y' : Name E S.carrier := ⟨y, hy⟩
    exact ⟨p, hpG, y', hyB, (rawForces_iff hZF S r horder φ env p c y').mp hφ⟩

/-- The actual family of names in B, attached to every ground condition. -/
noncomputable def rangeName (hZF : ZFModel E) (P B : M) : Name E P :=
  ⟨product hZF (namesIn hZF P B) P, name_product hZF (by
    intro y hy
    exact ((mem_namesIn hZF P B y).mp hy).2)⟩

theorem rangeName_contains (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : Generic S G) (B : M)
    (y : Name E S.carrier) (hy : E y.val B) :
    relation (atomic hZF S r horder) G hG.filter
      (nameClass (atomic hZF S r horder) G hG.filter y)
      (nameClass (atomic hZF S r horder) G hG.filter (rangeName hZF S.carrier B)) := by
  obtain ⟨p, hpG⟩ := hG.filter.nonempty
  apply (InternalNameInterpretation.generic_occurrence hZF S r horder G hG y
    (rangeName hZF S.carrier B)).mpr
  refine ⟨y, p, ?_, hpG, rfl⟩
  exact (InternalSetNameQuotient.rel_product_iff hZF _ _ _ _).mpr
    ⟨(mem_namesIn hZF S.carrier B y.val).mpr ⟨hy, y.property⟩, p.property⟩

/-- Named Collection with arbitrary standard formula and name parameters.
The chosen bound is an actual name built before its generic interpretation. -/
theorem collection_name (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : Generic S G) {n : ℕ} (φ : Formula (n + 2))
    (env : Fin n → Name E S.carrier) (a : Name E S.carrier)
    (h : ∀ x : Name E S.carrier,
      relation (atomic hZF S r horder) G hG.filter
        (nameClass (atomic hZF S r horder) G hG.filter x)
        (nameClass (atomic hZF S r horder) G hG.filter a) →
      ∃ y : Name E S.carrier, Realize (relation (atomic hZF S r horder) G hG.filter) φ
        (fun i => nameClass (atomic hZF S r horder) G hG.filter (extend x (extend y env) i))) :
    ∃ b : Name E S.carrier, ∀ x : Name E S.carrier,
      relation (atomic hZF S r horder) G hG.filter
        (nameClass (atomic hZF S r horder) G hG.filter x)
        (nameClass (atomic hZF S r horder) G hG.filter a) →
      ∃ y : Name E S.carrier,
        relation (atomic hZF S r horder) G hG.filter
          (nameClass (atomic hZF S r horder) G hG.filter y)
          (nameClass (atomic hZF S r horder) G hG.filter b) ∧
        Realize (relation (atomic hZF S r horder) G hG.filter) φ
          (fun i => nameClass (atomic hZF S r horder) G hG.filter (extend x (extend y env) i)) := by
  let D := nameClosure hZF a.property
  have hD := isNameClosure_nameClosure hZF a.property
  obtain ⟨B, hB⟩ := exists_witness_bound hZF S r horder φ env D
  refine ⟨rangeName hZF S.carrier B, ?_⟩
  intro x hxa
  obtain ⟨c, s, hcs, _, hxc⟩ :=
    (InternalNameInterpretation.generic_occurrence hZF S r horder G hG x a).mp hxa
  have hcD : E c.val D := (child_mem_closed hZF hD.2.1 hD.1 hcs).1
  have hca := hxc ▸ hxa
  obtain ⟨y, hcφ⟩ := h c hca
  obtain ⟨p, hpG, hpφ⟩ := (InternalSetNameRepresentation.truth hZF S r horder G hG φ
    (extend c (extend y env))).mp hcφ
  obtain ⟨q, hqG, z, hzB, hqφ⟩ := exists_bound_generic_witness hZF S r horder G hG
    φ env B c (hB c hcD) ⟨p, hpG, y, hpφ⟩
  refine ⟨z, rangeName_contains hZF S r horder G hG B z hzB, ?_⟩
  rw [InternalSetNameSeparation.class_valuation_congr hZF S r horder G hG.filter
    (extend z env) x c hxc]
  exact (InternalSetNameRepresentation.truth hZF S r horder G hG φ
    (extend c (extend z env))).mpr ⟨q, hqG, hqφ⟩

/-- Collection for all standard formulas of an arbitrary membership structure. -/
def Collection {X : Type*} (R : X → X → Prop) : Prop :=
  ∀ (n : ℕ) (φ : Formula (n + 2)) (env : Fin n → X) (a : X),
    (∀ x : X, R x a → ∃ y : X, Realize R φ (extend x (extend y env))) →
    ∃ b : X, ∀ x : X, R x a → ∃ y : X, R y b ∧ Realize R φ (extend x (extend y env))

/-- Collection holds over the whole quotient, including all its parameter tuples. -/
theorem collection (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : Generic S G) :
    Collection (relation (atomic hZF S r horder) G hG.filter) := by
  classical
  intro n φ env a h
  let F := atomic hZF S r horder
  let names : Fin n → Name E S.carrier :=
    fun i => Classical.choose (nameClass_surjective F G hG.filter (env i))
  have henv : (fun i => nameClass F G hG.filter (names i)) = env :=
    funext (fun i => Classical.choose_spec (nameClass_surjective F G hG.filter (env i)))
  obtain ⟨a, rfl⟩ := nameClass_surjective F G hG.filter a
  have hn : ∀ x : Name E S.carrier,
      relation F G hG.filter (nameClass F G hG.filter x) (nameClass F G hG.filter a) →
      ∃ y : Name E S.carrier, Realize (relation F G hG.filter) φ
        (fun i => nameClass F G hG.filter (extend x (extend y names) i)) := by
    intro x hx
    obtain ⟨y, hy⟩ := h (nameClass F G hG.filter x) hx
    obtain ⟨y, rfl⟩ := nameClass_surjective F G hG.filter y
    exact ⟨y, by simpa only [map_extend, henv] using hy⟩
  obtain ⟨b, hb⟩ := collection_name hZF S r horder G hG φ names a hn
  refine ⟨nameClass F G hG.filter b, ?_⟩
  intro x hx
  obtain ⟨x, rfl⟩ := nameClass_surjective F G hG.filter x
  obtain ⟨y, hyb, hyφ⟩ := hb x hx
  change Realize (relation F G hG.filter) φ
    (fun i => nameClass F G hG.filter (extend x (extend y names) i)) at hyφ
  exact ⟨nameClass F G hG.filter y, hyb, by simpa only [map_extend, henv] using hyφ⟩

def imageVariables (n : ℕ) : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))

/-- Slots `[y,a,params]`: y is a value of the formula on some member of a. -/
def imageFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 2) :=
  ((Formula.member 0 2).and (φ.rename (imageVariables n))).exists_

theorem image_valuation {X : Type*} {n : ℕ} (x y a : X) (env : Fin n → X) :
    (fun i => extend x (extend y (extend a env)) (imageVariables n i)) =
      extend x (extend y env) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i <;> rfl

@[simp] theorem realize_imageFormula {X : Type*} (R : X → X → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (env : Fin n → X) (y a : X) :
    Realize R (imageFormula φ) (extend y (extend a env)) ↔
      ∃ x : X, R x a ∧ Realize R φ (extend x (extend y env)) := by
  simp only [imageFormula, realize_exists, realize_and, Realize,
    realize_rename, image_valuation]
  rfl

/-- Collection and Separation prove the exact functional Replacement
schema. Functionality ensures that every image value lies in the collected
bound, after which Separation removes any extraneous collected elements. -/
theorem replacement_of_collection {X : Type*} (R : X → X → Prop)
    (hc : Collection R) (hs : Separation R) : Replacement R := by
  intro n φ env a hfun
  obtain ⟨B, hB⟩ := hc n φ env a (by
    intro x hx
    obtain ⟨y, hy, _⟩ := hfun x hx
    exact ⟨y, hy⟩)
  obtain ⟨C, hC⟩ := hs (n + 1) (imageFormula φ) (extend a env) B
  refine ⟨C, ?_⟩
  intro y
  rw [hC y, realize_imageFormula]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, hx, hφ⟩
    obtain ⟨y', hy'B, hφ'⟩ := hB x hx
    obtain ⟨z, _, huniq⟩ := hfun x hx
    have hyy' : y = y' := (huniq y hφ).trans (huniq y' hφ').symm
    exact ⟨hyy'.symm ▸ hy'B, x, hx, hφ⟩

/-- The full standard functional Replacement schema holds in the actual
full set-name quotient of every ground-generic filter. -/
theorem replacement (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : Generic S G) :
    Replacement (relation (atomic hZF S r horder) G hG.filter) :=
  replacement_of_collection _ (collection hZF S r horder G hG)
    (InternalSetNameSeparation.separation hZF S r horder G hG)

end Boffa.InternalSetNameReplacement
