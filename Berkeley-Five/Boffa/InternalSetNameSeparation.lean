import Boffa.InternalNameInterpretation

/-!
# The full standard Separation schema in the actual full-name quotient

For each standard formula and each tuple of name parameters, an actual
separated ground name records the attached children for which an attached
stronger condition forces the formula. The interpretation equation and the
proved forcing truth theorem give its exact extension. Every object and
every finite parameter tuple of the quotient are covered.
-/

namespace Boffa.InternalSetNameSeparation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalSetNames InternalSetNameForcing
  GroundPoset ForcingSemantics GenericQuotient ForcingTranslation

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The translated forcing scope is `[p,P,r,x,params]`; the entry scope after
binding an attachment condition is `[s,x,p,a,P,r,params]`. -/
def entryVariables (n : ℕ) : Fin (2 + (n + 1) + 1) → Fin (n + 6) :=
  Fin.cases 2 (Fin.addCases (Fin.cases 4 (fun _ => 5))
    (Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ.succ)))

/-- Slots `[x,p,a,P,r,params]`. -/
def entryFormula {n : ℕ} (φ : Formula (n + 1)) : Formula (n + 5) :=
  ((Formula.member 0 4).and ((relAt 3 1 0).and ((relAt 5 2 0).and
    ((InternalSetNameRepresentation.language.translate φ).rename (entryVariables n))))).exists_

theorem entry_valuation {n : ℕ} (s x p a P r : M) (env : Fin n → M) :
    (fun i => extend s (extend x (extend p (extend a (extend P (extend r env)))))
      (entryVariables n i)) =
      valuation (InternalSetNameRepresentation.parameters P r) p (extend x env) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [entryVariables, Fin.cases_succ, Fin.addCases_left]
        rfl
      · have hi : i = 0 := by omega
        subst i
        simp only [entryVariables, Fin.cases_succ, Fin.addCases_left]
        rfl
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [entryVariables, Fin.cases_succ, Fin.addCases_right]
        rfl
      · simp [entryVariables, valuation, InternalSetNameRepresentation.parameters, params2, extend]

theorem realize_entryFormula (E : M → M → Prop) {n : ℕ} (φ : Formula (n + 1))
    (x p a P r : M) (env : Fin n → M) :
    Realize E (entryFormula φ) (extend x (extend p (extend a (extend P (extend r env))))) ↔
      ∃ s : M, E s P ∧ Rel E a x s ∧ Rel E r p s ∧
        Realize E (InternalSetNameRepresentation.language.translate φ)
          (valuation (InternalSetNameRepresentation.parameters P r) p (extend x env)) := by
  simp only [entryFormula, realize_exists, realize_and, Realize, realize_relAt,
    realize_rename, entry_valuation]
  rfl

/-- The witness is actual Separation from the product of a's hereditary
name family and the ground condition set. -/
noncomputable def separationName (hZF : ZFModel E) (S : Poset E) (r : M)
    {n : ℕ} (φ : Formula (n + 1)) (a : Name E S.carrier)
    (env : Fin n → Name E S.carrier) : Name E S.carrier :=
  ⟨graph hZF (entryFormula φ)
      (extend a.val (extend S.carrier (extend r (fun i => (env i).val))))
      (nameClosure hZF a.property) S.carrier,
    name_of_relation hZF (isNameClosure_nameClosure hZF a.property).2.1
      (graph_relation hZF _ _ _ _)⟩

theorem rel_separationName (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    {n : ℕ} (φ : Formula (n + 1)) (a : Name E S.carrier)
    (env : Fin n → Name E S.carrier) (x : Name E S.carrier) (p : Condition S) :
    Rel E (separationName hZF S r φ a env).val x.val p.val ↔
      ∃ s : Condition S, Rel E a.val x.val s.val ∧ p ≤ s ∧
        Forces (atomic hZF S r horder) p φ (extend x env) := by
  change Rel E (graph hZF (entryFormula φ)
    (extend a.val (extend S.carrier (extend r (fun i => (env i).val))))
    (nameClosure hZF a.property) S.carrier) x.val p.val ↔ _
  rw [rel_graph hZF, realize_entryFormula]
  constructor
  · rintro ⟨_, _, s, hs, hxs, hps, hφ⟩
    let s' : Condition S := ⟨s, hs⟩
    refine ⟨s', hxs, (horder p s').mp hps, ?_⟩
    apply (InternalSetNameRepresentation.realize_forcing hZF S r horder p φ (extend x env)).mp
    simpa only [map_extend] using hφ
  · rintro ⟨s, hxs, hps, hφ⟩
    have hC := isNameClosure_nameClosure hZF a.property
    have hx := (child_mem_closed hZF hC.2.1 hC.1 hxs).1
    refine ⟨hx, p.property, s.val, s.property, hxs, (horder p s).mpr hps, ?_⟩
    have hh := (InternalSetNameRepresentation.realize_forcing hZF S r horder p φ (extend x env)).mpr hφ
    simpa only [map_extend] using hh

/-- Equality of two name classes changes only the leading parameter of a
formula valuation; all remaining parameter classes are retained. -/
theorem class_valuation_congr (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : OrderFilter G) {n : ℕ}
    (env : Fin n → Name E S.carrier) (x y : Name E S.carrier)
    (hxy : nameClass (atomic hZF S r horder) G hG x =
      nameClass (atomic hZF S r horder) G hG y) :
    (fun i => nameClass (atomic hZF S r horder) G hG (extend x env i)) =
      (fun i => nameClass (atomic hZF S r horder) G hG (extend y env i)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hxy
  · rfl

/-- The constructed name realizes exactly the requested formula cut in
the generic quotient. -/
theorem separationName_spec (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : Generic S G) {n : ℕ} (φ : Formula (n + 1))
    (a : Name E S.carrier) (env : Fin n → Name E S.carrier) (x : Name E S.carrier) :
    relation (atomic hZF S r horder) G hG.filter
      (nameClass (atomic hZF S r horder) G hG.filter x)
      (nameClass (atomic hZF S r horder) G hG.filter (separationName hZF S r φ a env)) ↔
      relation (atomic hZF S r horder) G hG.filter
        (nameClass (atomic hZF S r horder) G hG.filter x)
        (nameClass (atomic hZF S r horder) G hG.filter a) ∧
      Realize (relation (atomic hZF S r horder) G hG.filter) φ
        (fun i => nameClass (atomic hZF S r horder) G hG.filter (extend x env i)) := by
  let F := atomic hZF S r horder
  let z := separationName hZF S r φ a env
  constructor
  · intro hxz
    obtain ⟨c, p, hcp, hpG, hxc⟩ :=
      (InternalNameInterpretation.generic_occurrence hZF S r horder G hG x z).mp hxz
    obtain ⟨s, hcs, hps, hpφ⟩ := (rel_separationName hZF S r horder φ a env c p).mp hcp
    constructor
    · exact (InternalNameInterpretation.generic_occurrence hZF S r horder G hG x a).mpr
        ⟨c, s, hcs, hG.filter.upward p hpG s hps, hxc⟩
    · have hcφ := (InternalSetNameRepresentation.truth hZF S r horder G hG φ
        (extend c env)).mpr ⟨p, hpG, hpφ⟩
      rw [class_valuation_congr hZF S r horder G hG.filter env x c hxc]
      exact hcφ
  · rintro ⟨hxa, hxφ⟩
    obtain ⟨c, s, hcs, hsG, hxc⟩ :=
      (InternalNameInterpretation.generic_occurrence hZF S r horder G hG x a).mp hxa
    have hcφ : Realize (relation F G hG.filter) φ
        (fun i => nameClass F G hG.filter (extend c env i)) := by
      rw [class_valuation_congr hZF S r horder G hG.filter env x c hxc] at hxφ
      exact hxφ
    obtain ⟨p, hpG, hpφ⟩ := (InternalSetNameRepresentation.truth hZF S r horder G hG φ
      (extend c env)).mp hcφ
    obtain ⟨q, hqG, hqp, hqs⟩ := hG.filter.directed p hpG s hsG
    have hqφ := forces_mono F hqp φ (extend c env) hpφ
    have hcq := (rel_separationName hZF S r horder φ a env c q).mpr ⟨s, hcs, hqs, hqφ⟩
    exact (InternalNameInterpretation.generic_occurrence hZF S r horder G hG x z).mpr
      ⟨c, q, hcq, hqG, hxc⟩

/-- Every standard formula and every finite tuple of parameters satisfy
Separation in the actual full set-name generic quotient. -/
theorem separation (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : Generic S G) :
    Separation (relation (atomic hZF S r horder) G hG.filter) := by
  classical
  intro n φ env a
  let F := atomic hZF S r horder
  let names : Fin n → Name E S.carrier :=
    fun i => Classical.choose (nameClass_surjective F G hG.filter (env i))
  have hnames : ∀ i, nameClass F G hG.filter (names i) = env i :=
    fun i => Classical.choose_spec (nameClass_surjective F G hG.filter (env i))
  obtain ⟨a, rfl⟩ := nameClass_surjective F G hG.filter a
  refine ⟨nameClass F G hG.filter (separationName hZF S r φ a names), ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := nameClass_surjective F G hG.filter x
  have hvals : (fun i => nameClass F G hG.filter (extend x names i)) =
      extend (nameClass F G hG.filter x) env := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact hnames i
  have h := separationName_spec hZF S r horder G hG φ a names x
  change relation F G hG.filter (nameClass F G hG.filter x)
    (nameClass F G hG.filter (separationName hZF S r φ a names)) ↔
      relation F G hG.filter (nameClass F G hG.filter x) (nameClass F G hG.filter a) ∧
        Realize (relation F G hG.filter) φ
          (fun i => nameClass F G hG.filter (extend x names i)) at h
  rw [hvals] at h
  exact h

end Boffa.InternalSetNameSeparation
