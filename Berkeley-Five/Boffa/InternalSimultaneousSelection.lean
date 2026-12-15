import Boffa.InternalManuscriptDecisions

/-!
# Simultaneous persistent selections on an internally small ground domain

A single standard formula specifies a persistent requirement at each point
of an actual ground set X. We settle that requirement by either satisfying
it or ruling it out below the current condition. The resulting tests are
dense and persistent. The existing internal decision-sequence construction
meets all of them at once when X is a subset of the manuscript reservoir.

If a supplied ground-generic filter contains a witness to each original
requirement, filter directedness excludes every negative outcome. One
condition of the same filter therefore satisfies all requirements at once.
No external iteration over X and no bound on possible witness values is used.
-/

namespace Boffa.InternalSimultaneousSelection

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalChoice InternalForcingCardinals InternalRankReservoir
  InternalManuscriptDecisions InternalHistoryInvariant ForcingSemantics GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop}

/-- In `[x,p,P,params]`, retain `[x,p,params]`. -/
def presentVariables {n : ℕ} : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))

theorem present_valuation {n : ℕ} (x p P : M) (params : Fin n → M) :
    (fun i => extend x (extend p (extend P params)) (presentVariables i)) =
      extend x (extend p params) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- In `[q,x,p,P,params]`, select `[x,q,params]`. -/
def futureVariables {n : ℕ} : Fin (n + 2) → Fin (n + 4) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ.succ))

theorem future_valuation {n : ℕ} (q x p P : M) (params : Fin n → M) :
    (fun i => extend q (extend x (extend p (extend P params))) (futureVariables i)) =
      extend x (extend q params) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- Slots `[x,p,P,params]`: the requirement holds now, or cannot hold at
any stronger condition of P. Partial-function conditions strengthen by
extending their graphs. -/
def settledFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 3) :=
  (φ.rename presentVariables).or
    (.all ((Formula.member 0 3).implies
      ((subsetAt 2 0).implies (φ.rename futureVariables).neg)))

def Settled (E : M → M → Prop) {n : ℕ} (φ : Formula (n + 2))
    (params : Fin n → M) (x p P : M) : Prop :=
  Realize E φ (extend x (extend p params)) ∨
    ∀ q : M, E q P → Subset E p q → ¬ Realize E φ (extend x (extend q params))

@[simp] theorem realize_settledFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (x p P : M) :
    Realize E (settledFormula φ) (extend x (extend p (extend P params))) ↔
      Settled E φ params x p P := by
  simp only [settledFormula, realize_or, Realize, realize_subsetAt, realize_neg,
    realize_rename, present_valuation, future_valuation, Settled]
  rfl

/-- In `[x,p,X,P,params]`, retain `[x,p,P,params]`. -/
def allVariables {n : ℕ} : Fin (n + 3) → Fin (n + 4) :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 3 (fun i => i.succ.succ.succ.succ)))

theorem all_valuation {n : ℕ} (x p X P : M) (params : Fin n → M) :
    (fun i => extend x (extend p (extend X (extend P params))) (allVariables i)) =
      extend x (extend p (extend P params)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- Slots `[p,X,P,params]`: every index in X has been settled. -/
def allSettledFormula {n : ℕ} (φ : Formula (n + 2)) : Formula (n + 3) :=
  .all ((Formula.member 0 2).implies ((settledFormula φ).rename allVariables))

@[simp] theorem realize_allSettledFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 2)) (params : Fin n → M) (p X P : M) :
    Realize E (allSettledFormula φ) (extend p (extend X (extend P params))) ↔
      ∀ x : M, E x X → Settled E φ params x p P := by
  simp only [allSettledFormula, Realize, realize_rename, all_valuation,
    realize_settledFormula]
  rfl

/-- Exact-cardinal internal refinement settles an arbitrary definable
persistent requirement simultaneously throughout the actual set X. -/
theorem settled_dense_of_witnesses (hZF : ZFModel E) (hAC : Choice E)
    {I X s e : M} (hw : Witnesses hZF X (kappa hZF hAC) (mu hZF hAC) s e)
    {n : ℕ} (φ : Formula (n + 2)) (params : Fin n → M)
    (hmono : ∀ x : M, E x X → ∀ p q : Condition hZF hAC I,
      q ≤ p → Realize E φ (extend x (extend p.val params)) →
        Realize E φ (extend x (extend q.val params))) :
    Dense (fun p : Condition hZF hAC I =>
      ∀ x : M, E x X → Settled E φ params x p.val (forcing hZF hAC I).carrier) := by
  classical
  intro p0
  have hdense : ∀ x : M, E x X → ∀ p : M,
      E p (forcing hZF hAC I).carrier →
      ∃ q : M, E q (forcing hZF hAC I).carrier ∧ Subset E p q ∧
        Realize E (settledFormula φ)
          (extend x (extend q (extend (forcing hZF hAC I).carrier params))) := by
    intro x _ p hp
    by_cases hex : ∃ q : M, E q (forcing hZF hAC I).carrier ∧
        Subset E p q ∧ Realize E φ (extend x (extend q params))
    · obtain ⟨q, hq, hpq, hφ⟩ := hex
      exact ⟨q, hq, hpq, (realize_settledFormula E φ params x q _).mpr (Or.inl hφ)⟩
    · refine ⟨p, hp, fun _ hz => hz,
        (realize_settledFormula E φ params x p _).mpr (Or.inr ?_)⟩
      intro q hq hpq hφ
      exact hex ⟨q, hq, hpq, hφ⟩
  have hmono' : ∀ x : M, E x X → ∀ p q : M,
      E p (forcing hZF hAC I).carrier → E q (forcing hZF hAC I).carrier →
      Subset E p q →
      Realize E (settledFormula φ)
        (extend x (extend p (extend (forcing hZF hAC I).carrier params))) →
      Realize E (settledFormula φ)
        (extend x (extend q (extend (forcing hZF hAC I).carrier params))) := by
    intro x hx p q hp hq hpq hsettled
    apply (realize_settledFormula E φ params x q _).mpr
    rcases (realize_settledFormula E φ params x p _).mp hsettled with hφ | hnone
    · exact Or.inl (hmono x hx ⟨p, hp⟩ ⟨q, hq⟩ hpq hφ)
    · apply Or.inr
      intro r hr hqr hφ
      exact hnone r hr (fun z hz => hqr z (hpq z hz)) hφ
  obtain ⟨q, hqp, hq⟩ := InternalIndexedDecisions.exists_simultaneous_indexed_extension
    hZF hAC hw.1.2.1.1 hw.1.2.2.1 hw.1.2.2.1
    (witnesses_common_bound hZF hw) hw.2.2.1 hw.2.2.2 p0
    (settledFormula φ) (extend (forcing hZF hAC I).carrier params) hdense hmono'
  exact ⟨q, hqp, fun x hx => (realize_settledFormula E φ params x q.val _).mp (hq x hx)⟩

theorem settled_dense (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    {n : ℕ} (φ : Formula (n + 2)) (params : Fin n → M)
    (hmono : ∀ x : M, E x X → ∀ p q : Condition hZF hAC I,
      q ≤ p → Realize E φ (extend x (extend p.val params)) →
        Realize E φ (extend x (extend q.val params))) :
    Dense (fun p : Condition hZF hAC I =>
      ∀ x : M, E x X → Settled E φ params x p.val (forcing hZF hAC I).carrier) := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses_for_subset hZF hAC hX
  exact settled_dense_of_witnesses hZF hAC hw φ params hmono

/-- A generic filter meeting each persistent requirement separately meets
all requirements at a single condition when the index domain lies in D.
The simultaneous dense set is constructed by standard Separation. -/
theorem generic_simultaneous_of_witnesses (hZF : ZFModel E) (hAC : Choice E)
    {I X s e : M} (hw : Witnesses hZF X (kappa hZF hAC) (mu hZF hAC) s e)
    {n : ℕ} (φ : Formula (n + 2)) (params : Fin n → M)
    (hmono : ∀ x : M, E x X → ∀ p q : Condition hZF hAC I,
      q ≤ p → Realize E φ (extend x (extend p.val params)) →
        Realize E φ (extend x (extend q.val params)))
    (G : Set (Condition hZF hAC I)) (hG : Generic (forcing hZF hAC I) G)
    (hwitness : ∀ x : M, E x X → ∃ p ∈ G,
      Realize E φ (extend x (extend p.val params))) :
    ∃ p ∈ G, ∀ x : M, E x X → Realize E φ (extend x (extend p.val params)) := by
  let d := fun p : Condition hZF hAC I =>
    ∀ x : M, E x X → Settled E φ params x p.val (forcing hZF hAC I).carrier
  obtain ⟨p, hpG, hp⟩ := hG.meets_definable hZF (allSettledFormula φ)
    (extend X (extend (forcing hZF hAC I).carrier params)) d
    (fun p => (realize_allSettledFormula E φ params p.val X _).symm)
    (settled_dense_of_witnesses hZF hAC hw φ params hmono)
  refine ⟨p, hpG, ?_⟩
  intro x hx
  rcases hp x hx with hφ | hnone
  · exact hφ
  · obtain ⟨q, hqG, hφ⟩ := hwitness x hx
    obtain ⟨r, hrG, hrp, hrq⟩ := hG.filter.directed p hpG q hqG
    exact False.elim (hnone r.val r.property hrp (hmono x hx q r hrq hφ))

theorem generic_simultaneous (hZF : ZFModel E) (hAC : Choice E)
    {I X : M} (hX : Subset E X (reservoir hZF))
    {n : ℕ} (φ : Formula (n + 2)) (params : Fin n → M)
    (hmono : ∀ x : M, E x X → ∀ p q : Condition hZF hAC I,
      q ≤ p → Realize E φ (extend x (extend p.val params)) →
        Realize E φ (extend x (extend q.val params)))
    (G : Set (Condition hZF hAC I)) (hG : Generic (forcing hZF hAC I) G)
    (hwitness : ∀ x : M, E x X → ∃ p ∈ G,
      Realize E φ (extend x (extend p.val params))) :
    ∃ p ∈ G, ∀ x : M, E x X → Realize E φ (extend x (extend p.val params)) := by
  obtain ⟨s, e, hw⟩ := exists_exact_witnesses_for_subset hZF hAC hX
  exact generic_simultaneous_of_witnesses hZF hAC hw φ params hmono G hG hwitness

end Boffa.InternalSimultaneousSelection
