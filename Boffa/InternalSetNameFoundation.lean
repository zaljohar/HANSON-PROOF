import Boffa.InternalNameInterpretation
import Boffa.InternalSetRanks

/-!
# Foundation in the actual full set-name generic quotient

A fixed ground formula tests whether no name in a closed family can become
a member below the present condition, or a present member has least possible
ground rank. Actual Replacement bounds the ranks, and an internal ordinal
minimum proves these tests dense. Genericity therefore supplies such a test.

Every quotient membership has an actual name occurrence representative.
The occurrence relation strictly decreases the actual ground rank. A common
stronger filter condition then rules out a member of both the chosen object
and the original set. This proves the full Foundation field without assuming
that the external ground carrier or quotient membership is well-founded.
-/

namespace Boffa.InternalSetNameFoundation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalSetRanks InternalSetNames InternalSetNameForcing
  InternalNameInterpretation GroundPoset GenericQuotient ForcingSemantics

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A possible member, witnessed by one stronger actual ground condition. -/
def Candidate (E : M → M → Prop) (P r p a b : M) : Prop :=
  ∃ q : M, E q P ∧ Rel E r q p ∧ InternalSetNameForcing.Member E P r q b a

/-- Slots `[b,P,r,p,a]`. -/
def candidateFormula : Formula 5 :=
  ((Formula.member 0 2).and ((relAt 3 0 4).and
    (InternalSetNameForcing.memberAt 0 1 5 2 3))).exists_

@[simp] theorem realize_candidateFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E candidateFormula env ↔
      Candidate E (env 1) (env 2) (env 3) (env 4) (env 0) := by
  simp only [candidateFormula, realize_exists, realize_and, Realize,
    realize_relAt, InternalSetNameForcing.realize_memberAt, Candidate]
  rfl

def candidateAt {n : ℕ} (b P r p a : Fin n) : Formula n :=
  candidateFormula.rename (fiveVars b P r p a)

@[simp] theorem realize_candidateAt (E : M → M → Prop) {n : ℕ}
    (b P r p a : Fin n) (env : Fin n → M) :
    Realize E (candidateAt b P r p a) env ↔
      Candidate E (env P) (env r) (env p) (env a) (env b) := by
  simp only [candidateAt, realize_rename, realize_candidateFormula]
  rfl

def RankLess (E : M → M → Prop) (a b : M) : Prop :=
  ∃ α β : M, IsRank E a α ∧ IsRank E b β ∧ E α β

def rankLessFormula : Formula 2 :=
  ((rankAt 2 1).and ((rankAt 3 0).and (Formula.member 1 0))).exists_.exists_

@[simp] theorem realize_rankLessFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E rankLessFormula env ↔ RankLess E (env 0) (env 1) := by
  simp only [rankLessFormula, realize_exists, realize_and, realize_rankAt, Realize, RankLess]
  rfl

def rankLessAt {n : ℕ} (a b : Fin n) : Formula n :=
  rankLessFormula.rename (binaryVars a b)

@[simp] theorem realize_rankLessAt (E : M → M → Prop) {n : ℕ}
    (a b : Fin n) (env : Fin n → M) :
    Realize E (rankLessAt a b) env ↔ RankLess E (env a) (env b) := by
  simp only [rankLessAt, realize_rename, realize_rankLessFormula]
  rfl

theorem rankLess_iff (hZF : ZFModel E) (a b : M) :
    RankLess E a b ↔ E (rank hZF a) (rank hZF b) := by
  constructor
  · rintro ⟨α, β, ha, hb, hαβ⟩
    rw [(isRank_iff_eq hZF a α).mp ha, (isRank_iff_eq hZF b β).mp hb] at hαβ
    exact hαβ
  · intro h
    exact ⟨rank hZF a, rank hZF b, isRank_rank hZF a, isRank_rank hZF b, h⟩

/-- Slots `[α,D,P,r,p,a]`: α is a rank of a possible member in D. -/
def candidateRankFormula : Formula 6 :=
  ((Formula.member 0 2).and ((rankAt 0 1).and (candidateAt 0 3 4 5 6))).exists_

@[simp] theorem realize_candidateRankFormula (E : M → M → Prop) (env : Fin 6 → M) :
    Realize E candidateRankFormula env ↔
      ∃ b : M, E b (env 1) ∧ IsRank E b (env 0) ∧
        Candidate E (env 2) (env 3) (env 4) (env 5) b := by
  simp only [candidateRankFormula, realize_exists, realize_and, Realize,
    realize_rankAt, realize_candidateAt]
  rfl

/-- The minimum is taken in an actual ordinal bounding the actual
Replacement image of D under the already-constructed rank definition. -/
theorem exists_minimal_candidate (hZF : ZFModel E) (D P r p a : M)
    (hne : ∃ b : M, E b D ∧ Candidate E P r p a b) :
    ∃ b : M, E b D ∧ Candidate E P r p a b ∧
      ∀ c : M, E c D → Candidate E P r p a c → ¬ RankLess E c b := by
  have htotal : ∀ b : M, E b D → ∃! α : M,
      Realize E rankFormula (extend b (extend α Fin.elim0)) := by
    intro b _
    obtain ⟨α, hα, huniq⟩ := exists_unique_rank hZF b
    exact ⟨α, (realize_rankFormula E _).mpr hα,
      fun β hβ => huniq β ((realize_rankFormula E _).mp hβ)⟩
  obtain ⟨R, hR⟩ := hZF.replacement 0 rankFormula Fin.elim0 D htotal
  have hR' : ∀ α : M, E α R ↔ ∃ b : M, E b D ∧ IsRank E b α := by
    intro α
    rw [hR α]
    simp only [realize_rankFormula]
    rfl
  have hords : ∀ α : M, E α R → IsOrdinal E α := by
    intro α hα
    obtain ⟨_, _, hrank⟩ := (hR' α).mp hα
    exact isRank_isOrdinal hZF hrank
  obtain ⟨I, hI, hbound⟩ := exists_ordinal_strict_bound hZF hords
  let params : Fin 5 → M := extend D (extend P (extend r (extend p (extend a Fin.elim0))))
  have hnonempty : ∃ α : M, E α I ∧
      Realize E candidateRankFormula (extend α params) := by
    obtain ⟨b, hb, hc⟩ := hne
    exact ⟨rank hZF b, hbound _ ((hR' _).mpr ⟨b, hb, isRank_rank hZF b⟩),
      (realize_candidateRankFormula E _).mpr ⟨b, hb, isRank_rank hZF b, hc⟩⟩
  obtain ⟨α, hα, _⟩ := definable_min hZF I hI candidateRankFormula params hnonempty
  obtain ⟨b, hb, hrank, hc⟩ := (realize_candidateRankFormula E _).mp hα.2.1
  refine ⟨b, hb, hc, ?_⟩
  intro c hcD hcc hless
  have hcI : E (rank hZF c) I :=
    hbound _ ((hR' _).mpr ⟨c, hcD, isRank_rank hZF c⟩)
  have hcr : Realize E candidateRankFormula (extend (rank hZF c) params) :=
    (realize_candidateRankFormula E _).mpr ⟨c, hcD, isRank_rank hZF c, hcc⟩
  have hcb := (rankLess_iff hZF c b).mp hless
  have hbα : rank hZF b = α := ((isRank_iff_eq hZF b α).mp hrank).symm
  exact hα.2.2 _ hcI hcr (hbα ▸ hcb)

/-- No name in the chosen closed family can become a member below p. -/
def EmptyTest (E : M → M → Prop) (P r D p a : M) : Prop :=
  ∀ b : M, E b D → ¬ Candidate E P r p a b

/-- A present member has minimum rank among all possible members below p. -/
def MinimalTest (E : M → M → Prop) (P r D p a : M) : Prop :=
  ∃ b : M, E b D ∧ InternalSetNameForcing.Member E P r p b a ∧
    ∀ c : M, E c D → Candidate E P r p a c → ¬ RankLess E c b

/-- Slots `[p,a,D,P,r]`. -/
def emptyTestFormula : Formula 5 :=
  .all ((Formula.member 0 3).implies (candidateAt 0 4 5 1 2).neg)

@[simp] theorem realize_emptyTestFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E emptyTestFormula env ↔ EmptyTest E (env 3) (env 4) (env 2) (env 0) (env 1) := by
  simp only [emptyTestFormula, Realize, realize_neg, realize_candidateAt, EmptyTest]
  rfl

/-- Slots `[p,a,D,P,r]`. -/
def minimalTestFormula : Formula 5 :=
  ((Formula.member 0 3).and ((InternalSetNameForcing.memberAt 1 0 2 4 5).and
    (.all ((Formula.member 0 4).implies
      ((candidateAt 0 5 6 2 3).implies (rankLessAt 0 1).neg))))).exists_

@[simp] theorem realize_minimalTestFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E minimalTestFormula env ↔ MinimalTest E (env 3) (env 4) (env 2) (env 0) (env 1) := by
  simp only [minimalTestFormula, realize_exists, realize_and, Realize,
    InternalSetNameForcing.realize_memberAt, realize_candidateAt,
    realize_neg, realize_rankLessAt, MinimalTest]
  rfl

def foundationTestFormula : Formula 5 := emptyTestFormula.or minimalTestFormula

@[simp] theorem realize_foundationTestFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E foundationTestFormula env ↔
      EmptyTest E (env 3) (env 4) (env 2) (env 0) (env 1) ∨
      MinimalTest E (env 3) (env 4) (env 2) (env 0) (env 1) := by
  simp only [foundationTestFormula, realize_or, realize_emptyTestFormula, realize_minimalTestFormula]

theorem candidate_of_le (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    {p q : Condition S} (hqp : q ≤ p) {a b : M}
    (h : Candidate E S.carrier r q.val a b) : Candidate E S.carrier r p.val a b := by
  obtain ⟨s, hs, hsq, hm⟩ := h
  let s' : Condition S := ⟨s, hs⟩
  exact ⟨s, hs, (horder s' p).mpr (((horder s' q).mp hsq).trans hqp), hm⟩

/-- An actual ordinal minimum supplies a stronger condition passing the
foundation test. The construction does not choose an external minimum. -/
theorem foundationTest_dense (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (D a : M) :
    Dense (fun p : Condition S => EmptyTest E S.carrier r D p.val a ∨
      MinimalTest E S.carrier r D p.val a) := by
  classical
  intro p
  by_cases hne : ∃ b : M, E b D ∧ Candidate E S.carrier r p.val a b
  · obtain ⟨b, hb, hc, hmin⟩ := exists_minimal_candidate hZF D S.carrier r p.val a hne
    obtain ⟨q, hq, hqp, hm⟩ := hc
    let q' : Condition S := ⟨q, hq⟩
    have hqp' : q' ≤ p := (horder q' p).mp hqp
    refine ⟨q', hqp', Or.inr ⟨b, hb, hm, ?_⟩⟩
    intro c hcD hcc
    exact hmin c hcD (candidate_of_le S r horder hqp' hcc)
  · exact ⟨p, le_rfl, Or.inl (fun b hb hc => hne ⟨b, hb, hc⟩)⟩

/-- A represented quotient membership can be forced below any prescribed
condition in the same filter. -/
theorem candidate_of_generic_member (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : Generic S G) (p : Condition S) (hpG : p ∈ G)
    (a b : Name E S.carrier)
    (hb : relation (atomic hZF S r horder) G hG.filter
      (nameClass (atomic hZF S r horder) G hG.filter b)
      (nameClass (atomic hZF S r horder) G hG.filter a)) :
    Candidate E S.carrier r p.val a.val b.val := by
  obtain ⟨q, hqG, hqb⟩ := (relation_nameClass (atomic hZF S r horder) G hG.filter b a).mp hb
  obtain ⟨s, _, hsq, hsp⟩ := hG.filter.directed q hqG p hpG
  exact ⟨s.val, s.property, (horder s p).mpr hsp,
    (atomic_member_iff hZF S r horder s b a).mp
      ((atomic hZF S r horder).member_mono hsq hqb)⟩

/-- The complete Foundation field for the actual generic quotient. -/
theorem quotient_foundation (hZF : ZFModel E) (S : Poset E) (r : M)
    (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
    (G : Set (Condition S)) (hG : Generic S G) :
    ∀ a : Carrier (atomic hZF S r horder) G hG.filter,
      (∃ x, relation (atomic hZF S r horder) G hG.filter x a) →
      ∃ x, relation (atomic hZF S r horder) G hG.filter x a ∧
        ∀ y, relation (atomic hZF S r horder) G hG.filter y x →
          ¬ relation (atomic hZF S r horder) G hG.filter y a := by
  let F := atomic hZF S r horder
  intro A hne
  obtain ⟨a, rfl⟩ := nameClass_surjective F G hG.filter A
  obtain ⟨D, haD, hD⟩ := a.property
  let params : Fin 4 → M := extend a.val (extend D (extend S.carrier (extend r Fin.elim0)))
  obtain ⟨p, hpG, hp⟩ := hG.meets_definable hZF foundationTestFormula params
    (fun p : Condition S => EmptyTest E S.carrier r D p.val a.val ∨
      MinimalTest E S.carrier r D p.val a.val)
    (fun p => (realize_foundationTestFormula E (extend p.val params)).symm)
    (foundationTest_dense hZF S r horder D a.val)
  rcases hp with hempty | ⟨b, hbD, hbmem, hbmin⟩
  · obtain ⟨X, hXA⟩ := hne
    obtain ⟨x, rfl⟩ := nameClass_surjective F G hG.filter X
    obtain ⟨b, _, hba, _, hxb⟩ := (generic_occurrence hZF S r horder G hG x a).mp hXA
    have hbD := (child_mem_closed hZF hD haD hba).1
    have hbA : relation F G hG.filter (nameClass F G hG.filter b)
        (nameClass F G hG.filter a) := hxb ▸ hXA
    exact False.elim (hempty b.val hbD
      (candidate_of_generic_member hZF S r horder G hG p hpG a b hbA))
  · let b' : Name E S.carrier := ⟨b, ⟨D, hbD, hD⟩⟩
    have hbA : relation F G hG.filter (nameClass F G hG.filter b')
        (nameClass F G hG.filter a) :=
      (relation_nameClass F G hG.filter b' a).mpr
        ⟨p, hpG, (atomic_member_iff hZF S r horder p b' a).mpr hbmem⟩
    refine ⟨nameClass F G hG.filter b', hbA, ?_⟩
    intro Y hYb hYA
    obtain ⟨y, rfl⟩ := nameClass_surjective F G hG.filter Y
    obtain ⟨d, _, hdb, _, hyd⟩ := (generic_occurrence hZF S r horder G hG y b').mp hYb
    have hdD := (child_mem_closed hZF hD hbD hdb).1
    have hdA : relation F G hG.filter (nameClass F G hG.filter d)
        (nameClass F G hG.filter a) := hyd ▸ hYA
    have hcan := candidate_of_generic_member hZF S r horder G hG p hpG a d hdA
    exact hbmin d.val hdD hcan ((rankLess_iff hZF d.val b).mpr (rank_rel_first hZF hdb))

end Boffa.InternalSetNameFoundation
