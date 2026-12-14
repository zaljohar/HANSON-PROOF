import Boffa.InternalNameEvaluation
import Boffa.InternalSetRanks

/-!
# Every ordinal of the full generic quotient is an old ordinal

On an actual hereditary family of names, the identity assignment has an
actual quotient evaluation graph. Ground internal set recursion also gives
an actual graph of the ground ranks of all those names. These two actual
graphs make a rank-bound counterexample a standard first-order predicate
inside the quotient itself.

Separation and Foundation in the already constructed ZF quotient select a
least bad rank below an old ordinal bound. Every member of an ordinal value
has a hereditary child representative of smaller ground rank. Minimality
therefore bounds every such member and contradicts the alleged bad rank.
An ordinal value lies below its checked ground rank and is consequently old.
No external well-foundedness, induction on generic truth, ground Choice,
or external countability is used.
-/

namespace Boffa.InternalOrdinalPreservation

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalUnboundedFunctions
  InternalSetNames InternalSetRanks InternalTransitiveClosure
  InternalSetNameForcing InternalNameEvaluation InternalNameInterpretation
  GroundPoset GenericQuotient GroundNameMap

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A uniform identity assignment on a hereditary ground name family. -/
def identityNames {P D : M} (hD : ClosedNames E P D)
    (x : Domain E D) : Name E P := ⟨x.val, name_of_mem_closed hD x.property⟩

def identityDefinable {P D : M} (hD : ClosedNames E P D) :
    DefinableNames Subtype.val (identityNames hD) where
  arity := 0
  graph := .equal 1 0
  params := Fin.elim0
  graph_iff := fun _ _ => Iff.rfl

/-- All parameters here are objects of the structure where the predicate
is interpreted. R is a rank graph and V an evaluation graph. -/
def BadRank (E : M → M → Prop) (α D R V : M) : Prop :=
  ∃ x z : M, E x D ∧ Rel E R x α ∧ Rel E V x z ∧
    IsOrdinal E z ∧ ¬ Subset E z α

/-- Slots `[α,D,R,V]`, with the two witnesses bound as `[z,x,α,D,R,V]`. -/
def badRankFormula : Formula 4 :=
  ((Formula.member 1 3).and ((relAt 4 1 2).and ((relAt 5 1 0).and
    ((ordinalFormula.rename (unaryVars 0)).and
      (InternalSetNames.subsetAt 0 2).neg)))).exists_.exists_

@[simp] theorem realize_badRankFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E badRankFormula env ↔ BadRank E (env 0) (env 1) (env 2) (env 3) := by
  simp only [badRankFormula, realize_exists, realize_and, realize_relAt,
    realize_rename, realize_ordinalFormula, realize_neg,
    InternalSetNames.realize_subsetAt, Realize, BadRank]
  rfl

section Generic

variable (hZF : ZFModel E) (S : Poset E) (r : M)
  (horder : ∀ q p : Condition S, Rel E r q.val p.val ↔ q ≤ p)
  (t : Condition S) (htop : ∀ p : Condition S, p ≤ t)
  (G : Set (Condition S)) (hG : Generic S G)

local notation "F" => atomic hZF S r horder
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "cl" => nameClass F G hG.filter
local notation "j" => InternalCheckTransport.checkEmbedding hZF S r horder t htop G hG
local notation "hQ" => InternalSetNameZF.zfModel hZF S r horder t htop G hG

/-- An ordinal-valued name is bounded by the checked rank of its actual
ground code. The minimum counterexample is taken using a standard formula
and actual sets in Q, not an external predicate separated inside W. -/
theorem ordinal_value_subset_rank (a : Name E S.carrier) (ha : IsOrdinal EQ (cl a)) :
    Subset EQ (cl a) (j (rank hZF a.val)) := by
  classical
  obtain ⟨D, haD, hD⟩ := a.property
  let C := transitiveClosure hZF D
  have hC : Transitive E C := transitiveClosure_transitive hZF D
  obtain ⟨R, hR, _⟩ := exists_unique_rankAssignment hZF hC
  have hrank : ∀ x : M, E x D → Rel E R x (rank hZF x) := by
    intro x hx
    obtain ⟨α, hxα⟩ := hR.1.2.2 x (subset_transitiveClosure hZF D x hx)
    exact rankAssignment_value_eq_rank hZF hC hR hxα ▸ hxα
  let d := identityDefinable hD
  let V := cl (evaluationName hZF t.property d)
  have heval : ∀ x : Domain E D,
      Rel EQ V (j x.val) (cl (identityNames hD x)) :=
    evaluation_rel hZF S r horder t htop G hG d
  let B := succ hZF (rank hZF a.val)
  have hB : IsOrdinal E B := isOrdinal_succ hZF (rank_isOrdinal hZF a.val)
  let η : Fin 3 → Q := extend (j D) (params2 (j R) V)
  by_contra hbad
  have hfirst : ∃ α : Q, EQ α (j B) ∧ Realize EQ badRankFormula (extend α η) := by
    refine ⟨j (rank hZF a.val), ((j).mem_iff _ B).mpr ?_, ?_⟩
    · exact (mem_succ hZF _ _).mpr (Or.inr rfl)
    · apply (realize_badRankFormula EQ _).mpr
      exact ⟨j a.val, cl a, ((j).mem_iff _ D).mpr haD,
        ((j).rel_iff hZF hQ R a.val _).mpr (hrank a.val haD),
        heval ⟨a.val, haD⟩, ha, hbad⟩
  obtain ⟨γ, ⟨hγB, hγbad, hmin⟩, _⟩ :=
    definable_min hQ (j B) ((j).map_isOrdinal hB) badRankFormula η hfirst
  obtain ⟨δ, hδB, rfl⟩ := (j).members B γ hγB
  obtain ⟨x, z, _, hxδ, hxz, hzord, hnot⟩ :=
    (realize_badRankFormula EQ _).mp hγbad
  obtain ⟨σ, rfl, rfl⟩ :=
    (rel_evaluationName hZF S r horder t htop G hG d x z).mp hxz
  have hδrank : δ = rank hZF σ.val := rankAssignment_value_eq_rank hZF hC hR
    (((j).rel_iff hZF hQ R σ.val δ).mp hxδ)
  subst δ
  apply hnot
  intro β hβ
  obtain ⟨b, rfl⟩ := nameClass_surjective F G hG.filter β
  obtain ⟨c, p, hcp, _, hbc⟩ :=
    (generic_occurrence hZF S r horder G hG b (identityNames hD σ)).mp hβ
  have hcD : E c.val D := (child_mem_closed hZF hD σ.property hcp).1
  have hcOrd : IsOrdinal EQ (cl c) := hbc ▸ isOrdinal_of_mem hzord hβ
  have hsmall : EQ (j (rank hZF c.val)) (j (rank hZF σ.val)) :=
    ((j).mem_iff _ _).mpr (rank_rel_first hZF hcp)
  have hcB : EQ (j (rank hZF c.val)) (j B) :=
    ((j).map_isOrdinal hB).1 _ (((j).mem_iff _ B).mpr hδB) _ hsmall
  have hcBound : Subset EQ (cl c) (j (rank hZF c.val)) := by
    by_contra hbadc
    apply hmin (j (rank hZF c.val)) hcB _ hsmall
    apply (realize_badRankFormula EQ _).mpr
    exact ⟨j c.val, cl c, ((j).mem_iff _ D).mpr hcD,
      ((j).rel_iff hZF hQ R c.val _).mpr (hrank c.val hcD),
      heval ⟨c.val, hcD⟩, hcOrd, hbadc⟩
  have hcParent : EQ (cl c) (j (rank hZF σ.val)) := by
    rcases ordinal_subset_initial hQ hcOrd
      ((j).map_isOrdinal (rank_isOrdinal hZF c.val)) hcBound with heq | hmem
    · exact heq.symm ▸ hsmall
    · exact ((j).map_isOrdinal (rank_isOrdinal hZF σ.val)).1 _ hsmall _ hmem
  exact hbc.symm ▸ hcParent

/-- Every ordinal of the full actual-name quotient is the image of an
actual ground ordinal. No Choice or countability premise is needed. -/
theorem ordinal_is_ground (α : Q) (hα : IsOrdinal EQ α) :
    ∃ β : M, IsOrdinal E β ∧ α = j β := by
  obtain ⟨a, rfl⟩ := nameClass_surjective F G hG.filter α
  have hbound := ordinal_value_subset_rank hZF S r horder t htop G hG a hα
  rcases ordinal_subset_initial hQ hα
    ((j).map_isOrdinal (rank_isOrdinal hZF a.val)) hbound with heq | hmem
  · exact ⟨rank hZF a.val, rank_isOrdinal hZF a.val, heq⟩
  · obtain ⟨β, hβ, heq⟩ := (j).members (rank hZF a.val) (cl a) hmem
    exact ⟨β, isOrdinal_of_mem (rank_isOrdinal hZF a.val) hβ, heq⟩

end Generic

/-- Exact manuscript forcing specialization, using its already constructed
order graph, top condition, and ground embedding. -/
theorem manuscript_ordinal_is_ground (hZF : ZFModel E) (hAC : InternalChoice.Choice E)
    (I : M) (G : Set (InternalFullNameDecisions.Condition hZF hAC I))
    (hG : Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
    (α : Carrier (InternalFullNameDecisions.atomic hZF hAC I) G hG.filter)
    (hα : IsOrdinal (relation (InternalFullNameDecisions.atomic hZF hAC I) G hG.filter) α) :
    ∃ β : M, IsOrdinal E β ∧ α = InternalNoNewSubsets.embedding hZF hAC I G hG β :=
  ordinal_is_ground hZF (InternalManuscriptDecisions.forcing hZF hAC I)
    (InternalFullNameDecisions.orderGraph hZF hAC I)
    (InternalFullNameDecisions.order_representation hZF hAC I)
    (InternalFullNameDecisions.topCondition hZF hAC I)
    (InternalFullNameDecisions.le_topCondition hZF hAC I) G hG α hα

end Boffa.InternalOrdinalPreservation
