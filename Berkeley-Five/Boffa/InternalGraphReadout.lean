import Boffa.InternalCopiedGraph

/-!
# Total fixed-formula readouts of the actual copied graph

Pair projections and recovery of the unique vertex containing a row are
total first-order operations, with the empty set as the invalid-input
default. In the actual full-name quotient, graph projections recover its
three recorded components and row recovery gives the intended vertex.
The union of the vertex set has precisely the actual indexed rows.

This module does not yet encode these operations as instructions in a
finite term, or prove the manuscript finite-support conclusion.
-/

namespace Boffa.InternalGraphReadout

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalOmega InternalChoice InternalRankReservoir
  InternalFullNameDecisions InternalGenericRows InternalGenericVertices
  InternalCopiedGraph GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

def HasPairShape (E : M → M → Prop) (p : M) : Prop :=
  ∃ a b : M, IsOrderedPair E p a b

def pairShapeFormula : Formula 1 :=
  (orderedPairAt 2 1 0).exists_.exists_

@[simp] theorem realize_pairShapeFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E pairShapeFormula env ↔ HasPairShape E (env 0) := by
  simp only [pairShapeFormula, realize_exists, realize_orderedPairAt, HasPairShape]
  rfl

def Projection (E : M → M → Prop) (right : Bool) (p x : M) : Prop :=
  (∃ a b : M, IsOrderedPair E p a b ∧ x = if right then b else a) ∨
    (¬ HasPairShape E p ∧ IsEmpty E x)

/-- Slots `[p,x]`. The Boolean chooses one of two fixed standard formulas. -/
def projectionFormula (right : Bool) : Formula 2 :=
  (((orderedPairAt 2 1 0).and (Formula.equal 3 (if right then 0 else 1))).exists_.exists_).or
    (((pairShapeFormula.rename (unaryVars 0)).neg).and (emptyAt 1))

@[simp] theorem realize_projectionFormula (E : M → M → Prop) (right : Bool)
    (env : Fin 2 → M) :
    Realize E (projectionFormula right) env ↔ Projection E right (env 0) (env 1) := by
  cases right <;>
    simp only [projectionFormula, realize_or, realize_exists, realize_and,
      realize_orderedPairAt, realize_neg, realize_rename, realize_pairShapeFormula,
      realize_emptyAt, Realize, Projection, Bool.false_eq_true, ↓reduceIte] <;> rfl

def projectionAt {n : ℕ} (right : Bool) (p x : Fin n) : Formula n :=
  (projectionFormula right).rename (binaryVars p x)

@[simp] theorem realize_projectionAt (E : M → M → Prop) {n : ℕ} (right : Bool)
    (p x : Fin n) (env : Fin n → M) :
    Realize E (projectionAt right p x) env ↔ Projection E right (env p) (env x) := by
  simp only [projectionAt, realize_rename, realize_projectionFormula]
  rfl

theorem projection_unique (hZF : ZFModel E) {right : Bool} {p x y : M}
    (hx : Projection E right p x) (hy : Projection E right p y) : x = y := by
  rcases hx with ⟨a, b, hp, hx⟩ | ⟨hbad, hx⟩
  · rcases hy with ⟨c, d, hq, hy⟩ | ⟨hbad, _⟩
    · have hab : a = c ∧ b = d := (orderedPair_eq_iff hZF a b c d).mp
        (((isOrderedPair_iff hZF p a b).mp hp).symm.trans
          ((isOrderedPair_iff hZF p c d).mp hq))
      obtain ⟨rfl, rfl⟩ := hab
      exact hx.trans hy.symm
    · exact False.elim (hbad ⟨a, b, hp⟩)
  · rcases hy with ⟨a, b, hp, _⟩ | ⟨_, hy⟩
    · exact False.elim (hbad ⟨a, b, hp⟩)
    · exact (empty_unique hZF hx).trans (empty_unique hZF hy).symm

theorem exists_unique_projection (hZF : ZFModel E) (right : Bool) (p : M) :
    ∃! x : M, Projection E right p x := by
  classical
  by_cases hshape : HasPairShape E p
  · obtain ⟨a, b, hp⟩ := hshape
    have hx : Projection E right p (if right then b else a) := Or.inl ⟨a, b, hp, rfl⟩
    exact ⟨_, hx, fun y hy => projection_unique hZF hy hx⟩
  · have hx : Projection E right p (empty hZF) :=
      Or.inr ⟨hshape, fun z => mem_empty hZF z⟩
    exact ⟨_, hx, fun y hy => projection_unique hZF hy hx⟩

noncomputable def project (hZF : ZFModel E) (right : Bool) (p : M) : M :=
  Classical.choose (exists_unique_projection hZF right p)

theorem project_spec (hZF : ZFModel E) (right : Bool) (p : M) :
    Projection E right p (project hZF right p) :=
  (Classical.choose_spec (exists_unique_projection hZF right p)).1

theorem projection_iff_eq (hZF : ZFModel E) (right : Bool) (p x : M) :
    Projection E right p x ↔ x = project hZF right p :=
  ⟨fun hx => projection_unique hZF hx (project_spec hZF right p),
    fun hx => hx.symm ▸ project_spec hZF right p⟩

@[simp] theorem project_orderedPair (hZF : ZFModel E) (right : Bool) (a b : M) :
    project hZF right (orderedPair hZF a b) = if right then b else a :=
  projection_unique hZF (project_spec hZF right _)
    (Or.inl ⟨a, b, (isOrderedPair_iff hZF _ a b).mpr rfl, rfl⟩)

theorem project_invalid (hZF : ZFModel E) (right : Bool) {p : M}
    (hbad : ¬ HasPairShape E p) : project hZF right p = empty hZF :=
  projection_unique hZF (project_spec hZF right p)
    (Or.inr ⟨hbad, fun z => mem_empty hZF z⟩)

/-- A vertex candidate uses the first component of the graph code. -/
def Contains (E : M → M → Prop) (A r v : M) : Prop :=
  ∃ V : M, Projection E false A V ∧ E v V ∧ E r v

/-- Slots `[A,r,v]`. -/
def containsFormula : Formula 3 :=
  ((projectionAt false 1 0).and ((Formula.member 3 0).and (Formula.member 2 3))).exists_

@[simp] theorem realize_containsFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E containsFormula env ↔ Contains E (env 0) (env 1) (env 2) := by
  simp only [containsFormula, realize_exists, realize_and, realize_projectionAt,
    Realize, Contains]
  rfl

def containsAt {n : ℕ} (A r v : Fin n) : Formula n :=
  containsFormula.rename (ternaryVars A r v)

@[simp] theorem realize_containsAt (E : M → M → Prop) {n : ℕ}
    (A r v : Fin n) (env : Fin n → M) :
    Realize E (containsAt A r v) env ↔ Contains E (env A) (env r) (env v) := by
  simp only [containsAt, realize_rename, realize_containsFormula]
  rfl

def UniqueContainer (E : M → M → Prop) (A r v : M) : Prop :=
  Contains E A r v ∧ ∀ w : M, Contains E A r w → w = v

def uniqueContainerFormula : Formula 3 :=
  containsFormula.and (.all ((containsAt 1 2 0).implies (Formula.equal 0 3)))

@[simp] theorem realize_uniqueContainerFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E uniqueContainerFormula env ↔ UniqueContainer E (env 0) (env 1) (env 2) := by
  simp only [uniqueContainerFormula, realize_and, realize_containsFormula,
    Realize, realize_containsAt, UniqueContainer]
  rfl

def uniqueContainerAt {n : ℕ} (A r v : Fin n) : Formula n :=
  uniqueContainerFormula.rename (ternaryVars A r v)

@[simp] theorem realize_uniqueContainerAt (E : M → M → Prop) {n : ℕ}
    (A r v : Fin n) (env : Fin n → M) :
    Realize E (uniqueContainerAt A r v) env ↔ UniqueContainer E (env A) (env r) (env v) := by
  simp only [uniqueContainerAt, realize_rename, realize_uniqueContainerFormula]
  rfl

def Recover (E : M → M → Prop) (A r v : M) : Prop :=
  UniqueContainer E A r v ∨ ((¬ ∃ w : M, UniqueContainer E A r w) ∧ IsEmpty E v)

/-- One total readout formula, slots `[A,r,v]`. -/
def recoverFormula : Formula 3 :=
  uniqueContainerFormula.or
    ((((uniqueContainerAt 1 2 0).exists_).neg).and (emptyAt 2))

@[simp] theorem realize_recoverFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E recoverFormula env ↔ Recover E (env 0) (env 1) (env 2) := by
  simp only [recoverFormula, realize_or, realize_uniqueContainerFormula,
    realize_neg, realize_exists, realize_and, realize_uniqueContainerAt,
    realize_emptyAt, Recover]
  rfl

def recoverAt {n : ℕ} (A r v : Fin n) : Formula n :=
  recoverFormula.rename (ternaryVars A r v)

@[simp] theorem realize_recoverAt (E : M → M → Prop) {n : ℕ}
    (A r v : Fin n) (env : Fin n → M) :
    Realize E (recoverAt A r v) env ↔ Recover E (env A) (env r) (env v) := by
  simp only [recoverAt, realize_rename, realize_recoverFormula]
  rfl

theorem recover_unique (hZF : ZFModel E) {A r v w : M}
    (hv : Recover E A r v) (hw : Recover E A r w) : v = w := by
  rcases hv with hv | ⟨hbad, hv⟩
  · rcases hw with hw | ⟨hbad, _⟩
    · exact hw.2 v hv.1
    · exact False.elim (hbad ⟨v, hv⟩)
  · rcases hw with hw | ⟨_, hw⟩
    · exact False.elim (hbad ⟨w, hw⟩)
    · exact (empty_unique hZF hv).trans (empty_unique hZF hw).symm

theorem exists_unique_recover (hZF : ZFModel E) (A r : M) :
    ∃! v : M, Recover E A r v := by
  classical
  by_cases hgood : ∃ v : M, UniqueContainer E A r v
  · obtain ⟨v, hv⟩ := hgood
    exact ⟨v, Or.inl hv, fun w hw => recover_unique hZF hw (Or.inl hv)⟩
  · have hv : Recover E A r (empty hZF) := Or.inr ⟨hgood, fun z => mem_empty hZF z⟩
    exact ⟨_, hv, fun w hw => recover_unique hZF hw hv⟩

noncomputable def recover (hZF : ZFModel E) (A r : M) : M :=
  Classical.choose (exists_unique_recover hZF A r)

theorem recover_spec (hZF : ZFModel E) (A r : M) : Recover E A r (recover hZF A r) :=
  (Classical.choose_spec (exists_unique_recover hZF A r)).1

theorem recover_eq_of_unique (hZF : ZFModel E) {A r v : M}
    (hv : UniqueContainer E A r v) : recover hZF A r = v :=
  recover_unique hZF (recover_spec hZF A r) (Or.inl hv)

theorem contains_iff (hZF : ZFModel E) (A r v : M) :
    Contains E A r v ↔ E v (project hZF false A) ∧ E r v := by
  constructor
  · rintro ⟨V, hV, hv, hr⟩
    exact ⟨(projection_iff_eq hZF false A V).mp hV ▸ hv, hr⟩
  · rintro ⟨hv, hr⟩
    exact ⟨project hZF false A, project_spec hZF false A, hv, hr⟩

theorem projection_iso {N : Type u} {F : N → N → Prop}
    (f : MembershipIso E F) (right : Bool) (p x : M) :
    Projection F right (f.toEquiv p) (f.toEquiv x) ↔ Projection E right p x := by
  have h := realize_iso f (projectionFormula right) (extend p (extend x Fin.elim0))
  exact (realize_projectionFormula F right _).symm.trans
    (h.trans (realize_projectionFormula E right _))

theorem recover_iso {N : Type u} {F : N → N → Prop}
    (f : MembershipIso E F) (A r v : M) :
    Recover F (f.toEquiv A) (f.toEquiv r) (f.toEquiv v) ↔ Recover E A r v := by
  have h := realize_iso f recoverFormula (extend A (extend r (extend v Fin.elim0)))
  exact (realize_recoverFormula F _).symm.trans (h.trans (realize_recoverFormula E _))

section ActualCopy

variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

local notation "F" => atomic hZF hAC I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG

@[simp] theorem graph_first (R C L : M) :
    project hQ false (copiedGraph hZF hAC I G hG R C L) = vertexSet hZF hAC I G hG := by
  simp only [copiedGraph, InternalGraphCopy.graphCode, project_orderedPair, Bool.false_eq_true,
    ↓reduceIte]

@[simp] theorem graph_edges (R C L : M) :
    project hQ false (project hQ true (copiedGraph hZF hAC I G hG R C L)) =
      copiedEdges hZF hAC I G hG R := by
  simp only [copiedGraph, InternalGraphCopy.graphCode, project_orderedPair,
    Bool.false_eq_true, ↓reduceIte]

@[simp] theorem graph_colors (R C L : M) :
    project hQ true (project hQ true (copiedGraph hZF hAC I G hG R C L)) =
      copiedColors hZF hAC I G hG C L := by
  simp only [copiedGraph, InternalGraphCopy.graphCode, project_orderedPair, ↓reduceIte]

theorem row_unique_container (R C L : M) {x i : M}
    (hx : E x I) (hi : E i (kappa hZF hAC)) :
    UniqueContainer EQ (copiedGraph hZF hAC I G hG R C L)
      (row hZF hAC I G hG x i) (vertex hZF hAC I G hG x) := by
  refine ⟨?_, ?_⟩
  · apply (contains_iff hQ _ _ _).mpr
    rw [graph_first]
    exact ⟨vertex_mem hZF hAC I G hG hx, row_mem_vertex hZF hAC I G hG x hi⟩
  · intro v hv
    have hv' := (contains_iff hQ _ _ _).mp hv
    rw [graph_first] at hv'
    obtain ⟨y, hy, rfl⟩ := (mem_vertexSet hZF hAC I G hG v).mp hv'.1
    have hyx := vertex_common_member hZF hAC G hG hy hx hv'.2
      (row_mem_vertex hZF hAC I G hG x hi)
    exact congrArg (vertex hZF hAC I G hG) hyx

theorem recover_row (R C L : M) {x i : M}
    (hx : E x I) (hi : E i (kappa hZF hAC)) :
    recover hQ (copiedGraph hZF hAC I G hG R C L) (row hZF hAC I G hG x i) =
      vertex hZF hAC I G hG x :=
  recover_eq_of_unique hQ (row_unique_container hZF hAC I G hG R C L hx hi)

/-- The generic-row parameter set is an actual quotient object. -/
noncomputable def rowSet : Q := union hQ (vertexSet hZF hAC I G hG)

theorem mem_rowSet (r : Q) :
    EQ r (rowSet hZF hAC I G hG) ↔
      ∃ x i : M, E x I ∧ E i (kappa hZF hAC) ∧ r = row hZF hAC I G hG x i := by
  rw [rowSet, mem_union hQ]
  constructor
  · rintro ⟨v, hv, hr⟩
    obtain ⟨x, hx, rfl⟩ := (mem_vertexSet hZF hAC I G hG v).mp hv
    obtain ⟨i, hi, heq⟩ := (member_vertex hZF hAC I G hG x r).mp hr
    exact ⟨x, i, hx, hi, heq⟩
  · rintro ⟨x, i, hx, hi, rfl⟩
    exact ⟨vertex hZF hAC I G hG x, vertex_mem hZF hAC I G hG hx,
      row_mem_vertex hZF hAC I G hG x hi⟩

theorem rowSet_unique_keys {r : Q} (hr : EQ r (rowSet hZF hAC I G hG)) :
    ∃ x i : M, E x I ∧ E i (kappa hZF hAC) ∧ r = row hZF hAC I G hG x i ∧
      ∀ y j : M, E y I → E j (kappa hZF hAC) →
        r = row hZF hAC I G hG y j → y = x ∧ j = i := by
  obtain ⟨x, i, hx, hi, hr⟩ := (mem_rowSet hZF hAC I G hG r).mp hr
  refine ⟨x, i, hx, hi, hr, ?_⟩
  intro y j hy hj hother
  exact (row_eq_iff hZF hAC G hG hy hj hx hi).mp (hother.symm.trans hr)

end ActualCopy

end Boffa.InternalGraphReadout
