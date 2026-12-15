import Boffa.BerkeleyRanks
import Boffa.BerkeleyPreservation
import Boffa.InternalGraphNeighborhoods

/-! The internal graph of §3. The sequence codomain is the smaller
Berkeley cardinal. All predicates refer to sets of the membership model. -/
namespace Berkeley.WGraph
open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOmega InternalOrdinals InternalCardinals InternalWellOrdering
  InternalCumulativeHierarchy InternalSequenceOrder SequenceCompactness
  InternalStageMatching InternalVertexStage InternalFiniteSets InternalGraphNeighborhoods

variable {M : Type} {E : M → M → Prop} (hz : ZFModel E)

def CutLevel (δ ξ V : M) : Prop :=
  ∃ γ, Ranks.RankCut hz δ ξ (empty hz) γ ∧ IsLevel E γ V

def AtLevel (δ s i V : M) : Prop :=
  ∃ ξ, Rel E s i ξ ∧ CutLevel hz δ ξ V

def Compatible (δ c d : M) : Prop :=
  ∃ u a v b tu tv, IsOrderedPair E c u a ∧ IsOrderedPair E d v b ∧
    IsFunction E tu (omega hz) δ ∧ IsFunction E tv (omega hz) δ ∧
    Tail E hz u tu ∧ Tail E hz v tv ∧ PointwiseLE E u tv ∧ PointwiseLE E v tu

def tailAt {n} (u t w : Fin n) : Formula n :=
  .all (.implies (.member 0 w.succ)
    (.all (.implies (successorAt 0 1)
      (.all (.iff (relAt t.succ.succ.succ 2 0) (relAt u.succ.succ.succ 1 0))))))

theorem tail_spec {n} (u t w : Fin n) (e : Fin n → M) (hw : e w = omega hz) :
    Realize E (tailAt u t w) e ↔ Tail E hz (e u) (e t) := by
  simp only [tailAt, Realize, realize_successorAt, realize_iff, realize_relAt,
    isSuccessor_iff hz]
  change (∀ i, E i (e w) → ∀ j, j = succ hz i →
    ∀ y, Rel E (e t) i y ↔ Rel E (e u) j y) ↔ _
  rw [hw]
  exact ⟨fun h i y hi => h i hi _ rfl y,fun h i hi j he y => he.symm ▸ h i y hi⟩

def compFormula : Formula 4 :=
  ((orderedPairAt 6 5 4).and ((orderedPairAt 7 3 2).and
    ((functionFormula.rename (ternaryVars 1 8 9)).and
    ((functionFormula.rename (ternaryVars 0 8 9)).and
    ((tailAt 5 1 8).and ((tailAt 3 0 8).and
    ((pointwiseFormula.rename (binaryVars 5 0)).and
      (pointwiseFormula.rename (binaryVars 3 1))))))))).exists_.exists_.exists_.exists_.exists_.exists_

noncomputable def compatibilityδ (δ C : M) : M :=
  graph hz compFormula (params2 (omega hz) δ) C C

theorem rel_compatibilityδ (δ C c d : M) :
    Rel E (compatibilityδ hz δ C) c d ↔ E c C ∧ E d C ∧ Compatible hz δ c d := by
  rw [compatibilityδ,rel_graph hz]
  simp only [compFormula,realize_exists,realize_and,realize_orderedPairAt,realize_rename,
    realize_functionFormula,realize_pointwise]
  unfold Compatible
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  repeat
    apply exists_congr
    intro
  rw [tail_spec hz _ _ _ _ (by rfl),tail_spec hz _ _ _ _ (by rfl)]
  rfl

theorem symmetricδ (δ C : M) : Symmetric (Rel E (compatibilityδ hz δ C)) := by
  intro c d
  rw [rel_compatibilityδ,rel_compatibilityδ]
  rintro ⟨hc,hd,u,a,v,b,tu,tv,h₁,h₂,hu,hv,ht,ht',h,h'⟩
  exact ⟨hd,hc,v,b,u,a,tv,tu,h₂,h₁,hv,hu,ht',ht,h',h⟩

structure Data (δ S θ D I C f : M) : Prop where
  cardinal : IsCardinal E δ
  above : E (omega hz) δ
  sequences : Sequences E hz δ S
  theta : Ranks.RankCut hz δ δ (empty hz) θ
  level : IsLevel E θ D
  colors : ∀ c, E c C ↔ ∃ u d V, IsOrderedPair E c u d ∧ E u S ∧
    AtLevel hz δ u (succ hz (empty hz)) V ∧ E d V
  K : GraphContext hz I C (compatibilityδ hz δ C) f
  vertices : Subset E I D
  homogeneous : ∀ {p A B : M}, PartialIso E I p → IsBijection E p A B →
    Enumerated E (omega hz) A → Enumerated E (omega hz) B →
    ∃ g, InternalDisplacement.Automorphism E I (edgeGraph hz I) (colorGraph hz I C) g ∧
      Subset E p g

end Berkeley.WGraph
