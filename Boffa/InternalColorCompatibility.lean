import Boffa.InternalColors

namespace Boffa.InternalColors

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOmega InternalOmegaSquared InternalRelationOperations InternalSequenceOrder
  SequenceCompactness InternalOrderTypes InternalChoice

universe u
variable {M : Type u} {E : M → M → Prop}

def CompatibleIndices (E : M → M → Prop) (hz : ZFModel E) (u v : M) : Prop :=
  ∃ tu tv, IsFunction E u (omega hz) (omega hz) ∧ IsFunction E v (omega hz) (omega hz) ∧
    IsFunction E tu (omega hz) (omega hz) ∧ IsFunction E tv (omega hz) (omega hz) ∧
    Increasing E u ∧ Increasing E v ∧ Tail E hz u tu ∧ Tail E hz v tv ∧
    PointwiseLE E u tv ∧ PointwiseLE E v tu

def compatibleIndicesFormula : Formula 2 :=
  ((tailPair.rename (binaryVars 2 1)).and ((tailPair.rename (binaryVars 3 0)).and
    ((pointwiseFormula.rename (binaryVars 2 0)).and (pointwiseFormula.rename (binaryVars 3 1))))).exists_.exists_

theorem realize_compatibleIndices (hz : ZFModel E) (a : Fin 2 → M) :
    Realize E compatibleIndicesFormula a ↔ CompatibleIndices E hz (a 0) (a 1) := by
  simp only [compatibleIndicesFormula,realize_exists,realize_and,realize_rename,
    tail_spec,realize_pointwise]
  change (∃ tu tv,
    (∃ o, IsOmegaSet E o ∧ IsFunction E (a 0) o o ∧ IsFunction E tu o o ∧
      Increasing E (a 0) ∧ ∀ i, E i o → ∀ j, IsSuccessor E j i →
        ∀ y, Rel E tu i y ↔ Rel E (a 0) j y) ∧
    (∃ o, IsOmegaSet E o ∧ IsFunction E (a 1) o o ∧ IsFunction E tv o o ∧
      Increasing E (a 1) ∧ ∀ i, E i o → ∀ j, IsSuccessor E j i →
        ∀ y, Rel E tv i y ↔ Rel E (a 1) j y) ∧
    PointwiseLE E (a 0) tv ∧ PointwiseLE E (a 1) tu) ↔ _
  simp only [omegaSet_iff_eq hz,exists_eq_left,isSuccessor_iff hz,forall_eq',CompatibleIndices,Tail]
  constructor
  · rintro ⟨tu,tv,⟨hu,htu,hi,ht⟩,⟨hv,htv,hj,ht'⟩,h₁,h₂⟩
    exact ⟨tu,tv,hu,hv,htu,htv,hi,hj,fun i y hi' => ht i hi' _ rfl y,fun i y hi' => ht' i hi' _ rfl y,h₁,h₂⟩
  · rintro ⟨tu,tv,hu,hv,htu,htv,hi,hj,ht,ht',h₁,h₂⟩
    exact ⟨tu,tv,⟨hu,htu,hi,fun i hi' _ he y => he.symm ▸ ht i y hi'⟩,⟨hv,htv,hj,fun i hi' _ he y => he.symm ▸ ht' i y hi'⟩,h₁,h₂⟩

theorem compatible_symmetric (hz : ZFModel E) {u v : M} (h : CompatibleIndices E hz u v) :
    CompatibleIndices E hz v u := by
  obtain ⟨tu,tv,hu,hv,htu,htv,hi,hj,ht,ht',h₁,h₂⟩ := h
  exact ⟨tv,tu,hv,hu,htv,htu,hj,hi,ht',ht,h₂,h₁⟩

def CompatibleColors (E : M → M → Prop) (hz : ZFModel E) (c d : M) : Prop :=
  ∃ u a v b, IsOrderedPair E c u a ∧ IsOrderedPair E d v b ∧ CompatibleIndices E hz u v

def compatibleColorsFormula : Formula 2 :=
  ((orderedPairAt 4 3 2).and ((orderedPairAt 5 1 0).and
    (compatibleIndicesFormula.rename (binaryVars 3 1)))).exists_.exists_.exists_.exists_

theorem realize_compatibleColors (hz : ZFModel E) (a : Fin 2 → M) :
    Realize E compatibleColorsFormula a ↔ CompatibleColors E hz (a 0) (a 1) := by
  simp only [compatibleColorsFormula,realize_exists,realize_and,realize_orderedPairAt,realize_rename,
    realize_compatibleIndices hz]
  rfl

noncomputable def compatibility (hz : ZFModel E) (C : M) : M :=
  graph hz compatibleColorsFormula Fin.elim0 C C

theorem rel_compatibility (hz : ZFModel E) (C c d : M) :
    Rel E (compatibility hz C) c d ↔ E c C ∧ E d C ∧ CompatibleColors E hz c d := by
  rw [compatibility,rel_graph hz,realize_compatibleColors hz]
  rfl

theorem compatibility_symmetric (hz : ZFModel E) (C : M) :
    Symmetric (Rel E (compatibility hz C)) := by
  intro c d
  rw [rel_compatibility hz,rel_compatibility hz]
  rintro ⟨hc,hd,u,a,v,b,h₁,h₂,h⟩
  exact ⟨hd,hc,v,b,u,a,h₂,h₁,compatible_symmetric hz h⟩

end Boffa.InternalColors
