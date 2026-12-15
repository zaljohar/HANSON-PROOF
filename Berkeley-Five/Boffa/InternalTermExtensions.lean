import Boffa.InternalTermEvaluation

/-!
# Prefix stability and appending actual term instructions

Graph inclusion of valid programs implies inclusion of their actual
domains and exact prefix equality. Their complete evaluation histories
therefore agree on every old internal position. Appending a leaf or an
application gives the indicated actual value at the new final node.
-/

namespace Boffa.InternalTermExtensions

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFiniteSequences InternalOrdinals InternalOmega InternalFormulaCodes
  InternalFunctionUpdates InternalFunctionRestrictions InternalUnboundedFunctions
  InternalTermValues InternalTermEvaluation

universe u
variable {M : Type u} {E : M → M → Prop}

theorem functionOn_domain_subset (hZF : ZFModel E) {p q n m : M}
    (hp : IsFunctionOn E p n) (hq : IsFunctionOn E q m) (hpq : Subset E p q) :
    Subset E n m := by
  intro i hi
  obtain ⟨c, hic⟩ := hp.2.2 i hi
  exact functionOn_typed hZF hq (rel_mono hpq hic)

theorem program_domain_subset (hZF : ZFModel E) {B p q n m : M}
    (hp : InternalTermInstructions.IsProgram E B p n)
    (hq : InternalTermInstructions.IsProgram E B q m) (hpq : Subset E p q) :
    Subset E n m := functionOn_domain_subset hZF hp.2.1 hq.2.1 hpq

theorem functionOn_prefix (hZF : ZFModel E) {p q n m : M}
    (hp : IsFunctionOn E p n) (hq : IsFunctionOn E q m) (hpq : Subset E p q) :
    IsRestriction E p q n := by
  obtain ⟨T, hpT⟩ := functionOn_bound hZF hp
  obtain ⟨U, hqU⟩ := functionOn_bound hZF hq
  exact (isRestriction_iff_eq hZF p q n).mpr
    (restrict_eq_of_extension hZF hpT hqU.1 hpq).symm

theorem program_prefix (hZF : ZFModel E) {B p q n m : M}
    (hp : InternalTermInstructions.IsProgram E B p n)
    (hq : InternalTermInstructions.IsProgram E B q m) (hpq : Subset E p q) :
    IsRestriction E p q n := functionOn_prefix hZF hp.2.1 hq.2.1 hpq

theorem evaluation_prefix (hZF : ZFModel E) {A B p q n m f g : M}
    (hf : IsEvaluation E A B p n f) (hg : IsEvaluation E A B q m g)
    (hpq : Subset E p q) : IsRestriction E f g n := by
  apply (isRestriction_iff_eq hZF f g n).mpr
  exact InternalProgramEvaluation.evaluation_prefix_eq hZF
    (InternalTermInstructions.program_ordinal hZF hf.1)
    (program_domain_subset hZF hf.1 hg.1 hpq)
    (program_prefix hZF hf.1 hg.1 hpq) (totalOnProgram hZF A hf.1) hf.2 hg.2

theorem evaluation_subset (hZF : ZFModel E) {A B p q n m f g : M}
    (hf : IsEvaluation E A B p n f) (hg : IsEvaluation E A B q m g)
    (hpq : Subset E p q) : Subset E f g :=
  restriction_subset (evaluation_prefix hZF hf hg hpq)

theorem nodeValue_mono (hZF : ZFModel E) {A B p q n m i x : M}
    (hp : InternalTermInstructions.IsProgram E B p n)
    (hq : InternalTermInstructions.IsProgram E B q m) (hpq : Subset E p q)
    (hx : NodeValue E A B p n i x) : NodeValue E A B q m i x := by
  obtain ⟨f, hf, hix⟩ := hx
  obtain ⟨g, hg, _⟩ := exists_unique_evaluation hZF A hq
  exact ⟨g, hg, rel_mono (evaluation_subset hZF hf hg hpq) hix⟩

theorem nodeValue_prefix_iff (hZF : ZFModel E) {A B p q n m i x : M}
    (hp : InternalTermInstructions.IsProgram E B p n)
    (hq : InternalTermInstructions.IsProgram E B q m) (hpq : Subset E p q)
    (hi : E i n) : NodeValue E A B p n i x ↔ NodeValue E A B q m i x := by
  obtain ⟨f, hf, _⟩ := exists_unique_evaluation hZF A hp
  obtain ⟨g, hg, _⟩ := exists_unique_evaluation hZF A hq
  rw [nodeValue_iff_rel hZF hf, nodeValue_iff_rel hZF hg,
    rel_of_isRestriction hZF (evaluation_prefix hZF hf hg hpq)]
  exact and_iff_left hi

theorem empty_evaluation (hZF : ZFModel E) (A B : M) :
    IsEvaluation E A B (empty hZF) (empty hZF) (empty hZF) :=
  ⟨InternalTermInstructions.empty_program hZF B,
    InternalProgramEvaluation.evaluation_empty hZF operationFormula (parameters A B)⟩

theorem append_evaluation (hZF : ZFModel E) {A B p n f inst z : M}
    (hf : IsEvaluation E A B p n f) (hi : InternalTermInstructions.ValidAt E B n inst)
    (hz : StepValue E A B inst f z) :
    IsEvaluation E A B (update hZF p n inst) (succ hZF n) (update hZF f n z) :=
  ⟨InternalTermInstructions.append_program hZF hf.1 hi,
    InternalProgramEvaluation.evaluation_update hZF
      (InternalTermInstructions.program_ordinal hZF hf.1) hf.2
      ((operation_iff A B inst f z).mpr hz)⟩

theorem append_leaf_evaluation (hZF : ZFModel E) {A B p n f x : M}
    (hf : IsEvaluation E A B p n f) (hx : E x B) :
    IsEvaluation E A B (update hZF p n (InternalTermInstructions.leaf hZF x))
      (succ hZF n) (update hZF f n x) :=
  append_evaluation hZF hf
    (Or.inl ⟨x, InternalTermInstructions.leaf_spec hZF x, hx⟩)
    (Or.inl ⟨x, InternalTermInstructions.leaf_spec hZF x, hx, rfl⟩)

theorem append_leaf_nodeValue (hZF : ZFModel E) (A : M) {B p n x : M}
    (hp : InternalTermInstructions.IsProgram E B p n) (hx : E x B) :
    NodeValue E A B (update hZF p n (InternalTermInstructions.leaf hZF x))
      (succ hZF n) n x := by
  obtain ⟨f, hf, _⟩ := exists_unique_evaluation hZF A hp
  exact ⟨update hZF f n x, append_leaf_evaluation hZF hf hx,
    rel_update_at hZF f n x⟩

theorem append_apply_evaluation (hZF : ZFModel E) {A B p n f α e r s z : M}
    (hf : IsEvaluation E A B p n f) (hα : IsOrdinal E α) (he : IsCode E e)
    (hr : IsFiniteSequence E r n) (hs : Values E f r s)
    (hz : InternalDefinableOperation.Value E A α e s z) :
    IsEvaluation E A B (update hZF p n (InternalTermInstructions.apply hZF α e r))
      (succ hZF n) (update hZF f n z) :=
  append_evaluation hZF hf
    (Or.inr ⟨α, e, r, InternalTermInstructions.apply_spec hZF α e r, hα, he, hr⟩)
    (Or.inr ⟨α, e, r, s, InternalTermInstructions.apply_spec hZF α e r, hs, hz⟩)

theorem append_apply_nodeValue (hZF : ZFModel E) {A B p n f α e r s z : M}
    (hf : IsEvaluation E A B p n f) (hα : IsOrdinal E α) (he : IsCode E e)
    (hr : IsFiniteSequence E r n) (hs : Values E f r s)
    (hz : InternalDefinableOperation.Value E A α e s z) :
    NodeValue E A B (update hZF p n (InternalTermInstructions.apply hZF α e r))
      (succ hZF n) n z :=
  ⟨update hZF f n z, append_apply_evaluation hZF hf hα he hr hs hz,
    rel_update_at hZF f n z⟩

end Boffa.InternalTermExtensions
