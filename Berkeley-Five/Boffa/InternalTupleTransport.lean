import Boffa.InternalFiniteSequences
import Boffa.InternalWellOrdering

/-!
# Actual transport of all internally finite tuples

A first-order graph sends each internally finite function to its pointwise
image under a supplied actual function. Bijections induce actual bijections
between the full internal sequence sets, without external finite enumeration.
-/

namespace Boffa.InternalTupleTransport

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalFiniteSequences InternalWellOrdering

universe u
variable {M : Type u} {E : M → M → Prop}

def TupleImage (E : M → M → Prop) (f s t : M) : Prop :=
  ∀ i y : M, Rel E t i y ↔ ∃ x : M, Rel E s i x ∧ Rel E f x y

/-- Slots `[s,t,f]`. The two universal variables are tuple index and value. -/
def tupleFormula : Formula 3 :=
  .all (.all ((relAt 3 1 0).iff
    (((relAt 3 2 0).and (relAt 5 0 1)).exists_)))

@[simp] theorem realize_tupleFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E tupleFormula env ↔ TupleImage E (env 2) (env 0) (env 1) := by
  simp only [tupleFormula, Realize, realize_iff, realize_exists, realize_and,
    realize_relAt, TupleImage]
  rfl

theorem image_compose (hZF : ZFModel E) {s f n A B : M}
    (hs : IsFunction E s n A) (hf : IsFunction E f A B) :
    TupleImage E f s (compose hZF s f n B) :=
  fun i y => rel_compose hZF hs.1.1 hf.1.1 i y

theorem exists_image (hZF : ZFModel E) {f A B s : M}
    (hf : IsFunction E f A B) (hs : IsFiniteSequence E s A) :
    ∃ t : M, IsFiniteSequence E t B ∧ TupleImage E f s t := by
  obtain ⟨n, hn, hsn⟩ := hs
  exact ⟨compose hZF s f n B,
    ⟨n, hn, function_compose hZF hsn hf⟩, image_compose hZF hsn hf⟩

theorem image_unique (hZF : ZFModel E) {f s t t' B C : M}
    (ht : IsFiniteSequence E t B) (ht' : IsFiniteSequence E t' C)
    (himage : TupleImage E f s t) (himage' : TupleImage E f s t') : t = t' := by
  obtain ⟨n, _, htn⟩ := ht
  obtain ⟨m, _, ht'm⟩ := ht'
  exact graph_ext hZF htn.1.1 ht'm.1.1
    (fun i y => (himage i y).trans (himage' i y).symm)

noncomputable def tupleMap (hZF : ZFModel E) (f A B : M) : M :=
  graph hZF tupleFormula (fun _ : Fin 1 => f)
    (finiteSequences hZF A) (finiteSequences hZF B)

theorem rel_tupleMap (hZF : ZFModel E) (f A B s t : M) :
    Rel E (tupleMap hZF f A B) s t ↔
      IsFiniteSequence E s A ∧ IsFiniteSequence E t B ∧ TupleImage E f s t := by
  rw [tupleMap, rel_graph, mem_finiteSequences hZF A s, mem_finiteSequences hZF B t,
    realize_tupleFormula]
  rfl

theorem tupleMap_function (hZF : ZFModel E) {f A B : M}
    (hf : IsFunction E f A B) :
    IsFunction E (tupleMap hZF f A B) (finiteSequences hZF A) (finiteSequences hZF B) := by
  apply graph_function_of_unique hZF tupleFormula (fun _ : Fin 1 => f)
  intro s hs
  obtain ⟨t, ht, himage⟩ := exists_image hZF hf ((mem_finiteSequences hZF A s).mp hs)
  refine ⟨t, ⟨(mem_finiteSequences hZF B t).mpr ht,
    (realize_tupleFormula E _).mpr himage⟩, ?_⟩
  intro t' ht'
  exact image_unique hZF ((mem_finiteSequences hZF B t').mp ht'.1) ht
    ((realize_tupleFormula E _).mp ht'.2) himage

theorem image_injective (hZF : ZFModel E) {f A B s s' t : M}
    (hf : IsInjection E f A B) (hs : IsFiniteSequence E s A)
    (hs' : IsFiniteSequence E s' A)
    (himage : TupleImage E f s t) (himage' : TupleImage E f s' t) : s = s' := by
  obtain ⟨n, _, hsn⟩ := hs
  obtain ⟨m, _, hs'm⟩ := hs'
  apply graph_ext hZF hsn.1.1 hs'm.1.1
  intro i x
  constructor
  · intro hix
    obtain ⟨y, hxy⟩ := hf.1.2 x (rel_typed hZF hsn.1.1 hix).2
    obtain ⟨x', hix', hx'y⟩ := (himage' i y).mp ((himage i y).mpr ⟨x, hix, hxy⟩)
    exact (hf.2 x' x y hx'y hxy) ▸ hix'
  · intro hix
    obtain ⟨y, hxy⟩ := hf.1.2 x (rel_typed hZF hs'm.1.1 hix).2
    obtain ⟨x', hix', hx'y⟩ := (himage i y).mp ((himage' i y).mpr ⟨x, hix, hxy⟩)
    exact (hf.2 x' x y hx'y hxy) ▸ hix'

theorem tupleMap_injection (hZF : ZFModel E) {f A B : M}
    (hf : IsInjection E f A B) :
    IsInjection E (tupleMap hZF f A B) (finiteSequences hZF A) (finiteSequences hZF B) := by
  refine ⟨tupleMap_function hZF hf.1, ?_⟩
  intro s s' t hst hs't
  have hs := (rel_tupleMap hZF f A B s t).mp hst
  have hs' := (rel_tupleMap hZF f A B s' t).mp hs't
  exact image_injective hZF hf hs.1 hs'.1 hs.2.2 hs'.2.2

theorem exists_preimage (hZF : ZFModel E) {f A B t : M}
    (hf : IsBijection E f A B) (ht : IsFiniteSequence E t B) :
    ∃ s : M, IsFiniteSequence E s A ∧ TupleImage E f s t := by
  have hi := inverse_bijection hZF hf
  obtain ⟨s, hs, his⟩ := exists_image hZF hi.1.1 ht
  obtain ⟨n, _, htn⟩ := ht
  refine ⟨s, hs, ?_⟩
  intro i y
  constructor
  · intro hiy
    obtain ⟨x, hyx⟩ := hi.1.1.2 y (rel_typed hZF htn.1.1 hiy).2
    exact ⟨x, (his i x).mpr ⟨y, hiy, hyx⟩,
      (rel_inverse hZF hf.1.1.1.1 y x).mp hyx⟩
  · rintro ⟨x, hix, hxy⟩
    obtain ⟨y', hiy', hy'x⟩ := (his i x).mp hix
    have hxy' := (rel_inverse hZF hf.1.1.1.1 y' x).mp hy'x
    exact (hf.1.1.1.2 x y' y hxy' hxy) ▸ hiy'

theorem tupleMap_bijection (hZF : ZFModel E) {f A B : M}
    (hf : IsBijection E f A B) :
    IsBijection E (tupleMap hZF f A B) (finiteSequences hZF A) (finiteSequences hZF B) := by
  refine ⟨tupleMap_injection hZF hf.1, ?_⟩
  intro t ht
  have ht' := (mem_finiteSequences hZF B t).mp ht
  obtain ⟨s, hs, himage⟩ := exists_preimage hZF hf ht'
  exact ⟨s, (rel_tupleMap hZF f A B s t).mpr ⟨hs, ht', himage⟩⟩

end Boffa.InternalTupleTransport
