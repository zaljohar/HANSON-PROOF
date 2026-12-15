import Boffa.BerkeleyWNamesGraph
import Boffa.BerkeleyWBoard

/-! Lemma 8 stated for both test domains. The pullback for an arbitrary
name is proved as a trace, so no subset premise is necessary in the second
conclusion. The intermediate graph of the copying operation lives in W[H]. -/
namespace Berkeley.WNames
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalNameOperations InternalCheckNames InternalSetNames
  InternalWellOrdering GroundPoset GroundNameMap ForcingSymmetry InternalFiniteSequences
  InternalDisplacement WCode Support

noncomputable section
variable {M : Type} {E : M → M → Prop} (d : Symmetric.System E)
  {I R B A D : M} (ac : Action d I R B) (c : Copies d I R B)
  (u : Fiber d I R B A)

def pointIndex : DefinableNames d.code
    (fun a : Domain E A => d.opName (checked d a.val) (point d c u a)) where
  arity := 3
  graph := ((checkAt 2 1 4).and ((relAt 5 2 0).and
    (orderedPairCodeAt 3 1 0 6))).exists_.exists_
  params := extend d.top.val (params2 (nameGraph d (c.definable u.shape)) (singleton d.zf d.top.val))
  graph_iff a v := by
    simp only [realize_exists,realize_and,realize_checkAt,realize_relAt,
      realize_orderedPairCodeAt,isCheck_iff_eq d.zf,isOrderedPairCode_iff_eq d.zf]
    change (∃ x y, x = check d.zf d.top.val a.val ∧ Rel E (nameGraph d (c.definable u.shape)) a.val y ∧
      v = orderedPairCode d.zf (singleton d.zf d.top.val) x y) ↔ _
    constructor
    · rintro ⟨x,y,rfl,hy,rfl⟩
      rw [(nameGraph_spec d (c.definable u.shape) a y).mp hy]
      rfl
    · intro h
      exact ⟨_,_,rfl,(nameGraph_spec d (c.definable u.shape) a _).mpr rfl,h⟩

theorem full_point_index :
    ∃ f : d.W, IsBijection d.F f (d.incl (d.old A)) (d.incl (d.cl (copiesOf d ac c u))) ∧
      ∀ a : Domain E A, Rel d.F f (d.incl (d.old a.val)) (d.incl (d.cl (point d c u a))) := by
  have hV := cover d ac c u
  obtain ⟨f,hf⟩ := full_image d (pointIndex d c u)
  have mem (z : d.W) : d.F z f ↔ ∃ a : Domain E A,
      z = orderedPair (fullZF d) (d.incl (d.old a.val)) (d.incl (d.cl (point d c u a))) := by
    rw [hf]
    apply exists_congr
    intro a
    rw [d.opName_value]
    have he : d.incl (orderedPair d.zfModel (d.old a.val) (d.cl (point d c u a))) =
        orderedPair (fullZF d) (d.incl (d.old a.val)) (d.incl (d.cl (point d c u a))) :=
      (intoFull d).map_orderedPair d.zfModel (fullZF d) _ _
    exact iff_of_eq (congrArg (z = ·) he)
  have rel (x y : d.W) : Rel d.F f x y ↔
      ∃ a : Domain E A, x = d.incl (d.old a.val) ∧ y = d.incl (d.cl (point d c u a)) := by
    rw [rel_iff_mem_orderedPair (fullZF d),mem]
    simp only [orderedPair_eq_iff (fullZF d)]
  refine ⟨f,⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,fun a => (rel _ _).mpr ⟨a,rfl,rfl⟩⟩
  · intro z hz
    obtain ⟨a,rfl⟩ := (mem z).mp hz
    exact ⟨_,(d.incl_mem _ _).mpr ((d.old_mem _ _).mpr a.property),
      _,(d.incl_mem _ _).mpr ((hV _).mpr ⟨a,rfl⟩),(isOrderedPair_iff (fullZF d) _ _ _).mpr rfl⟩
  · intro x y z hy hz
    obtain ⟨a,rfl,rfl⟩ := (rel _ _).mp hy
    obtain ⟨b,he,rfl⟩ := (rel _ _).mp hz
    obtain rfl : a = b := Subtype.ext (d.old_injective (d.inj he))
    rfl
  · intro x hx
    obtain ⟨u,rfl⟩ := d.transitive _ _ hx
    obtain ⟨a,ha,rfl⟩ := (d.mem_old _ _).mp ((d.incl_mem _ _).mp hx)
    exact ⟨_,(rel _ _).mpr ⟨⟨a,ha⟩,rfl,rfl⟩⟩
  · intro x y z hx hy
    obtain ⟨a,rfl,rfl⟩ := (rel _ _).mp hx
    obtain ⟨b,rfl,he⟩ := (rel _ _).mp hy
    obtain rfl : a = b := Subtype.ext (c.injective (d.inj he))
    rfl
  · intro y hy
    obtain ⟨u,rfl⟩ := d.transitive _ _ hy
    obtain ⟨a,rfl⟩ := (hV u).mp ((d.incl_mem _ _).mp hy)
    exact ⟨_,(rel _ _).mpr ⟨a,rfl,rfl⟩⟩

include ac in
theorem lemma_eight (hne : ∃ i, E i I) (w : Windows d D I R B) (hA : Subset E A D) :
    NoNew (inclusion d) D ∧
    ∀ Z, ∃ Y t, Subset E Y A ∧ IsFiniteSequence E t I ∧
      (∀ x : Domain E A, E x.val Y ↔ d.R (d.cl (point d c u x)) Z) ∧
      ∀ g, Automorphism E I R B g → (∀ n i, Rel E t n i → Rel E g i i) →
        ∀ x y, E x Y → E y A → Moves d.zf g x y → E y Y := by
  refine ⟨no_new_of_local d D (fun z =>
    ⟨protectedCheck d (Classical.choice (choose_protected d ac hne w z))⟩),?_⟩
  intro Z
  obtain ⟨z,rfl⟩ := d.onto Z
  obtain ⟨v⟩ := choose_protected d ac hne w z
  let l := protectedCopy d c v u hA
  obtain ⟨Y,hY,h,inv⟩ :=
    ground_pullback d.zf d.representation (c.definable u.shape) d.gen l.moves l.decides
  exact ⟨Y,v.c,hY,v.finite,h,supports_set d c v u Y hY inv⟩

end
end Berkeley.WNames
