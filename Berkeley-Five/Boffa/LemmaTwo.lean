import Boffa.InternalDisplacement

/-!
# Ground pullbacks with internally finite support

This proves the support argument uniformly for ground colored graphs.
A domain picked out by the color has constant membership on equal colors.
The group consists of actual ground bijections preserving edges and colors.
The subset may be replaced by any hierarchy member, since only its trace on
the copied tuples matters. Neither a fixed output name nor an external
enumeration of an internally finite object occurs in the proof.
-/
namespace Boffa.LemmaTwo
open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFiniteSequences InternalTupleTransport InternalChoice InternalRankReservoir
  InternalFullNameDecisions GenericQuotient InternalCopiedGraph InternalCopiedTuples
  InternalNoNewSubsets InternalSupportCondition InternalSupportComparison
  InternalDisplacement InternalConstructibleClass InternalWellOrdering
  InternalRelationOperations InternalFunctionRestrictions InternalRowIndexFootprint

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Includes all domains cut out by a predicate on the original colors. -/
def ColorDomain (E : M → M → Prop) (I B U : M) : Prop :=
  ∀ x y, E x I → E y I → (∀ d, Rel E B y d ↔ Rel E B x d) → (E x U ↔ E y U)

theorem domain_of_colors {I B U : M} {Q : M → Prop}
    (spec : ∀ x, E x I → (E x U ↔ ∃ d, Rel E B x d ∧ Q d)) :
    ColorDomain E I B U := by
  intro x y hx hy eq
  rw [spec x hx,spec y hy]
  exact exists_congr fun d => and_congr_left (fun _ => (eq d).symm)

noncomputable def onDomain (hZF : ZFModel E) (g U : M) : M :=
  graph hZF (n := 1) (relAt 2 0 1) (extend g Fin.elim0) U U

theorem onDomain_spec (hZF : ZFModel E) (g U x y : M) :
    Rel E (onDomain hZF g U) x y ↔ E x U ∧ E y U ∧ Rel E g x y := by
  rw [onDomain,rel_graph,realize_relAt]
  rfl

theorem onDomain_bijection (hZF : ZFModel E) {I R B U g : M}
    (hui : Subset E U I) (hu : ColorDomain E I B U) (hg : Automorphism E I R B g) :
    IsBijection E (onDomain hZF g U) U U := by
  have f := hg.1.1.1
  have hs := onDomain_spec hZF g U
  have e : ∀ x y, Rel E g x y → (E x U ↔ E y U) := by
    intro x y h
    obtain ⟨hx,hy⟩ := rel_typed hZF f.1.1 h
    exact hu x y hx hy (fun d => hg.2.2 x y d h)
  refine ⟨⟨⟨⟨graph_relation hZF _ _ _ _,?_⟩,?_⟩,?_⟩,?_⟩
  · exact fun x y z a b => f.1.2 x y z ((hs _ _).mp a).2.2 ((hs _ _).mp b).2.2
  · intro x hx
    obtain ⟨y,h⟩ := f.2 x (hui x hx)
    exact ⟨y,(hs x y).mpr ⟨hx,(e x y h).mp hx,h⟩⟩
  · exact fun x y z a b => hg.1.1.2 x y z ((hs _ _).mp a).2.2 ((hs _ _).mp b).2.2
  · intro y hy
    obtain ⟨x,h⟩ := hg.1.2 y (hui y hy)
    exact ⟨x,(hs x y).mpr ⟨(e x y h).mpr hy,hy,h⟩⟩

/-- Direct image of the actual set Y under coordinatewise application of g. -/
noncomputable def tupleImage (hZF : ZFModel E) (U g Y : M) : M :=
  range hZF (restrict hZF (tupleMap hZF (onDomain hZF g U) U U) Y)
    (finiteSequences hZF U)

theorem tupleImage_eq (hZF : ZFModel E) {U g Y : M}
    (hY : Subset E Y (finiteSequences hZF U))
    (hg : IsBijection E (onDomain hZF g U) U U)
    (h : ∀ u v, IsFiniteSequence E u U → IsFiniteSequence E v U →
      TupleImage E (onDomain hZF g U) u v → (E u Y ↔ E v Y)) :
    tupleImage hZF U g Y = Y := by
  apply hZF.extensionality
  intro v
  rw [tupleImage,mem_range hZF v _ _]
  constructor
  · rintro ⟨_,u,hu⟩
    obtain ⟨ht,hy⟩ := (rel_restrict hZF _ _ _ _).mp hu
    obtain ⟨hs,hv,hi⟩ := (rel_tupleMap hZF _ _ _ _ _).mp ht
    exact (h u v hs hv hi).mp hy
  · intro hy
    have hv := (mem_finiteSequences hZF _ _).mp (hY v hy)
    obtain ⟨u,hs,hi⟩ := exists_preimage hZF hg hv
    exact ⟨hY v hy,u,(rel_restrict hZF _ _ _ _).mpr
      ⟨(rel_tupleMap hZF _ _ _ _ _).mpr ⟨hs,hv,hi⟩,(h u v hs hv hi).mpr hy⟩⟩

variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)
local notation "EQ" => relation (atomic hZF hAC I) G hG.filter
local notation "j" => embedding hZF hAC I G hG

/-- Manuscript Lemma 2 for any color-defined domain in the rank reservoir. -/
theorem ground_pullback_finite_support [Countable M] {R B L U : M}
    (hB : IsRelation E B I L) (hui : Subset E U I) (hud : Subset E U (reservoir hZF))
    (hcolor : ColorDomain E I B U)
    {Z} (hz : InHierarchy EQ (copiedGraph hZF hAC I G hG R B L) Z) :
    ∃ Y c : M, Subset E Y (finiteSequences hZF U) ∧
      (∀ u, IsFiniteSequence E u U → ∀ v,
        Rel EQ (tupleCopy hZF hAC I G hG U) (j u) v → (E u Y ↔ EQ v Z)) ∧
      IsFiniteSequence E c I ∧
      ∀ g : M, Automorphism E I R B g →
        (∀ a x, Rel E c a x → Rel E g x x) → tupleImage hZF U g Y = Y := by
  obtain ⟨Y,b,code,hY,hpull,hb,p,_,hforced⟩ :=
    one_condition hZF hAC I G hG hB hui hud hz
  obtain ⟨c,hc,hr,_⟩ := exists_footprint hZF hb
  refine ⟨Y,c,hY,hpull,hc,?_⟩
  intro g hg hfix
  obtain ⟨C,F,π,f,l,m,hkeys,hdisp,hf,he⟩ :=
    displace hZF hAC p hg hb ((fixes_firstCoordinates_iff hZF hr g).mp hfix)
  apply tupleImage_eq hZF hY (onDomain_bijection hZF hui hcolor hg)
  intro u v hu hv hi
  apply invariant l m hB hui hb hkeys hdisp hforced hu hv
  intro i y
  rw [hi]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  constructor
  · exact fun h => he x y ((onDomain_spec hZF _ _ _ _).mp h).2.2
  · rintro rfl
    obtain ⟨_,_,hn⟩ := hu
    have hxU := (rel_typed hZF hn.1.1 hx).2
    have hxI := hui x hxU
    have hxy := hf x hxI
    have hyU := (hcolor x (f x) hxI (m.maps x hxI) (fun d => m.colors x d hxI)).mp hxU
    exact (onDomain_spec hZF _ _ _ _).mpr ⟨hxU,hyU,hxy⟩

end Boffa.LemmaTwo
