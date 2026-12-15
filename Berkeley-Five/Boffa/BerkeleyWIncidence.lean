import Boffa.BerkeleyWFamily

/-! Section 7. Invariant ground incidences give genuine sets of ordered
pairs in N. No relation on the generic quotient is added as a predicate. -/
namespace Berkeley.WNames
open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalUnboundedFunctions InternalNameOperations
  InternalDisplacement GroundNameMap Symmetric WCode ForcingSymmetry
noncomputable section
variable {M : Type} {E : M → M → Prop} (d : System E)
  {I R T A B : M} (ac : Action d I R T) (c : Copies d I R T)
  (a : Fiber d I R T A) (b : Fiber d I R T B)

def incidentFormula : Formula 5 :=
  ((orderedPairAt 4 3 2).and ((relAt 6 3 1).and ((relAt 7 2 0).and
    (orderedPairCodeAt 5 1 0 8)))).exists_.exists_.exists_.exists_

theorem incident_table (p : M) :
    ∃ L, ∀ z, E z L ↔ ∃ (y : Domain E B) (x : Domain E A), Rel E p y.val x.val ∧
      z = d.code (d.opName (point d c b y) (point d c a x)) := by
  obtain ⟨f,hf⟩ := d.name_table (c.definable b.shape)
  obtain ⟨g,hg⟩ := d.name_table (c.definable a.shape)
  let P := singleton d.zf d.top.val
  let env := extend f (params2 g P)
  let G := graph d.zf (relAt 2 0 1) (extend p Fin.elim0) B A
  have graphSpec (z) : E z G ↔ ∃ (y : Domain E B) (x : Domain E A),
      Rel E p y.val x.val ∧ z = orderedPair d.zf y.val x.val := by
    constructor
    · intro hz
      obtain ⟨y,hy,x,hx,he⟩ := graph_relation d.zf _ _ _ _ _ hz
      have h : Rel E G y x := ⟨z,he,hz⟩
      rw [rel_graph,realize_relAt] at h
      exact ⟨⟨y,hy⟩,⟨x,hx⟩,h.2.2,(isOrderedPair_iff d.zf _ _ _).mp he⟩
    · rintro ⟨y,x,h,rfl⟩
      rw [← rel_iff_mem_orderedPair d.zf,rel_graph,realize_relAt]
      exact ⟨y.property,x.property,h⟩
  have spec (y : Domain E B) (x : Domain E A) (v : M) :
      Realize E incidentFormula (extend (orderedPair d.zf y.val x.val) (extend v env)) ↔
      v = d.code (d.opName (point d c b y) (point d c a x)) := by
    simp only [incidentFormula,realize_exists,realize_and,realize_orderedPairAt,
      realize_relAt,realize_orderedPairCodeAt,isOrderedPair_iff d.zf,isOrderedPairCode_iff_eq d.zf]
    change (∃ u w i j, orderedPair d.zf y.val x.val = orderedPair d.zf u w ∧
      Rel E f u i ∧ Rel E g w j ∧ v = orderedPairCode d.zf P i j) ↔ _
    constructor
    · rintro ⟨u,w,i,j,e,hi,hj,rfl⟩
      obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff d.zf _ _ _ _).mp e
      rw [(hf y _).mp hi,(hg x _).mp hj]
      rfl
    · intro h
      exact ⟨_,_,_,_,rfl,(hf y _).mpr rfl,(hg x _).mpr rfl,h⟩
  obtain ⟨L,hL⟩ := d.zf.replacement 3 incidentFormula env G (by
    intro z hz
    obtain ⟨y,x,_,rfl⟩ := (graphSpec _).mp hz
    exact ⟨_,(spec y x _).mpr rfl,fun _ hv => (spec y x _).mp hv⟩)
  refine ⟨L,fun z => ?_⟩
  rw [hL]
  constructor
  · rintro ⟨w,hw,hv⟩
    obtain ⟨y,x,hp,rfl⟩ := (graphSpec _).mp hw
    exact ⟨y,x,hp,(spec y x z).mp hv⟩
  · rintro ⟨y,x,hp,hz⟩
    exact ⟨_,(graphSpec _).mpr ⟨y,x,hp,rfl⟩,(spec y x z).mpr hz⟩

include ac in
theorem incidence {p : M} (hp : Invariant d.zf I R T A B p) :
    ∃ U : d.Q, ∀ (y : Domain E B) (x : Domain E A),
      Rel d.R U (d.cl (point d c b y)) (d.cl (point d c a x)) ↔ Rel E p y.val x.val := by
  obtain ⟨L,hL⟩ := incident_table d c a b p
  have adm : d.Admitted L := by
    intro z hz
    obtain ⟨_,_,_,e⟩ := (hL z).mp hz
    exact ⟨_,e⟩
  have stab : d.Stabilized L := by
    apply d.stable_set
    intro F hF z hz
    obtain ⟨y,x,hxy,e⟩ := (hL _).mp hz
    obtain ⟨C,g,l⟩ := ac.lifts F hF
    obtain ⟨u,hu,hm⟩ := a.act x.val g x.property l.over.1
    obtain ⟨v,hv,hn⟩ := b.act y.val g y.property l.over.1
    have hr := (hp g l.over.1 x.val u y.val v x.property hu y.property hv hm hn).mp hxy
    apply (hL _).mpr
    refine ⟨⟨v,hv⟩,⟨u,hu⟩,hr,?_⟩
    rw [show z = (d.opName (point d c b y) (point d c a x)).val from Subtype.ext e,
      d.opName_action F hF]
    have ey : (d.perm F hF).names (point d c b y) = point d c b ⟨v,hv⟩ :=
      c.action F hF C g l _ _ _ _ hn
    have ex : (d.perm F hF).names (point d c a x) = point d c a ⟨u,hu⟩ :=
      c.action F hF C g l _ _ _ _ hm
    rw [ex,ey]
    rfl
  refine ⟨d.cl (d.gather L adm stab),fun y x => ?_⟩
  rw [rel_iff_mem_orderedPair d.zfModel,d.gather_mem]
  constructor
  · rintro ⟨z,hz,eq⟩
    obtain ⟨v,u,hr,e⟩ := (hL _).mp hz
    rw [d.code_inj e,d.opName_value] at eq
    obtain ⟨ey,ex⟩ := (orderedPair_eq_iff d.zfModel _ _ _ _).mp eq
    change d.cl (c.copy _ _) = d.cl (c.copy _ _) at ex ey
    rwa [c.injective ey,c.injective ex]
  · intro h
    exact ⟨_,(hL _).mpr ⟨y,x,h,rfl⟩,(d.opName_value _ _).symm⟩

end
end Berkeley.WNames
