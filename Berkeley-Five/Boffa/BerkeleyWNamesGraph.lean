import Boffa.BerkeleyWNames
import Boffa.BerkeleyWIncidence
import Boffa.InternalSetNameZF

/-! §7, p. 7. The graph and colouring are sets of the symmetric model.
The indexing bijection between old and copied vertices is constructed
in the full extension, where it needs no symmetry assumption. -/

namespace Berkeley.WNames
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalNameOperations InternalCheckNames InternalSetNames
  InternalWellOrdering GroundPoset GroundNameMap ForcingSymmetry

noncomputable section
variable {M : Type} {E : M → M → Prop} (d : Symmetric.System E)
  {I R B κ : M} (ac : Action d I R B)

abbrev value (κ : M) (a : Domain E I) := d.cl (vertex d ac κ a)

theorem next_vertex {F : Symmetry d.full} (hF : F ∈ d.group)
    {C g} (h : Lift d I R B F C g) (κ : M) (a : Domain E I) :
    ∃ b : Domain E I, Rel E g a.val b.val ∧
      (d.perm F hF).names (vertex d ac κ a) = vertex d ac κ b := by
  obtain ⟨b,hb⟩ := h.over.1.1.1.1.2 _ a.property
  exact ⟨⟨b,(rel_typed d.zf h.over.1.1.1.1.1.1 hb).2⟩,hb,vertex_action d ac hF h κ _ _ hb⟩

theorem all_vertices (κ : M) :
    ∃ V : d.Q, ∀ y, d.R y V ↔ ∃ a, y = value d ac κ a := by
  apply d.gathered (vertexMap d ac κ)
  intro F hF a
  obtain ⟨C,g,h⟩ := ac.lifts _ hF
  obtain ⟨b,_,he⟩ := next_vertex d ac hF h κ a
  exact ⟨b,congrArg Subtype.val he⟩

/-- Ground replacement on a relation. The two coordinates may have different
name assignments, allowing the second one to retain the original colours. -/
theorem relation_codes {A D p : M} (hp : IsRelation E p A D)
    {τ : Domain E A → d.A} {σ : Domain E D → d.A}
    (m : DefinableNames d.code τ) (n : DefinableNames d.code σ) :
    ∃ L, ∀ c, E c L ↔ ∃ (a : Domain E A) (b : Domain E D),
      Rel E p a.val b.val ∧ c = d.code (d.opName (τ a) (σ b)) := by
  let e := extend (nameGraph d m) (params2 (nameGraph d n) (singleton d.zf d.top.val))
  have test (a : Domain E A) (b : Domain E D) (c : M) :
      Realize E incidentFormula (extend (orderedPair d.zf a.val b.val) (extend c e)) ↔
        c = d.code (d.opName (τ a) (σ b)) := by
    simp only [incidentFormula,realize_exists,realize_and,realize_orderedPairAt,
      realize_relAt,realize_orderedPairCodeAt,isOrderedPair_iff d.zf,isOrderedPairCode_iff_eq d.zf]
    change (∃ u v x y, orderedPair d.zf a.val b.val = orderedPair d.zf u v ∧
      Rel E (nameGraph d m) u x ∧ Rel E (nameGraph d n) v y ∧
      c = orderedPairCode d.zf (singleton d.zf d.top.val) x y) ↔ _
    constructor
    · rintro ⟨u,v,x,y,he,hx,hy,rfl⟩
      obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff d.zf _ _ _ _).mp he
      rw [(nameGraph_spec d m a _).mp hx,(nameGraph_spec d n b _).mp hy]
      rfl
    · intro hc
      exact ⟨_,_,_,_,rfl,(nameGraph_spec d m a _).mpr rfl,(nameGraph_spec d n b _).mpr rfl,hc⟩
  obtain ⟨L,hL⟩ := d.zf.replacement 3 incidentFormula e p (by
    intro z hz
    obtain ⟨a,ha,b,hb,he⟩ := hp z hz
    rw [(isOrderedPair_iff d.zf _ _ _).mp he]
    exact ⟨_,(test ⟨a,ha⟩ ⟨b,hb⟩ _).mpr rfl,fun y hy => (test ⟨a,ha⟩ ⟨b,hb⟩ y).mp hy⟩)
  refine ⟨L,fun c => ?_⟩
  rw [hL]
  constructor
  · rintro ⟨z,hz,hc⟩
    obtain ⟨a,ha,b,hb,he⟩ := hp z hz
    rw [(isOrderedPair_iff d.zf _ _ _).mp he] at hc
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,⟨z,he,hz⟩,(test _ _ c).mp hc⟩
  · rintro ⟨a,b,h,he⟩
    exact ⟨_,(rel_iff_mem_orderedPair d.zf _ _ _).mp h,(test a b c).mpr he⟩

theorem relation_values {A D p : M} (hp : IsRelation E p A D)
    {τ : Domain E A → d.A} {σ : Domain E D → d.A}
    (m : DefinableNames d.code τ) (n : DefinableNames d.code σ)
    (hs : ∀ F (hF : F ∈ d.group) (a : Domain E A) (b : Domain E D), Rel E p a.val b.val →
      ∃ (u : Domain E A) (v : Domain E D), Rel E p u.val v.val ∧
        (d.perm F hF).names (τ a) = τ u ∧ (d.perm F hF).names (σ b) = σ v) :
    ∃ Q : d.Q, ∀ z, d.R z Q ↔ ∃ (a : Domain E A) (b : Domain E D),
      Rel E p a.val b.val ∧ z = orderedPair d.zfModel (d.cl (τ a)) (d.cl (σ b)) := by
  obtain ⟨L,hL⟩ := relation_codes d hp m n
  have adm : d.Admitted L := by
    intro z hz
    obtain ⟨_,_,_,he⟩ := (hL z).mp hz
    exact ⟨_,he⟩
  have stab : d.Stabilized L := by
    apply d.stable_set
    intro F hF c hc
    obtain ⟨a,b,h,he⟩ := (hL _).mp hc
    obtain ⟨u,v,hp',ha,hb⟩ := hs F hF a b h
    apply (hL _).mpr
    refine ⟨u,v,hp',?_⟩
    rw [show c = (d.opName (τ a) (σ b)).val from Subtype.ext he,d.opName_action F hF,ha,hb]
    rfl
  refine ⟨d.cl (d.gather L adm stab),fun z => ?_⟩
  rw [d.gather_mem]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨a,b,h,he⟩ := (hL _).mp hc
    exact ⟨a,b,h,by rw [d.code_inj he,d.opName_value]⟩
  · rintro ⟨a,b,h,rfl⟩
    exact ⟨_,(hL _).mpr ⟨a,b,h,rfl⟩,(d.opName_value _ _).symm⟩

theorem copied_edges (κ : M) (hR : IsRelation E R I I) :
    ∃ U : d.Q, ∀ z, d.R z U ↔ ∃ a b : Domain E I, Rel E R a.val b.val ∧
      z = orderedPair d.zfModel (value d ac κ a) (value d ac κ b) := by
  apply relation_values d hR (vertexMap d ac κ) (vertexMap d ac κ)
  intro F hF a b he
  obtain ⟨C,g,h⟩ := ac.lifts _ hF
  obtain ⟨u,ha,hu⟩ := next_vertex d ac hF h κ a
  obtain ⟨v,hb,hv⟩ := next_vertex d ac hF h κ b
  exact ⟨u,v,(h.over.1.2.1 _ _ _ _ ha hb).mpr he,hu,hv⟩

theorem copied_colors (κ : M) {D : M} (hB : IsRelation E B I D) :
    ∃ U : d.Q, ∀ z, d.R z U ↔ ∃ (a : Domain E I) (b : Domain E D), Rel E B a.val b.val ∧
      z = orderedPair d.zfModel (value d ac κ a) (d.old b.val) := by
  apply relation_values d hB (vertexMap d ac κ) (checkedMap d D)
  intro F hF a b he
  obtain ⟨C,g,h⟩ := ac.lifts _ hF
  obtain ⟨u,ha,hu⟩ := next_vertex d ac hF h κ a
  exact ⟨u,b,(h.over.1.2.2 _ _ _ ha).mpr he,hu,Subtype.ext (d.fixes_check F hF _)⟩

theorem fullZF : ZFModel d.F :=
  InternalSetNameZF.zfModel d.zf d.S d.r d.order d.top d.greatest d.G d.gen

def intoFull : InitialEmbedding d.R d.F where
  toFun := d.incl
  injective := d.inj
  mem_iff := d.incl_mem
  members a x h := by
    obtain ⟨y,rfl⟩ := d.transitive _ _ h
    exact ⟨y,(d.incl_mem _ _).mp h,rfl⟩

theorem full_image {A : M} {τ : Domain E A → d.A} (m : DefinableNames d.code τ) :
    ∃ U : d.W, ∀ z, d.F z U ↔ ∃ a, z = d.incl (d.cl (τ a)) := by
  let b := d.bucket _ (image_admitted d m)
  refine ⟨d.val b,fun z => ?_⟩
  obtain ⟨a,rfl⟩ := GenericQuotient.nameClass_surjective d.full d.G d.gen.filter z
  refine (InternalNameInterpretation.generic_occurrence d.zf d.S d.r d.order d.G d.gen a b).trans ?_
  constructor
  · rintro ⟨c,p,hc,_,e⟩
    obtain ⟨x,hx⟩ := (image_mem d m _).mp ((d.bucket_rel _ _ c p).mp hc).1
    have h : (τ x).val = c := Subtype.ext hx
    exact ⟨x,by rw [← h] at e; exact e⟩
  · rintro ⟨x,he⟩
    obtain ⟨p,hp⟩ := d.gen.filter.nonempty
    exact ⟨(τ x).val,d.top,(d.bucket_rel _ _ _ _).mpr
      ⟨(image_mem d m _).mpr ⟨x,rfl⟩,rfl⟩,d.gen.filter.upward p hp _ (d.greatest p),he⟩

def indexMap (κ : M) : DefinableNames d.code
    (fun a : Domain E I => d.opName (checked d a.val) (vertex d ac κ a)) where
  arity := 3
  graph := ((checkAt 2 1 4).and ((relAt 5 2 0).and
    (orderedPairCodeAt 3 1 0 6))).exists_.exists_
  params := extend d.top.val (params2 (nameGraph d (vertexMap d ac κ)) (singleton d.zf d.top.val))
  graph_iff a c := by
    simp only [realize_exists,realize_and,realize_checkAt,realize_relAt,
      realize_orderedPairCodeAt,isCheck_iff_eq d.zf,isOrderedPairCode_iff_eq d.zf]
    change (∃ x y, x = check d.zf d.top.val a.val ∧ Rel E (nameGraph d (vertexMap d ac κ)) a.val y ∧
      c = orderedPairCode d.zf (singleton d.zf d.top.val) x y) ↔ _
    constructor
    · rintro ⟨x,y,rfl,hy,rfl⟩
      rw [(nameGraph_spec d (vertexMap d ac κ) a y).mp hy]
      rfl
    · intro h
      exact ⟨_,_,rfl,(nameGraph_spec d (vertexMap d ac κ) a _).mpr rfl,h⟩

theorem full_index (hr : Rows d.S d.zf I κ) {V : d.Q}
    (hV : ∀ y, d.R y V ↔ ∃ a, y = value d ac κ a) :
    ∃ f : d.W, IsBijection d.F f (d.incl (d.old I)) (d.incl V) ∧
      ∀ a : Domain E I, Rel d.F f (d.incl (d.old a.val)) (d.incl (value d ac κ a)) := by
  obtain ⟨f,hf⟩ := full_image d (indexMap d ac κ)
  have mem (z : d.W) : d.F z f ↔ ∃ a : Domain E I,
      z = orderedPair (fullZF d) (d.incl (d.old a.val)) (d.incl (value d ac κ a)) := by
    rw [hf]
    apply exists_congr
    intro a
    rw [d.opName_value]
    have he : d.incl (orderedPair d.zfModel (d.old a.val) (value d ac κ a)) =
        orderedPair (fullZF d) (d.incl (d.old a.val)) (d.incl (value d ac κ a)) :=
      (intoFull d).map_orderedPair d.zfModel (fullZF d) _ _
    exact iff_of_eq (congrArg (z = ·) he)
  have rel (x y : d.W) : Rel d.F f x y ↔
      ∃ a : Domain E I, x = d.incl (d.old a.val) ∧ y = d.incl (value d ac κ a) := by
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
    obtain rfl : a = b := vertex_injective d ac hr (d.inj he)
    rfl
  · intro y hy
    obtain ⟨u,rfl⟩ := d.transitive _ _ hy
    obtain ⟨a,rfl⟩ := (hV u).mp ((d.incl_mem _ _).mp hy)
    exact ⟨_,(rel _ _).mpr ⟨a,rfl,rfl⟩⟩

theorem graph_and_coloring (hr : Rows d.S d.zf I κ) (hR : IsRelation E R I I)
    {D : M} (hB : IsFunction E B I D) :
    ∃ (V U H : d.Q) (f : d.W),
      (∀ y, d.R y V ↔ ∃ a, y = value d ac κ a) ∧
      IsRelation d.R U V V ∧
      (∀ a b, Rel d.R U (value d ac κ a) (value d ac κ b) ↔ Rel E R a.val b.val) ∧
      IsFunction d.R H V (d.old D) ∧
      (∀ a c, Rel d.R H (value d ac κ a) (d.old c) ↔ Rel E B a.val c) ∧
      IsBijection d.F f (d.incl (d.old I)) (d.incl V) ∧
      ∀ a, Rel d.F f (d.incl (d.old a.val)) (d.incl (value d ac κ a)) := by
  obtain ⟨V,hV⟩ := all_vertices d ac κ
  obtain ⟨U,hU⟩ := copied_edges d ac κ hR
  obtain ⟨H,hH⟩ := copied_colors d ac κ hB.1.1
  obtain ⟨f,hf⟩ := full_index d ac hr hV
  have col (x y : d.Q) : Rel d.R H x y ↔
      ∃ (a : Domain E I) (b : Domain E D), Rel E B a.val b.val ∧ x = value d ac κ a ∧ y = d.old b.val := by
    rw [rel_iff_mem_orderedPair d.zfModel,hH]
    simp only [orderedPair_eq_iff d.zfModel]
  have inj : Function.Injective (value d ac κ) := vertex_injective d ac hr
  refine ⟨V,U,H,f,hV,?_,?_,⟨⟨?_,?_⟩,?_⟩,?_,hf⟩
  · intro z hz
    obtain ⟨a,b,_,rfl⟩ := (hU _).mp hz
    exact ⟨_,(hV _).mpr ⟨a,rfl⟩,_,(hV _).mpr ⟨b,rfl⟩,(isOrderedPair_iff d.zfModel _ _ _).mpr rfl⟩
  · intro a b
    rw [rel_iff_mem_orderedPair d.zfModel,hU]
    simp only [orderedPair_eq_iff d.zfModel,inj.eq_iff]
    constructor
    · rintro ⟨x,y,h,rfl,rfl⟩
      exact h
    · intro h
      exact ⟨a,b,h,rfl,rfl⟩
  · intro z hz
    obtain ⟨a,b,_,rfl⟩ := (hH _).mp hz
    exact ⟨_,(hV _).mpr ⟨a,rfl⟩,_,(d.old_mem _ _).mpr b.property,(isOrderedPair_iff d.zfModel _ _ _).mpr rfl⟩
  · intro x y z hy hz
    obtain ⟨a,c,hc,rfl,rfl⟩ := (col _ _).mp hy
    obtain ⟨b,e,he,hab,rfl⟩ := (col _ _).mp hz
    obtain rfl := inj hab
    exact congrArg d.old (hB.1.2 _ _ _ hc he)
  · intro x hx
    obtain ⟨a,rfl⟩ := (hV _).mp hx
    obtain ⟨c,hc⟩ := hB.2 a.val a.property
    exact ⟨_,(col _ _).mpr ⟨a,⟨c,(rel_typed d.zf hB.1.1 hc).2⟩,hc,rfl,rfl⟩⟩
  · intro a c
    rw [col]
    constructor
    · rintro ⟨b,e,he,hab,hc⟩
      obtain rfl := inj hab
      rw [d.old_injective hc]
      exact he
    · intro h
      exact ⟨a,⟨c,(rel_typed d.zf hB.1.1 h).2⟩,h,rfl,rfl⟩

end
end Berkeley.WNames
