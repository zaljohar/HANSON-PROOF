import Boffa.BerkeleyWNamesData
import Boffa.InternalGraphNeighborhoods
import Boffa.InitialEmbedding

/-! The row names are supported by single coordinates. Their values in
the symmetric quotient are distinct functions on the old natural numbers.
The entire assignment of name codes is represented by a ground graph. -/

namespace Berkeley.WNames
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalCheckNames InternalNameOperations InternalSetNames
  InternalOmega InternalFiniteSets GroundPoset GroundNameMap ForcingSymmetry

noncomputable section
variable {M : Type} {E : M → M → Prop} (d : Symmetric.System E)
  {I R B κ : M} (ac : Action d I R B)

theorem single_small (hz : ZFModel E) {i : M} (hi : E i (product hz I (omega hz))) :
    WGroup.Small hz I (singleton hz i) :=
  ⟨of_finite hz (InternalGraphNeighborhoods.finite_singleton hz i),
    fun x hx => ((mem_singleton hz x i).mp hx).symm ▸ hi⟩

include ac in
theorem row_hs (κ i : M) (hi : E i (product d.zf I (omega d.zf))) :
    d.HS (row d κ i) := by
  have hs := (ac.small _).mpr (single_small d.zf hi)
  refine (d.hereditary _).mpr ⟨?_,_,hs,?_⟩
  · intro c p hc
    obtain ⟨n,y,_,_,rfl,_⟩ := (row_child d κ i c p).mp hc
    exact d.checks _
  · intro F hF hf
    obtain ⟨C,g,h⟩ := ac.lifts F hF
    have hC := (h.fixed _ hs).mp hf i ((mem_singleton d.zf _ _).mpr rfl)
    exact row_action d hF κ i i (fun p n y => h.entry p i i n y hC)

abbrev J (I : M) := product d.zf I (omega d.zf)
def seqName (κ : M) (i : Domain E (J d I)) : d.A := ⟨_,row_hs d ac κ i.val i.property⟩

theorem seq_action {F : Symmetry d.full} (hF : F ∈ d.group)
    {C g} (h : Lift d I R B F C g) (κ : M) (i j : Domain E (J d I))
    (hij : Rel E C i.val j.val) :
    (d.perm F hF).names (seqName d ac κ i) = seqName d ac κ j :=
  Subtype.ext (row_action d hF κ i.val j.val (fun p n y => h.entry p i.val j.val n y hij))

theorem seq_mem (hr : Rows d.S d.zf I κ) (i : Domain E (J d I)) (x : d.Q) :
    d.R x (d.cl (seqName d ac κ i)) ↔
    ∃ n y, x = d.old (orderedPair d.zf n y) ∧ UnionEntry d i.val n y := by
  rw [d.mem_cl]
  constructor
  · rintro ⟨c,p,he,hp,rfl⟩
    obtain ⟨n,y,_,_,hc,hy⟩ := (row_child d κ i.val c.val p).mp he
    have h : c = checked d (orderedPair d.zf n y) := Subtype.ext hc
    exact ⟨n,y,congrArg d.cl h,p,hp,hy⟩
  · rintro ⟨n,y,rfl,p,hp,he⟩
    obtain ⟨hn,hy⟩ := hr.typed p i.val n y he
    exact ⟨checked d _,p,(row_child d κ i.val _ _).mpr ⟨n,y,hn,hy,rfl,he⟩,hp,rfl⟩

theorem seq_injective (hr : Rows d.S d.zf I κ) :
    Function.Injective (fun i => d.cl (seqName d ac κ i)) := by
  intro i j he
  by_contra h
  obtain ⟨n,y,z,hy,hz,hne⟩ := generic_diff d hr i.property j.property (fun e => h (Subtype.ext e))
  have hm := (seq_mem d ac hr i _).mpr ⟨n,y,rfl,hy⟩
  change d.cl (seqName d ac κ i) = d.cl (seqName d ac κ j) at he
  rw [he] at hm
  obtain ⟨n',y',eq,hy'⟩ := (seq_mem d ac hr j _).mp hm
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff d.zf _ _ _ _).mp (d.old_injective eq)
  exact hne (generic_unique d hr hy' hz)

def rowEmbedding : InitialEmbedding E d.R :=
  ⟨d.old,d.old_injective,d.old_mem,fun _ _ h => (d.mem_old _ _).mp h⟩

theorem seq_rel (hr : Rows d.S d.zf I κ) (i : Domain E (J d I)) (u v : d.Q) :
    Rel d.R (d.cl (seqName d ac κ i)) u v ↔
    ∃ n y, u = d.old n ∧ v = d.old y ∧ UnionEntry d i.val n y := by
  rw [rel_iff_mem_orderedPair d.zfModel,seq_mem d ac hr]
  have h (n y : M) : d.old (orderedPair d.zf n y) = orderedPair d.zfModel (d.old n) (d.old y) :=
    (rowEmbedding d).map_orderedPair d.zf d.zfModel n y
  simp only [h,orderedPair_eq_iff d.zfModel,and_assoc]

theorem seq_function (hr : Rows d.S d.zf I κ) (i : Domain E (J d I)) :
    IsFunction d.R (d.cl (seqName d ac κ i)) (d.old (omega d.zf)) (d.old κ) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨n,y,rfl,p,_,he⟩ := (seq_mem d ac hr i x).mp hx
    obtain ⟨hn,hy⟩ := hr.typed _ _ _ _ he
    exact ⟨_,(d.old_mem _ _).mpr hn,_,(d.old_mem _ _).mpr hy,
      (isOrderedPair_iff d.zfModel _ _ _).mpr ((rowEmbedding d).map_orderedPair d.zf d.zfModel n y)⟩
  · intro u v w hv hw
    obtain ⟨n,y,rfl,rfl,hy⟩ := (seq_rel d ac hr i _ _).mp hv
    obtain ⟨m,z,e,rfl,hz⟩ := (seq_rel d ac hr i _ _).mp hw
    obtain rfl := d.old_injective e
    exact congrArg d.old (generic_unique d hr hy hz)
  · intro u hu
    obtain ⟨n,hn,rfl⟩ := (d.mem_old _ _).mp hu
    obtain ⟨y,hy⟩ := generic_total d hr i.property hn
    exact ⟨_,(seq_rel d ac hr i _ _).mpr ⟨n,y,rfl,rfl,hy⟩⟩

def fiveVars {n} (a b c e f : Fin n) := extend a (extend b (extend c (extend e (extend f Fin.elim0))))

/-- Slots are i, row name, the product ω × κ, the top condition, and the carrier. -/
def rowTest : Formula 5 :=
  .all ((Formula.member 0 2).iff
    (((orderedPairAt 2 1 0).and ((Formula.member 0 7).and
      (listedFormula.rename (fiveVars 1 0 3 5 6)))).exists_.exists_))

theorem rowTest_spec (κ i c : M) :
    Realize E rowTest (extend i (extend c (extend (product d.zf (omega d.zf) κ)
      (params2 d.top.val d.S.carrier)))) ↔ c = (row d κ i).val := by
  simp only [rowTest,realize_iff,realize_exists,realize_and,Realize,
    realize_orderedPairAt,realize_rename,listed_iff]
  change (∀ z, E z c ↔ ∃ x p, IsOrderedPair E z x p ∧ E p d.S.carrier ∧
    Listed E (product d.zf (omega d.zf) κ) d.top.val i x p) ↔ _
  have mem (z : M) : E z (row d κ i).val ↔ ∃ x p, IsOrderedPair E z x p ∧ E p d.S.carrier ∧
      Listed E (product d.zf (omega d.zf) κ) d.top.val i x p := by
    constructor
    · intro hz
      obtain ⟨x,_,p,_,h⟩ := graph_relation d.zf listedFormula (rowEnv d κ i)
        (checksOf d (product d.zf (omega d.zf) κ)) d.S.carrier z hz
      exact ⟨x,p,h,(row_rel d κ i _ _).mp ⟨_,h,hz⟩⟩
    · rintro ⟨x,p,h,he⟩
      rw [(isOrderedPair_iff d.zf _ _ _).mp h,← rel_iff_mem_orderedPair d.zf]
      exact (row_rel d κ i _ _).mpr he
  exact ⟨fun h => d.zf.extensionality _ _ (fun z => (h z).trans (mem z).symm),
    fun e => e.symm ▸ mem⟩

def seqMap (κ : M) : DefinableNames d.code (seqName d ac κ) where
  arity := 3
  graph := rowTest
  params := extend (product d.zf (omega d.zf) κ) (params2 d.top.val d.S.carrier)
  graph_iff x := rowTest_spec d κ x.val

variable {D : M} {τ : Domain E D → d.A} (m : DefinableNames d.code τ)

def imageSet := Classical.choose (exists_name_image d.zf m)

theorem image_mem (c : M) : E c (imageSet d m) ↔ ∃ x, d.code (τ x) = c :=
  Classical.choose_spec (exists_name_image d.zf m) c

def nameGraph := graph d.zf m.graph m.params D (imageSet d m)

theorem nameGraph_spec (x : Domain E D) (c : M) : Rel E (nameGraph d m) x.val c ↔ c = d.code (τ x) := by
  rw [nameGraph,rel_graph,m.graph_iff]
  exact ⟨fun h => h.2.2,fun h => ⟨x.property,(image_mem d m _).mpr ⟨x,h.symm⟩,h⟩⟩

theorem image_admitted : d.Admitted (imageSet d m) := by
  intro c hc
  obtain ⟨x,hx⟩ := (image_mem d m c).mp hc
  exact ⟨τ x,hx.symm⟩

theorem gather_image (hs : d.Stabilized (imageSet d m)) (y : d.Q) :
    d.R y (d.cl (d.gather _ (image_admitted d m) hs)) ↔ ∃ x, y = d.cl (τ x) := by
  rw [d.gather_mem]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨x,hx⟩ := (image_mem d m _).mp ha
    exact ⟨x,congrArg d.cl (d.code_inj hx).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨τ x,(image_mem d m _).mpr ⟨x,rfl⟩,rfl⟩

theorem image_transport {D' : M} {τ' : Domain E D' → d.A} (m' : DefinableNames d.code τ')
    {F : Symmetry d.full} (hF : F ∈ d.group)
    (f : ∀ x, ∃ y, (d.perm F hF).names (τ x) = τ' y)
    (b : ∀ y, ∃ x, (d.perm F hF).names (τ x) = τ' y) (a : d.All) :
    E a.val (imageSet d m) ↔ E (F.names a).val (imageSet d m') := by
  rw [image_mem d m,image_mem d m']
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,hy⟩ := f x
    have e : (τ x).val = a := Subtype.ext h
    rw [← e]
    exact ⟨y,congrArg d.code hy.symm⟩
  · rintro ⟨y,h⟩
    obtain ⟨x,hx⟩ := b y
    exact ⟨x,congrArg Subtype.val (F.names.injective (Subtype.ext ((congrArg d.code hx).trans h)))⟩

end
end Berkeley.WNames
