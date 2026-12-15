import Boffa.InternalForcingAction
import Boffa.InternalSetNameFoundation
import Boffa.InternalSetNameReplacement
import Boffa.ForcingSymmetry

/-!
# Appendix A. The quotient of a hereditary symmetric class of names

The ground order, permutation action, supports and generic filter are
parameters. The admissible class is defined in the ground model. In particular no truth
lemma, forcing definability for arbitrary formulas, or closure of the
interpretation under set operations is a hypothesis. The external argument
never inducts on the membership relation of the ground model.

The proof uses a common bounded construction for all the set operations.
We enlarge a ground set of names to an invariant set by taking all its
translates under the coded group. The occurrence relation
of a definable cut of that set is invariant under the stabilizer of the tuple
of parameters. Subsets are first represented by such cuts on a fixed domain,
and witness bounds come from partial Collection on name-condition pairs.
-/

namespace Berkeley.Symmetric

open Boffa Boffa.MembershipLanguage Boffa.InternalSets Boffa.InternalFunctionFormulas
  Boffa.InternalFunctions Boffa.InternalRelationOperations Boffa.InternalSetNames
  Boffa.GroundPoset Boffa.GenericQuotient Boffa.ForcingSemantics Boffa.ForcingTranslation
  Boffa.ForcingSymmetry

universe u
variable {M : Type u} {E : M → M → Prop}

noncomputable section

/-- A hereditary name is a member of an actual ground family closed
under first coordinates, every member of which is supported. -/
def hereditaryTest (supp : Formula 4) : Formula 4 :=
  .exists_ (.and (.member 1 0) (.and (closedNamesAt 2 0)
    (.all (.implies (.member 0 1)
      (supp.rename (Fin.cases 0 (fun i => i.succ.succ.succ)))))))

def Hereditary (E : M → M → Prop) (P r data : M) (supp : Formula 4) (a : M) : Prop :=
  ∃ D, E a D ∧ ClosedNames E P D ∧
    ∀ x, E x D → Realize E supp (extend x (extend P (extend r (extend data Fin.elim0))))

theorem hereditaryTest_spec (P r data x : M) (supp : Formula 4) :
    Realize E (hereditaryTest supp) (extend x (extend P (extend r (extend data Fin.elim0)))) ↔
      Hereditary E P r data supp x := by
  have he (D y : M) : (fun i : Fin 4 =>
      extend y (extend D (extend x (extend P (extend r (extend data Fin.elim0)))))
        (Fin.cases 0 (fun j => j.succ.succ.succ) i)) =
      extend y (extend P (extend r (extend data Fin.elim0))) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  simp only [hereditaryTest,realize_exists,realize_and,realize_closedNamesAt,Realize,
    realize_rename,Hereditary,he]
  rfl

/-- The group and action are represented by ground codes and pure formulas.
The support indices are ground objects, allowing internally finite supports
of nonstandard size. The two support closure conditions say that the empty
support and unions of two supports are available. -/
structure System (E : M → M → Prop) where
  zf : ZFModel E
  S : Poset E
  r : M
  order : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q
  top : Condition S
  greatest : ∀ p : Condition S, p ≤ top
  G : Set (Condition S)
  gen : Generic S G
  data : M
  group : Set (Symmetry (InternalSetNameForcing.atomic zf S r order))
  small : M → Prop
  fixes : Symmetry (InternalSetNameForcing.atomic zf S r order) → M → Prop
  initial : ∃ b, small b
  combine : ∀ b c, small b → small c → ∃ d, small d ∧
    ∀ g ∈ group, fixes g d → fixes g b ∧ fixes g c
  keys : M
  idx : Symmetry (InternalSetNameForcing.atomic zf S r order) → M
  index_spec : ∀ i, E i keys ↔ ∃ g ∈ group, idx g = i
  unit : ∃ g ∈ group, ∀ a, g.names a = a
  comp : ∀ g ∈ group, ∀ h ∈ group, ∃ k ∈ group, ∀ a, k.names a = g.names (h.names a)
  inverse : ∀ g ∈ group, g.symm ∈ group
  top_fixed : ∀ g ∈ group, g.condition top = top
  transport : ∀ g ∈ group, ∀ b, small b → ∃ c, small c ∧
    ∀ h ∈ group, fixes h c → ∃ k ∈ group, fixes k b ∧
      ∀ a, h.names (g.names a) = g.names (k.names a)
  smallTest : Formula 2
  small_spec : ∀ b, Realize E smallTest (extend b (extend data Fin.elim0)) ↔ small b
  fixesTest : Formula 3
  fixes_spec : ∀ b i, Realize E fixesTest (extend b (extend i (extend data Fin.elim0))) ↔
    ∃ g ∈ group, fixes g b ∧ idx g = i
  actionTest : Formula 4
  action_spec : ∀ g ∈ group, ∀ a : Name E S.carrier, ∀ y,
    Realize E actionTest (extend a.val (extend y (extend (idx g) (extend S.carrier Fin.elim0)))) ↔
      y = (g.names a).val
  action : ∀ g ∈ group, ∀ a c : Name E S.carrier, ∀ p : Condition S,
    Rel E (g.names a).val (g.names c).val (g.condition p).val ↔ Rel E a.val c.val p.val

namespace System
variable (d : System E)

abbrev All := Name E d.S.carrier
abbrev full := InternalSetNameForcing.atomic d.zf d.S d.r d.order
def vars4 {n} (a b c e : Fin n) := extend a (extend b (extend c (extend e Fin.elim0)))

theorem realize4 {n} (φ : Formula 4) (a b c e : Fin n) (v : Fin n → M) :
    Realize E (φ.rename (vars4 a b c e)) v ↔
    Realize E φ (extend (v a) (extend (v b) (extend (v c) (extend (v e) Fin.elim0)))) := by
  rw [realize_rename]
  apply iff_of_eq
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  refine Fin.cases ?_ (fun l => ?_) k
  · rfl
  exact Fin.cases rfl (fun m => Fin.elim0 m) l

def supported : Formula 4 :=
  .exists_ (.and (d.smallTest.rename (binaryVars 0 4))
    (.all (.implies (d.fixesTest.rename (ternaryVars 1 0 5))
      (d.actionTest.rename (vars4 2 2 0 3)))))

theorem support_spec (a : d.All) :
    Realize E d.supported (extend a.val (extend d.S.carrier (extend d.r (extend d.data Fin.elim0)))) ↔
    ∃ b, d.small b ∧ ∀ g ∈ d.group, d.fixes g b → g.names a = a := by
  let v := extend a.val (extend d.S.carrier (extend d.r (extend d.data Fin.elim0)))
  have small (b : M) : Realize E (d.smallTest.rename (binaryVars 0 4)) (extend b v) ↔ d.small b := by
    rw [realize_rename,← d.small_spec]
    apply iff_of_eq
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    exact Fin.cases rfl (fun m => Fin.elim0 m) j
  have fixed (b i : M) :
      Realize E (d.fixesTest.rename (ternaryVars 1 0 5)) (extend i (extend b v)) ↔
        ∃ g ∈ d.group, d.fixes g b ∧ d.idx g = i := by
    rw [realize_rename,← d.fixes_spec]
    apply iff_of_eq
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun l => ?_) k
    · rfl
    exact Fin.cases rfl (fun m => Fin.elim0 m) l
  change Realize E d.supported v ↔ _
  simp only [supported,realize_exists,realize_and,small,Realize,fixed,realize4]
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨b,hb,fun g hg hfix => Subtype.ext ((d.action_spec g hg a a.val).mp
      (h _ ⟨g,hg,hfix,rfl⟩)).symm⟩
  · rintro ⟨b,hb,h⟩
    refine ⟨b,hb,?_⟩
    rintro _ ⟨g,hg,hfix,rfl⟩
    exact (d.action_spec g hg a a.val).mpr (congrArg Subtype.val (h g hg hfix).symm)

theorem conjugate (g : Symmetry d.full) (hg : g ∈ d.group) (a : d.All)
    (h : ∃ b, d.small b ∧ ∀ k ∈ d.group, d.fixes k b → k.names a = a) :
    ∃ c, d.small c ∧ ∀ k ∈ d.group, d.fixes k c → k.names (g.names a) = g.names a := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨c,hc,hk⟩ := d.transport g hg b hb
  refine ⟨c,hc,fun k hkg hkfix => ?_⟩
  obtain ⟨l,hl,hlfix,ht⟩ := hk k hkg hkfix
  rw [ht,he l hl hlfix]

theorem definable (g : Symmetry d.full) (hg : g ∈ d.group) :
    ∃ (n : ℕ) (φ : Formula (n+2)) (e : Fin n → M),
      ∀ a : d.All, ∀ y, Realize E φ (extend a.val (extend y e)) ↔ y = (g.names a).val :=
  ⟨2,d.actionTest,extend (d.idx g) (extend d.S.carrier Fin.elim0),d.action_spec g hg⟩

/-- A formula for the graph of the action on [pair(name, index), output, P]. -/
def imageTest : Formula 3 :=
  .exists_ (.exists_ (.and (orderedPairAt 2 1 0) (d.actionTest.rename (vars4 1 3 0 4))))

theorem image_spec (a : d.All) (g : Symmetry d.full) (hg : g ∈ d.group) (y : M) :
    Realize E d.imageTest (extend (orderedPair d.zf a.val (d.idx g))
      (extend y (extend d.S.carrier Fin.elim0))) ↔ y = (g.names a).val := by
  simp only [imageTest,realize_exists,realize_and,realize_orderedPairAt,realize4]
  constructor
  · rintro ⟨x,i,h,ht⟩
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff d.zf a.val (d.idx g) x i).mp
      ((isOrderedPair_iff d.zf _ _ _).mp h)
    exact (d.action_spec g hg a y).mp ht
  · intro h
    exact ⟨a.val,d.idx g,(isOrderedPair_iff d.zf _ _ _).mpr rfl,(d.action_spec g hg a y).mpr h⟩

/-- Ordinary ground Replacement on the product with the group gives a
ground set containing all translates. No invariant rank bound is an input. -/
theorem orbitBound (B : M) : ∃ C, Subset E B C ∧
    ∀ g ∈ d.group, ∀ a, E (g.names a).val C ↔ E a.val C := by
  let D := namesIn d.zf d.S.carrier B
  have decomp (z) (hz : E z (product d.zf D d.keys)) :
      ∃ a : d.All, E a.val B ∧ ∃ g ∈ d.group, z = orderedPair d.zf a.val (d.idx g) := by
    obtain ⟨x,hx,i,hi,h⟩ := (mem_product d.zf _ _ _).mp hz
    obtain ⟨hxB,hxN⟩ := (mem_namesIn d.zf _ _ _).mp hx
    obtain ⟨g,hg,rfl⟩ := (d.index_spec _).mp hi
    exact ⟨⟨x,hxN⟩,hxB,g,hg,h⟩
  obtain ⟨U,hU⟩ := d.zf.replacement 1 d.imageTest (extend d.S.carrier Fin.elim0)
    (product d.zf D d.keys) (by
      intro z hz
      obtain ⟨a,_,g,hg,rfl⟩ := decomp _ hz
      exact ⟨_,(d.image_spec a g hg _).mpr rfl,fun y hy => (d.image_spec a g hg y).mp hy⟩)
  have mem (x : d.All) : E x.val (binaryUnion d.zf B U) ↔
      ∃ a : d.All, E a.val B ∧ ∃ g ∈ d.group, x = g.names a := by
    rw [mem_binaryUnion d.zf,hU]
    constructor
    · rintro (hx|⟨z,hz,h⟩)
      · obtain ⟨g,hg,hg1⟩ := d.unit
        exact ⟨x,hx,g,hg,(hg1 x).symm⟩
      · obtain ⟨a,ha,g,hg,rfl⟩ := decomp _ hz
        exact ⟨a,ha,g,hg,Subtype.ext ((d.image_spec a g hg x.val).mp h)⟩
    · rintro ⟨a,ha,g,hg,rfl⟩
      exact .inr ⟨_,(mem_product d.zf _ _ _).mpr ⟨a.val,(mem_namesIn d.zf _ _ _).mpr
        ⟨ha,a.property⟩,d.idx g,(d.index_spec _).mpr ⟨g,hg,rfl⟩,rfl⟩,
          (d.image_spec a g hg _).mpr rfl⟩
  have fwd (g) (hg : g ∈ d.group) (x : d.All) (hx : E x.val (binaryUnion d.zf B U)) :
      E (g.names x).val (binaryUnion d.zf B U) := by
    obtain ⟨a,ha,h,hh,rfl⟩ := (mem x).mp hx
    obtain ⟨k,hk,hc⟩ := d.comp g hg h hh
    exact (mem _).mpr ⟨a,ha,k,hk,(hc a).symm⟩
  refine ⟨binaryUnion d.zf B U,fun x hx => (mem_binaryUnion d.zf _ _ _).mpr (.inl hx),?_⟩
  intro g hg a
  refine ⟨fun h => ?_,fwd g hg a⟩
  have ht := fwd g.symm (d.inverse g hg) _ h
  change E (g.names.symm (g.names a)).val _ at ht
  rwa [Equiv.symm_apply_apply] at ht

theorem names_ext (a b : d.All) (h : ∀ c : d.All, ∀ p : Condition d.S,
    Rel E a.val c.val p.val ↔ Rel E b.val c.val p.val) : a = b := by
  apply Subtype.ext
  obtain ⟨_,ha,hD⟩ := a.property
  obtain ⟨_,hb,hC⟩ := b.property
  apply graph_ext d.zf (hD _ ha) (hC _ hb)
  intro c p
  constructor
  · intro hc
    obtain ⟨u,v⟩ := name_child d.zf a.property hc
    exact (h ⟨c,u⟩ ⟨p,v⟩).mp hc
  · intro hc
    obtain ⟨u,v⟩ := name_child d.zf b.property hc
    exact (h ⟨c,u⟩ ⟨p,v⟩).mpr hc

open InternalCheckNames InternalTransitiveClosure in
/-- Fixed check names by induction inside the ground model. -/
theorem fixes_check (g : Symmetry d.full) (hg : g ∈ d.group) (x : M) :
    g.names (name d.zf d.top.property x) = name d.zf d.top.property x := by
  let φ : Formula 4 := .exists_ (.and (checkAt 1 0 2) (d.actionTest.rename (vars4 0 0 3 4)))
  let e := extend d.top.val (extend (d.idx g) (extend d.S.carrier Fin.elim0))
  let c := name d.zf d.top.property
  have hs (y) : Realize E φ (extend y e) ↔ g.names (c y) = c y := by
    simp only [φ,realize_exists,realize_and,realize_checkAt,realize4,isCheck_iff_eq d.zf]
    constructor
    · rintro ⟨w,hw,h⟩
      change w = check d.zf d.top.val y at hw
      subst w
      exact Subtype.ext ((d.action_spec g hg (c y) (c y).val).mp h).symm
    · intro h
      exact ⟨(c y).val,rfl,(d.action_spec g hg (c y) _).mpr (congrArg Subtype.val h.symm)⟩
  let T := transitiveClosure d.zf (singleton d.zf x)
  apply (hs x).mp
  refine InternalInduction.transitive_bound_induction d.zf T
    (fun u v hu hv => transitiveClosure_transitive d.zf _ u hu v hv)
    φ e ?_ x (mem_transitiveClosure_singleton d.zf x)
  intro y _ ih
  apply (hs y).mpr
  apply d.names_ext
  intro a p
  obtain ⟨b,rfl⟩ := g.names.surjective a
  obtain ⟨q,rfl⟩ := g.condition.surjective p
  rw [d.action g hg]
  change Rel E (check d.zf d.top.val y) _ _ ↔ Rel E (check d.zf d.top.val y) _ _
  rw [rel_check,rel_check]
  constructor
  · rintro ⟨eq,z,hz,hb⟩
    have hq : q = d.top := Subtype.ext eq
    have h : c z = b := Subtype.ext hb
    rw [hq,d.top_fixed g hg,← h,(hs z).mp (ih z hz)]
    exact ⟨rfl,z,hz,rfl⟩
  · rintro ⟨eq,z,hz,hb⟩
    have hq : q = d.top := g.condition.injective
      ((show g.condition q = d.top from Subtype.ext eq).trans (d.top_fixed g hg).symm)
    have h : c z = b := g.names.injective (((hs z).mp (ih z hz)).trans (Subtype.ext hb))
    rw [hq,← h]
    exact ⟨rfl,z,hz,rfl⟩

def test := hereditaryTest d.supported
def HS (a : d.All) := Hereditary E d.S.carrier d.r d.data d.supported a.val

theorem defines (x : M) :
    Realize E d.test (extend x (extend d.S.carrier (extend d.r (extend d.data Fin.elim0)))) ↔
      ∃ a : d.All, d.HS a ∧ a.val = x := by
  rw [test,hereditaryTest_spec]
  constructor
  · intro h
    obtain ⟨D,hx,hD,h⟩ := h
    exact ⟨⟨x,D,hx,hD⟩,⟨D,hx,hD,h⟩,rfl⟩
  · rintro ⟨a,h,rfl⟩
    exact h

/-- Ground Separation supplies the converse even in externally ill-founded
models. Inside the closure of a, keep a itself and all hereditary names. -/
theorem hereditary (a : d.All) : d.HS a ↔
    (∀ c : d.All, ∀ p : Condition d.S, Rel E a.val c.val p.val → d.HS c) ∧
    ∃ b, d.small b ∧ ∀ g ∈ d.group, d.fixes g b → g.names a = a := by
  constructor
  · rintro ⟨D,ha,hD,hs⟩
    exact ⟨fun c p hc => ⟨D,(child_mem_closed d.zf hD ha hc).1,hD,hs⟩,
      (d.support_spec a).mp (hs _ ha)⟩
  · rintro ⟨ch,fixa⟩
    let D := nameClosure d.zf a.property
    obtain ⟨ha,hD,_⟩ := isNameClosure_nameClosure d.zf a.property
    let φ : Formula 5 := .or (.equal 0 1)
      (d.test.rename (Fin.cases 0 (fun i => i.succ.succ)))
    let v := extend a.val (extend d.S.carrier (extend d.r (extend d.data Fin.elim0)))
    obtain ⟨C,hC⟩ := d.zf.separation 4 φ v D
    have mem (x) : E x C ↔ E x D ∧ (x = a.val ∨ Hereditary E d.S.carrier d.r d.data d.supported x) := by
      simp only [hC,φ,realize_or,realize_rename]
      rw [← hereditaryTest_spec]
      refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
      change Realize E d.test _ ↔ Realize E d.test _
      apply iff_of_eq
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have sub (x) (hx : E x C) : ∀ y p, Rel E x y p →
        Hereditary E d.S.carrier d.r d.data d.supported y := by
      intro y p hy
      rcases ((mem _).mp hx).2 with rfl | ⟨U,hxU,hU,h⟩
      · obtain ⟨u,w⟩ := name_child d.zf a.property hy
        exact ch ⟨y,u⟩ ⟨p,w⟩ hy
      · exact ⟨U,(child_mem_closed d.zf hU hxU hy).1,hU,h⟩
    refine ⟨C,(mem _).mpr ⟨ha,.inl rfl⟩,?_,?_⟩
    · intro x hx z hz
      obtain ⟨y,hy,p,hp,he⟩ := hD x ((mem x).mp hx).1 z hz
      exact ⟨y,(mem _).mpr ⟨hy,.inr (sub x hx y p ⟨z,he,hz⟩)⟩,p,hp,he⟩
    · intro x hx
      rcases ((mem _).mp hx).2 with rfl | ⟨U,hxU,_,h⟩
      · exact (d.support_spec a).mpr fixa
      · exact h _ hxU

open InternalCheckNames InternalTransitiveClosure in
theorem checks (x : M) : d.HS (name d.zf d.top.property x) := by
  let T := transitiveClosure d.zf (singleton d.zf x)
  obtain ⟨D,hD⟩ := d.zf.replacement 1 checkFormula (extend d.top.val Fin.elim0) T (by
    intro y _
    simp only [realize_checkFormula]
    exact exists_unique_check d.zf d.top.val y)
  have mem (a) : E a D ↔ ∃ y, E y T ∧ a = check d.zf d.top.val y := by
    rw [hD]
    simp only [realize_checkFormula,isCheck_iff_eq d.zf]
    rfl
  refine ⟨D,(mem _).mpr ⟨x,mem_transitiveClosure_singleton d.zf x,rfl⟩,?_,?_⟩
  · intro a ha z hz
    obtain ⟨y,hy,rfl⟩ := (mem _).mp ha
    obtain ⟨w,hw,h⟩ := (mem_check d.zf d.top.val y z).mp hz
    exact ⟨_,(mem _).mpr ⟨w,transitiveClosure_transitive d.zf _ y hy w hw,rfl⟩,
      _,d.top.property,h⟩
  · intro a ha
    obtain ⟨y,_,rfl⟩ := (mem _).mp ha
    obtain ⟨b,hb⟩ := d.initial
    exact (d.support_spec (name d.zf d.top.property y)).mpr
      ⟨b,hb,fun g hg _ => d.fixes_check g hg y⟩

theorem stable_fwd (g : Symmetry d.full) (hg : g ∈ d.group) (a : d.All)
    (ha : d.HS a) : d.HS (g.names a) := by
  obtain ⟨D,ha,hD,hs⟩ := ha
  obtain ⟨n,φ,e,hφ⟩ := d.definable g hg
  obtain ⟨C,hC⟩ := d.zf.replacement n φ e D (by
    intro x hx
    let b : d.All := ⟨x,D,hx,hD⟩
    exact ⟨_,(hφ b _).mpr rfl,fun y hy => (hφ b y).mp hy⟩)
  have mem (y) : E y C ↔ ∃ b : d.All, E b.val D ∧ y = (g.names b).val := by
    rw [hC]
    exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,D,hx,hD⟩,hx,(hφ ⟨x,D,hx,hD⟩ _).mp h⟩,
      fun ⟨b,hb,h⟩ => ⟨b.val,hb,(hφ b _).mpr h⟩⟩
  refine ⟨C,(mem _).mpr ⟨a,ha,rfl⟩,?_,?_⟩
  · intro y hy z hz
    obtain ⟨b,hb,rfl⟩ := (mem _).mp hy
    obtain ⟨c,hc,p,hp,he⟩ := (name_iff_children d.zf _ _).mp (g.names b).property z hz
    obtain ⟨c',eq⟩ := g.names.surjective ⟨c,hc⟩
    obtain ⟨p',ep⟩ := g.condition.surjective ⟨p,hp⟩
    have hr : Rel E (g.names b).val (g.names c').val (g.condition p').val := by
      rw [eq,ep]
      exact ⟨z,he,hz⟩
    have h := (child_mem_closed d.zf hD hb ((d.action g hg b c' p').mp hr)).1
    exact ⟨c,(mem _).mpr ⟨c',h,congrArg Subtype.val eq.symm⟩,p,hp,he⟩
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := (mem _).mp hy
    exact (d.support_spec _).mpr (d.conjugate g hg b ((d.support_spec b).mp (hs _ hb)))

theorem stable (g : Symmetry d.full) (hg : g ∈ d.group) (a : d.All) :
    d.HS (g.names a) ↔ d.HS a := by
  refine ⟨fun h => ?_, d.stable_fwd g hg a⟩
  have h' := d.stable_fwd g.symm (d.inverse g hg) _ h
  change d.HS (g.names.symm (g.names a)) at h'
  rwa [Equiv.symm_apply_apply] at h'

abbrev A := {a : d.All // d.HS a}
def code (a : d.A) := a.val.val

/-- Only the name domain changes. The atomic forcing values are unchanged. -/
def restricted : AtomicForcing (Condition d.S) d.A where
  eqv p a b := d.full.eqv p a.val b.val
  member p a b := d.full.member p a.val b.val
  eqv_mono := fun h => d.full.eqv_mono h
  member_mono := fun h => d.full.member_mono h
  eqv_stable p a b := d.full.eqv_stable p a.val b.val
  member_stable p a b := d.full.member_stable p a.val b.val
  eqv_refl p a := d.full.eqv_refl p a.val
  eqv_symm p a b := d.full.eqv_symm p a.val b.val
  eqv_trans p a b c := d.full.eqv_trans p a.val b.val c.val
  member_congr p a b c e := d.full.member_congr p a.val b.val c.val e.val

def params : Fin 3 → M := extend d.S.carrier (extend d.r (extend d.data Fin.elim0))

def lang : Language 3 where
  isCondition := .member 0 1
  isName := d.test
  below := relAt 3 0 1
  eqv := InternalSetNameForcing.eqvFormula.rename Fin.castSucc
  member := InternalSetNameForcing.memberFormula.rename Fin.castSucc

theorem test_iff (x : M) :
    Realize E d.test (extend x d.params) ↔ ∃ a : d.A, d.code a = x := by
  rw [params, d.defines]
  exact ⟨fun ⟨a, ha, eq⟩ => ⟨⟨a,ha⟩,eq⟩, fun ⟨a,eq⟩ => ⟨a.val,a.property,eq⟩⟩

theorem representation :
    Representation d.lang E d.params d.restricted Subtype.val d.code where
  condition_iff x := ⟨fun h => ⟨⟨x,h⟩,rfl⟩, fun ⟨p,h⟩ => h ▸ p.property⟩
  name_iff := d.test_iff
  below_iff := by
    intro p q
    change Realize E (relAt 3 0 1) _ ↔ _
    rw [realize_relAt]
    exact d.order p q
  eqv_iff := by
    intro p a b
    simp only [lang, realize_rename, InternalSetNameForcing.realize_eqvFormula]
    rfl
  member_iff := by
    intro p a b
    simp only [lang, realize_rename, InternalSetNameForcing.realize_memberFormula]
    exact (InternalSetNameForcing.atomic_member_iff d.zf d.S d.r d.order p a.val b.val).symm

abbrev Q := Carrier d.restricted d.G d.gen.filter
abbrev W := Carrier d.full d.G d.gen.filter
abbrev cl := nameClass d.restricted d.G d.gen.filter
abbrev R := relation d.restricted d.G d.gen.filter
abbrev val := nameClass d.full d.G d.gen.filter
abbrev F := relation d.full d.G d.gen.filter

theorem truth {n : ℕ} (φ : Formula n) (e : Fin n → d.A) :
    Realize d.R φ (fun i => d.cl (e i)) ↔ ∃ p ∈ d.G, Forces d.restricted p φ e :=
  GroundForcing.truth d.zf d.representation d.G d.gen φ e

theorem onto : Function.Surjective d.cl :=
  nameClass_surjective d.restricted d.G d.gen.filter

def incl : d.Q → d.W :=
  Quotient.lift (fun a : d.A => d.val a.val) (fun a b h =>
    (nameClass_eq_iff d.full d.G d.gen.filter a.val b.val).mpr h)

theorem inj : Function.Injective d.incl := by
  intro a b
  obtain ⟨a,rfl⟩ := d.onto a
  obtain ⟨b,rfl⟩ := d.onto b
  exact fun h => (nameClass_eq_iff d.restricted d.G d.gen.filter a b).mpr
    ((nameClass_eq_iff d.full d.G d.gen.filter a.val b.val).mp h)

theorem incl_mem (x y : d.Q) : d.F (d.incl x) (d.incl y) ↔ d.R x y := by
  obtain ⟨a,rfl⟩ := d.onto x
  obtain ⟨b,rfl⟩ := d.onto y
  rfl

theorem active (x : d.W) (a : d.A) :
    d.F x (d.incl (d.cl a)) ↔ ∃ c : d.A, ∃ p : Condition d.S,
      Rel E (d.code a) (d.code c) p.val ∧ p ∈ d.G ∧ x = d.incl (d.cl c) := by
  obtain ⟨b,rfl⟩ := nameClass_surjective d.full d.G d.gen.filter x
  refine (InternalNameInterpretation.generic_occurrence d.zf d.S d.r d.order d.G d.gen
    b a.val).trans ?_
  constructor
  · rintro ⟨c,p,h,hp,e⟩
    exact ⟨⟨c,((d.hereditary _).mp a.property).1 c p h⟩,p,h,hp,e⟩
  · rintro ⟨c,p,h,hp,e⟩
    exact ⟨c.val,p,h,hp,e⟩

theorem transitive (x : d.W) (a : d.Q) (h : d.F x (d.incl a)) : ∃ y, d.incl y = x := by
  obtain ⟨a,rfl⟩ := d.onto a
  obtain ⟨c,_,_,_,eq⟩ := (d.active x a).mp h
  exact ⟨d.cl c,eq.symm⟩

theorem mem_cl (x : d.Q) (a : d.A) :
    d.R x (d.cl a) ↔ ∃ c : d.A, ∃ p : Condition d.S,
      Rel E (d.code a) (d.code c) p.val ∧ p ∈ d.G ∧ x = d.cl c := by
  rw [← d.incl_mem, d.active]
  simp only [d.inj.eq_iff]

theorem ext (a b : d.Q) (h : ∀ x, d.R x a ↔ d.R x b) : a = b := by
  apply d.inj
  apply InternalSetNameQuotient.extensionality d.zf d.S d.r d.order d.G d.gen
  intro x
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := d.transitive x a hx
    exact (d.incl_mem y b).mpr ((h y).mp ((d.incl_mem y a).mp hx))
  · intro hx
    obtain ⟨y,rfl⟩ := d.transitive x b hx
    exact (d.incl_mem y a).mpr ((h y).mpr ((d.incl_mem y b).mp hx))

theorem foundation (a : d.Q) (h : ∃ x, d.R x a) :
    ∃ x, d.R x a ∧ ∀ y, d.R y x → ¬ d.R y a := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨b,hb,hm⟩ := InternalSetNameFoundation.quotient_foundation
    d.zf d.S d.r d.order d.G d.gen (d.incl a)
    ⟨d.incl x,(d.incl_mem x a).mpr hx⟩
  obtain ⟨b,rfl⟩ := d.transitive b a hb
  exact ⟨b,(d.incl_mem b a).mp hb,fun y hy ha =>
    hm _ ((d.incl_mem y b).mpr hy) ((d.incl_mem y a).mpr ha)⟩

def old (x : M) : d.Q := d.cl ⟨_,d.checks x⟩

theorem old_mem (x y : M) : d.R (d.old x) (d.old y) ↔ E x y :=
  InternalCheckEmbedding.groundMap_member_iff d.zf d.S d.r d.order d.top d.greatest
    d.G d.gen.filter x y

theorem mem_old (x : d.Q) (y : M) : d.R x (d.old y) ↔ ∃ z, E z y ∧ x = d.old z := by
  rw [← d.incl_mem]
  refine (InternalNameInterpretation.member_check_iff_ground d.zf d.S d.r d.order
    d.top d.greatest d.G d.gen (d.incl x) y).trans ?_
  exact ⟨fun ⟨z,h,e⟩ => ⟨z,h,d.inj e⟩,fun ⟨z,h,e⟩ => ⟨z,h,congrArg d.incl e⟩⟩

theorem old_injective : Function.Injective d.old := by
  intro x y h
  apply d.zf.extensionality
  intro z
  rw [← d.old_mem, ← d.old_mem z y, h]

theorem empty (x : d.Q) : ¬ d.R x (d.old (InternalSets.empty d.zf)) := by
  intro h
  obtain ⟨z,hz,_⟩ := (d.mem_old _ _).mp h
  exact mem_empty d.zf z hz

open Boffa.InternalOmega in
theorem infinity : ∃ i e : d.Q, (∀ x, ¬ d.R x e) ∧ d.R e i ∧
    ∀ x, d.R x i → ∃ s, (∀ y, d.R y s ↔ d.R y x ∨ y = x) ∧ d.R s i := by
  refine ⟨d.old (omega d.zf), _, d.empty, (d.old_mem _ _).mpr (empty_mem_omega d.zf), ?_⟩
  intro x hx
  obtain ⟨n,hn,rfl⟩ := (d.mem_old _ _).mp hx
  refine ⟨d.old (succ d.zf n), ?_, (d.old_mem _ _).mpr (succ_mem_omega d.zf hn)⟩
  intro y
  rw [d.mem_old, d.mem_old y n]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases (mem_succ d.zf z n).mp hz with h|h
    · exact Or.inl ⟨z,h,rfl⟩
    · exact Or.inr (congrArg d.old h)
  · rintro (⟨z,h,rfl⟩|rfl)
    · exact ⟨z,(mem_succ d.zf z n).mpr (.inl h),rfl⟩
    · exact ⟨n,(mem_succ d.zf n n).mpr (.inr rfl),rfl⟩


/-! Finite parameter supports and ground-coded cuts. -/

def perm (g : Symmetry d.full) (hg : g ∈ d.group) : Symmetry d.restricted where
  condition := g.condition
  names := {
    toFun := fun a => ⟨g.names a.val,(d.stable g hg a.val).mpr a.property⟩
    invFun := fun a => ⟨g.names.symm a.val,(d.stable g hg _).mp (by
      rw [Equiv.apply_symm_apply]
      exact a.property)⟩
    left_inv := fun _ => Subtype.ext (g.names.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (g.names.apply_symm_apply _) }
  eqv_iff := fun p a b => g.eqv_iff p a.val b.val
  member_iff := fun p a b => g.member_iff p a.val b.val

theorem common_support {n : ℕ} (e : Fin n → d.A) :
    ∃ b, d.small b ∧ ∀ g, ∀ hg : g ∈ d.group, d.fixes g b →
      ∀ i, (d.perm g hg).names (e i) = e i := by
  induction n with
  | zero =>
    obtain ⟨b,hb⟩ := d.initial
    exact ⟨b,hb,fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,hb,h⟩ := ih (fun i => e i.succ)
    obtain ⟨c,hc,k⟩ := ((d.hereditary _).mp (e 0).property).2
    obtain ⟨s,hs,r⟩ := d.combine b c hb hc
    refine ⟨s,hs,?_⟩
    intro g hg hx i
    obtain ⟨l,m⟩ := r g hg hx
    exact Fin.cases (Subtype.ext (k g hg m)) (h g hg l) i

def Invariant (B : M) : Prop :=
  ∀ g ∈ d.group, ∀ a, E (g.names a).val B ↔ E a.val B

/-- HS names whose codes lie in the ground bound B. -/
def dom (B : M) : M := Classical.choose (d.zf.separation 3 d.test d.params B)

theorem dom_spec (B x : M) :
    E x (d.dom B) ↔ E x B ∧ ∃ a : d.A, d.code a = x :=
  (Classical.choose_spec (d.zf.separation 3 d.test d.params B) x).trans
    (and_congr_right fun _ => d.test_iff x)

theorem dom_name (B x : M) (hx : E x (d.dom B)) : IsName E d.S.carrier x := by
  obtain ⟨_,a,rfl⟩ := (d.dom_spec B x).mp hx
  exact a.val.property

def cutVars (n : ℕ) : Fin (3 + (n + 1) + 1) → Fin (3 + n + 2) :=
  Fin.cases 1 (Fin.addCases (fun i => (Fin.castAdd n i).succ.succ)
    (Fin.cases 0 (fun i => (Fin.natAdd 3 i).succ.succ)))

theorem cut_valuation {n : ℕ} (e : Fin n → M) (x p : M) :
    (fun i => extend x (extend p (Fin.addCases d.params e)) (cutVars n i)) =
      valuation d.params p (extend x e) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [cutVars, valuation, extend]
  · refine Fin.cases ?_ (fun l => ?_) k <;> simp [cutVars, valuation, extend]

/-- The graph is separated out of the actual product of the domain and P.
Every occurrence is an admissible child even before proving symmetry. -/
def cut {n : ℕ} (B : M) (φ : Formula (n+1)) (e : Fin n → d.A) : d.All :=
  ⟨graph d.zf ((d.lang.translate φ).rename (cutVars n))
    (Fin.addCases d.params (fun i => d.code (e i))) (d.dom B) d.S.carrier,
    name_of_relation_to_names d.zf (d.dom_name B) (graph_relation d.zf _ _ _ _)⟩

theorem cut_typed {n : ℕ} (B : M) (φ : Formula (n+1)) (e : Fin n → d.A) :
    IsRelation E (d.cut B φ e).val (d.dom B) d.S.carrier :=
  graph_relation d.zf _ _ _ _

theorem cut_child {n : ℕ} (B : M) (φ : Formula (n+1)) (e : Fin n → d.A)
    (c : d.All) (p : Condition d.S) (h : Rel E (d.cut B φ e).val c.val p.val) :
    d.HS c := by
  obtain ⟨_,a,ha⟩ := (d.dom_spec B c.val).mp (rel_typed d.zf (d.cut_typed B φ e) h).1
  exact (show a.val = c from Subtype.ext ha) ▸ a.property

theorem cut_occurs {n : ℕ} (B : M) (φ : Formula (n+1)) (e : Fin n → d.A)
    (c : d.A) (p : Condition d.S) :
    Rel E (d.cut B φ e).val (d.code c) p.val ↔
      E (d.code c) B ∧ Forces d.restricted p φ (extend c e) := by
  simp only [cut, rel_graph, d.dom_spec, realize_rename, d.cut_valuation]
  have h := realize_translate d.representation p φ (extend c e)
  rw [map_extend] at h
  exact ⟨fun ⟨⟨hc,_⟩,_,k⟩ => ⟨hc,h.mp k⟩,
    fun ⟨hc,k⟩ => ⟨⟨hc,c,rfl⟩,p.property,h.mpr k⟩⟩

theorem cut_HS {n : ℕ} (B : M) (hB : d.Invariant B)
    (φ : Formula (n+1)) (e : Fin n → d.A) : d.HS (d.cut B φ e) := by
  obtain ⟨b,hb,k⟩ := d.common_support e
  refine (d.hereditary _).mpr ⟨d.cut_child B φ e,b,hb,?_⟩
  intro g hg hfix
  apply d.names_ext
  intro x q
  obtain ⟨c,rfl⟩ := g.names.surjective x
  obtain ⟨p,rfl⟩ := g.condition.surjective q
  rw [d.action g hg]
  by_cases hc : d.HS c
  · let a : d.A := ⟨c,hc⟩
    let s := d.perm g hg
    refine (d.cut_occurs B φ e a p).trans (Iff.trans ?_
      (d.cut_occurs B φ e (s.names a) (s.condition p)).symm)
    have he : (fun i => s.names (e i)) = e := funext (k g hg hfix)
    have ht := forces_iff s p φ (extend a e)
    rw [map_extend,he] at ht
    exact and_congr (hB g hg c).symm ht.symm
  · exact iff_of_false (fun h => hc (d.cut_child B φ e c p h))
      (fun h => hc ((d.stable g hg c).mp (d.cut_child B φ e _ _ h)))

def satCut {n : ℕ} (B : M) (hB : d.Invariant B) (φ : Formula (n+1))
    (e : Fin n → d.A) : d.A := ⟨_,d.cut_HS B hB φ e⟩

theorem cut_spec {n : ℕ} (B : M) (hB : d.Invariant B) (φ : Formula (n+1))
    (e : Fin n → d.A) (x : d.Q) :
    d.R x (d.cl (d.satCut B hB φ e)) ↔
      (∃ c : d.A, E (d.code c) B ∧ x = d.cl c) ∧
      Realize d.R φ (extend x (fun i => d.cl (e i))) := by
  rw [d.mem_cl]
  constructor
  · rintro ⟨c,p,h,hp,rfl⟩
    obtain ⟨hc,hφ⟩ := (d.cut_occurs B φ e c p).mp h
    have hh := (d.truth φ (extend c e)).mpr ⟨p,hp,hφ⟩
    rw [map_extend] at hh
    exact ⟨⟨c,hc,rfl⟩,hh⟩
  · rintro ⟨⟨c,hc,rfl⟩,hφ⟩
    rw [← map_extend] at hφ
    obtain ⟨p,hp,h⟩ := (d.truth φ (extend c e)).mp hφ
    exact ⟨c,p,(d.cut_occurs B φ e c p).mpr ⟨hc,h⟩,hp,rfl⟩

def BoundedBy (B : M) (x : d.Q) : Prop := ∃ c : d.A, E (d.code c) B ∧ x = d.cl c

/-- Uniform bound on the codes of the resulting cuts. It is independent of
both the formula and the parameters, as needed for Power Set. -/
theorem bounded_cut (B : M) : ∃ U, ∀ (n : ℕ) (φ : Formula (n+1)) (e : Fin n → d.Q),
    (∀ x, Realize d.R φ (extend x e) → d.BoundedBy B x) →
    ∃ a : d.A, E (d.code a) U ∧ ∀ x, d.R x (d.cl a) ↔ Realize d.R φ (extend x e) := by
  obtain ⟨C,hBC,hC⟩ := d.orbitBound B
  refine ⟨power d.zf (product d.zf (d.dom C) d.S.carrier),?_⟩
  intro n φ e h
  choose v hv using fun i => d.onto (e i)
  refine ⟨d.satCut C hC φ v, (mem_power d.zf _ _).mpr
    ((relation_iff_subset_product d.zf _ _ _).mp (d.cut_typed C φ v)),?_⟩
  intro x
  rw [d.cut_spec,show (fun i => d.cl (v i)) = e from funext hv]
  refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
  obtain ⟨a,ha,eq⟩ := h x hx
  exact ⟨a,hBC _ ha,eq⟩

theorem comprehension (B : M) {n : ℕ} (φ : Formula (n+1)) (e : Fin n → d.Q)
    (h : ∀ x, Realize d.R φ (extend x e) → d.BoundedBy B x) :
    ∃ z, ∀ x, d.R x z ↔ Realize d.R φ (extend x e) := by
  obtain ⟨_,k⟩ := d.bounded_cut B
  obtain ⟨a,_,ha⟩ := k n φ e h
  exact ⟨d.cl a,ha⟩


/-! Elementary operations and power sets. -/

def family (a : d.A) := nameClosure d.zf a.val.property

theorem family_mem (a : d.A) : E (d.code a) (d.family a) :=
  (isNameClosure_nameClosure d.zf a.val.property).1

theorem descend {B : M} {a x : d.Q} (hB : ClosedNames E d.S.carrier B)
    (h : d.BoundedBy B a) (hx : d.R x a) : d.BoundedBy B x := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨b,p,hbp,_,eq⟩ := (d.mem_cl x c).mp hx
  exact ⟨b,(child_mem_closed d.zf hB hc hbp).1,eq⟩

theorem bounded_mem (a : d.A) (x : d.Q) (hx : d.R x (d.cl a)) :
    d.BoundedBy (d.family a) x :=
  d.descend (isNameClosure_nameClosure d.zf a.val.property).2.1 ⟨a,d.family_mem a,rfl⟩ hx

theorem pairing (a b : d.Q) : ∃ z, ∀ x, d.R x z ↔ x = a ∨ x = b := by
  obtain ⟨a,rfl⟩ := d.onto a
  obtain ⟨b,rfl⟩ := d.onto b
  let φ : Formula 3 := (.equal 0 1 : Formula 3).or (.equal 0 2)
  let e := extend (d.cl a) (extend (d.cl b) Fin.elim0)
  have hs (x) : Realize d.R φ (extend x e) ↔ x = d.cl a ∨ x = d.cl b :=
    realize_or _ _ _
  obtain ⟨z,hz⟩ := d.comprehension (pair d.zf (d.code a) (d.code b)) φ e (by
    intro x hx
    rcases (hs _).mp hx with eq|eq
    · exact ⟨a,(mem_pair d.zf _ _ _).mpr (.inl rfl),eq⟩
    · exact ⟨b,(mem_pair d.zf _ _ _).mpr (.inr rfl),eq⟩)
  exact ⟨z,fun x => (hz x).trans (hs x)⟩

theorem union_set (a : d.Q) : ∃ z, ∀ x, d.R x z ↔ ∃ y, d.R y a ∧ d.R x y := by
  obtain ⟨a,rfl⟩ := d.onto a
  let φ : Formula 2 := .exists_ (.and (.member 0 2) (.member 1 0))
  let e := extend (d.cl a) Fin.elim0
  have hs (x) : Realize d.R φ (extend x e) ↔ ∃ y, d.R y (d.cl a) ∧ d.R x y := by
    simp only [φ,realize_exists,realize_and,Realize]
    rfl
  obtain ⟨z,hz⟩ := d.comprehension (d.family a) φ e (by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := (hs x).mp hx
    exact d.descend (isNameClosure_nameClosure d.zf a.val.property).2.1
      (d.bounded_mem a y hy) hxy)
  exact ⟨z,fun x => (hz x).trans (hs x)⟩

theorem separation : Separation d.R := by
  intro n φ e a
  obtain ⟨a,rfl⟩ := d.onto a
  let ψ : Formula (n+2) := .and (.member 0 1) (φ.rename (Fin.cases 0 (fun i => i.succ.succ)))
  have hs (x) : Realize d.R ψ (extend x (extend (d.cl a) e)) ↔
      d.R x (d.cl a) ∧ Realize d.R φ (extend x e) := by
    simp only [ψ,realize_and,realize_rename]
    refine and_congr Iff.rfl ?_
    apply iff_of_eq
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  obtain ⟨z,hz⟩ := d.comprehension (d.family a) ψ (extend (d.cl a) e)
    (fun x h => d.bounded_mem a x ((hs x).mp h).1)
  exact ⟨z,fun x => (hz x).trans (hs x)⟩

theorem power_set (a : d.Q) : ∃ z, IsPowerset d.R a z := by
  obtain ⟨a,rfl⟩ := d.onto a
  obtain ⟨U,hU⟩ := d.bounded_cut (d.family a)
  apply d.comprehension U InternalFunctionFormulas.subsetFormula (extend (d.cl a) Fin.elim0)
  intro y hy
  change Subset d.R y (d.cl a) at hy
  let φ : Formula 3 := .and (.member 0 1) (.member 0 2)
  let e := extend (d.cl a) (extend y Fin.elim0)
  have hs (x) : Realize d.R φ (extend x e) ↔ d.R x (d.cl a) ∧ d.R x y :=
    realize_and _ _ _
  obtain ⟨b,hb,k⟩ := hU 2 φ e (fun x h => d.bounded_mem a x ((hs x).mp h).1)
  refine ⟨b,hb,d.ext _ _ ?_⟩
  intro x
  rw [k,hs]
  exact ⟨fun h => ⟨hy x h,h⟩,And.right⟩

/-! Partial Collection in the ground model bounds witnesses at the
*same* condition, so that no selection of witnesses inside G is needed. -/

/-- Context [p,x,pair,y,params,e]. -/
def witnessVars (n : ℕ) : Fin (3 + (n+2) + 1) → Fin (3+n+4) :=
  Fin.cases 0 (Fin.addCases (fun i => (Fin.castAdd n i).succ.succ.succ.succ)
    (Fin.cases 1 (Fin.cases 3 (fun i => (Fin.natAdd 3 i).succ.succ.succ.succ))))

def testVars (n : ℕ) : Fin 4 → Fin (3+n+4) :=
  Fin.cases 3 (fun i => (Fin.castAdd n i).succ.succ.succ.succ)

def witness {n : ℕ} (φ : Formula (n+2)) : Formula (3+n+2) :=
  .exists_ (.exists_ (.and (orderedPairAt 2 1 0)
    (.and (d.test.rename (testVars n))
      ((d.lang.translate φ).rename (witnessVars n)))))

theorem witness_valuation {n : ℕ} (e : Fin n → M) (z y x p : M) :
    (fun i => extend p (extend x (extend z (extend y (Fin.addCases d.params e))))
      (witnessVars n i)) = valuation d.params p (extend x (extend y e)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [witnessVars, valuation, extend]
  · refine Fin.cases ?_ (fun l => ?_) k
    · simp [witnessVars, valuation, extend]
      rfl
    · refine Fin.cases ?_ (fun m => ?_) l <;> simp [witnessVars, valuation, extend]
      rfl

theorem test_valuation {n : ℕ} (e : Fin n → M) (z y x p : M) :
    (fun i => extend p (extend x (extend z (extend y (Fin.addCases d.params e))))
      (testVars n i)) = extend y d.params := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [testVars, extend]

theorem witness_spec {n : ℕ} (φ : Formula (n+2)) (v : Fin n → d.A)
    (x : d.A) (p : Condition d.S) (y : M) :
    Realize E (d.witness φ) (extend (orderedPair d.zf (d.code x) p.val)
      (extend y (Fin.addCases d.params (fun i => d.code (v i))))) ↔
      ∃ a : d.A, d.code a = y ∧ Forces d.restricted p φ (extend x (extend a v)) := by
  simp only [witness,realize_exists,realize_and,realize_orderedPairAt,realize_rename,
    d.test_valuation,d.witness_valuation,d.test_iff]
  constructor
  · rintro ⟨x',p',hp,⟨a,rfl⟩,hf⟩
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff d.zf (d.code x) p.val x' p').mp
      ((isOrderedPair_iff d.zf _ _ _).mp hp)
    refine ⟨a,rfl,?_⟩
    apply (realize_translate d.representation p φ (extend x (extend a v))).mp
    simpa only [map_extend] using hf
  · rintro ⟨a,rfl,hf⟩
    refine ⟨d.code x,p.val,(isOrderedPair_iff d.zf _ _ _).mpr rfl,⟨a,rfl⟩,?_⟩
    have h := (realize_translate d.representation p φ (extend x (extend a v))).mpr hf
    simpa only [map_extend] using h

theorem collection : InternalSetNameReplacement.Collection d.R := by
  intro n φ e a h
  obtain ⟨a,rfl⟩ := d.onto a
  choose v hv using fun i => d.onto (e i)
  have eq : (fun i => d.cl (v i)) = e := funext hv
  obtain ⟨B,hB⟩ := InternalCollection.partial_collection d.zf (d.witness φ)
    (Fin.addCases d.params (fun i => d.code (v i)))
    (product d.zf (d.family a) d.S.carrier)
  obtain ⟨C,hBC,hC⟩ := d.orbitBound B
  let ψ : Formula 1 := .equal 0 0
  refine ⟨d.cl (d.satCut C hC ψ Fin.elim0),?_⟩
  intro x hx
  obtain ⟨c,hc,rfl⟩ := d.bounded_mem a x hx
  obtain ⟨y,hy⟩ := h _ hx
  obtain ⟨y,rfl⟩ := d.onto y
  have hh : Realize d.R φ (fun i => d.cl (extend c (extend y v) i)) := by
    rw [map_extend,map_extend,eq]
    exact hy
  obtain ⟨p,hp,hf⟩ := (d.truth φ _).mp hh
  have hpair := (mem_product d.zf (orderedPair d.zf (d.code c) p.val) (d.family a)
    d.S.carrier).mpr ⟨d.code c,hc,p.val,p.property,rfl⟩
  obtain ⟨z,hz,hw⟩ := hB _ hpair ⟨d.code y,(d.witness_spec φ v c p _).mpr ⟨y,rfl,hf⟩⟩
  obtain ⟨b,rfl,hb⟩ := (d.witness_spec φ v c p z).mp hw
  refine ⟨d.cl b,(d.cut_spec C hC ψ Fin.elim0 _).mpr ⟨⟨b,hBC _ hz,rfl⟩,rfl⟩,?_⟩
  have ht := (d.truth φ (extend c (extend b v))).mpr ⟨p,hp,hb⟩
  rw [map_extend,map_extend,eq] at ht
  exact ht

/-- All nine fields of pure ZF in the quotient of the symmetric names. -/
theorem zfModel : ZFModel d.R where
  extensionality := d.ext
  empty_set := ⟨_,d.empty⟩
  pairing := d.pairing
  union := d.union_set
  power_set := d.power_set
  infinity := d.infinity
  separation := d.separation
  replacement := InternalSetNameReplacement.replacement_of_collection _ d.collection d.separation
  foundation := d.foundation

theorem countable [Countable M] : Countable d.Q := by
  infer_instance

end System

/-! A presentation by permutations of *conditions* only. The following
construction lifts these permutations using the repository's ground name
recursion. In particular neither equivariance of forcing nor existence of
a name action needs to be provided by an application. -/

/-- Each key codes a condition permutation in the ground model. Its external
permutation of M can be taken to be the identity off the condition carrier.
Faithfulness means that different keys act differently on conditions.
Support indices can be ground sets of coordinates. -/
structure Presentation (E : M → M → Prop) where
  zf : ZFModel E
  S : Poset E
  r : M
  order : ∀ p q : Condition S, Rel E r p.val q.val ↔ p ≤ q
  top : Condition S
  greatest : ∀ p : Condition S, p ≤ top
  keys : M
  perm : {k : M // E k keys} → M ≃ M
  law : ∀ k, InternalNameAssignments.Symmetry E S.carrier r k.val (perm k)
  faithful : ∀ i j, (∀ p : Condition S, perm i p.val = perm j p.val) → i = j
  unit : {k : M // E k keys}
  unit_spec : perm unit = Equiv.refl M
  comp : ∀ i j, ∃ k, perm k = (perm j).trans (perm i)
  inv : ∀ i, ∃ j, perm j = (perm i).symm
  top_fixed : ∀ i, perm i top.val = top.val
  data : M
  small : M → Prop
  fixes : {k : M // E k keys} → M → Prop
  initial : ∃ b, small b
  combine : ∀ b c, small b → small c → ∃ d, small d ∧
    ∀ g, fixes g d → fixes g b ∧ fixes g c
  transport : ∀ g b, small b → ∃ c, small c ∧
    ∀ h, fixes h c → ∃ k, fixes k b ∧
      (perm g).trans (perm h) = (perm k).trans (perm g)
  smallTest : Formula 2
  small_spec : ∀ b, Realize E smallTest (extend b (extend data Fin.elim0)) ↔ small b
  fixesTest : Formula 3
  fixes_spec : ∀ b i, Realize E fixesTest (extend b (extend i (extend data Fin.elim0))) ↔
    ∃ k, fixes k b ∧ k.val = i

namespace Presentation
variable (p : Presentation E)

abbrev Key := {k : M // E k p.keys}
abbrev F := InternalSetNameForcing.atomic p.zf p.S p.r p.order
abbrev N := Name E p.S.carrier

def lift (k : p.Key) : Symmetry p.F :=
  InternalNameAssignments.forcingAction p.S p.zf p.order (p.law k)

theorem inj : Function.Injective p.lift := by
  intro i j h
  apply p.faithful
  intro q
  exact congrArg (fun s : Symmetry p.F => (s.condition q).val) h

def index : Symmetry p.F → p.Key :=
  letI : Nonempty p.Key := ⟨p.unit⟩
  Function.invFun p.lift

theorem index_lift (k : p.Key) : p.index (p.lift k) = k := by
  letI : Nonempty p.Key := ⟨p.unit⟩
  exact Function.leftInverse_invFun p.inj k

theorem lift_comp (i j k : p.Key) (h : p.perm k = (p.perm j).trans (p.perm i)) (a : p.N) :
    (p.lift k).names a = (p.lift i).names ((p.lift j).names a) := by
  have hk := (p.law k).perm
  rw [h] at hk
  exact Subtype.ext (InternalNameAssignments.act_compose p.zf (p.law j).perm
    (p.law i).perm hk a.property).symm

theorem lift_unit (a : p.N) : (p.lift p.unit).names a = a := by
  have h := p.lift_comp p.unit p.unit p.unit (by rw [p.unit_spec]; rfl) a
  exact (p.lift p.unit).names.injective h.symm

theorem symm_ext (i j : Symmetry p.F) (hc : i.condition = j.condition)
    (hn : i.names = j.names) : i = j := by
  cases i
  cases j
  simp only at hc hn
  subst_vars
  rfl

theorem lift_inv (i j : p.Key) (h : p.perm j = (p.perm i).symm) :
    p.lift j = (p.lift i).symm := by
  apply p.symm_ext
  · ext q
    exact congrArg (fun e : M ≃ M => e q.val) h
  · apply Equiv.ext
    intro a
    apply (p.lift i).names.injective
    change _ = (p.lift i).names ((p.lift i).names.symm a)
    rw [Equiv.apply_symm_apply,← p.lift_comp i j p.unit _ a,p.lift_unit]
    rw [p.unit_spec,h]
    exact (Equiv.symm_trans_self _).symm

theorem occurs (k : p.Key) (a c : p.N) (q : Condition p.S) :
    Rel E ((p.lift k).names a).val ((p.lift k).names c).val ((p.lift k).condition q).val ↔
      Rel E a.val c.val q.val := by
  have h := InternalNameAssignments.action p.zf (p.law k).perm
  refine ((h.2 a.val a.property _ _)).trans ?_
  constructor
  · rintro ⟨b,r,hbr,hb,hr⟩
    have ht := name_child p.zf a.property hbr
    have h1 : c = (⟨b,ht.1⟩ : p.N) := (p.lift k).names.injective (Subtype.ext hb)
    have h2 : q = (⟨r,ht.2⟩ : Condition p.S) := (p.lift k).condition.injective (Subtype.ext hr)
    rw [h1,h2]
    exact hbr
  · intro h'
    exact ⟨c.val,q.val,h',rfl,rfl⟩

/-- Lift an arbitrary ground-generic filter and the coded support data to
the symmetric system. -/
def system (G : Set (Condition p.S)) (hG : Generic p.S G) : System E where
  zf := p.zf
  S := p.S
  r := p.r
  order := p.order
  top := p.top
  greatest := p.greatest
  G := G
  gen := hG
  data := p.data
  group := Set.range p.lift
  small := p.small
  fixes g := p.fixes (p.index g)
  initial := p.initial
  combine b c hb hc := by
    obtain ⟨d,hd,h⟩ := p.combine b c hb hc
    exact ⟨d,hd,fun g _ => h (p.index g)⟩
  keys := p.keys
  idx g := (p.index g).val
  index_spec i := by
    constructor
    · intro hi
      let k : p.Key := ⟨i,hi⟩
      exact ⟨p.lift k,⟨k,rfl⟩,congrArg Subtype.val (p.index_lift k)⟩
    · rintro ⟨g,_,rfl⟩
      exact (p.index g).property
  unit := ⟨p.lift p.unit,⟨p.unit,rfl⟩,p.lift_unit⟩
  comp := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨k,h⟩ := p.comp i j
    exact ⟨p.lift k,⟨k,rfl⟩,p.lift_comp i j k h⟩
  inverse := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,h⟩ := p.inv i
    exact ⟨j,p.lift_inv i j h⟩
  top_fixed := by
    rintro _ ⟨i,rfl⟩
    exact Subtype.ext (p.top_fixed i)
  transport := by
    rintro _ ⟨i,rfl⟩ b hb
    obtain ⟨c,hc,r⟩ := p.transport i b hb
    refine ⟨c,hc,?_⟩
    rintro _ ⟨j,rfl⟩ hj
    rw [p.index_lift] at hj
    obtain ⟨k,hk,h⟩ := r j hj
    refine ⟨p.lift k,⟨k,rfl⟩,by rwa [p.index_lift],?_⟩
    intro a
    obtain ⟨l,hl⟩ := p.comp j i
    exact (p.lift_comp j i l hl a).symm.trans (p.lift_comp i k l (hl.trans h) a)
  smallTest := p.smallTest
  small_spec := p.small_spec
  fixesTest := p.fixesTest
  fixes_spec b i := by
    rw [p.fixes_spec]
    constructor
    · rintro ⟨k,hk,rfl⟩
      refine ⟨p.lift k,⟨k,rfl⟩,?_,?_⟩ <;> simp only [p.index_lift,hk]
    · rintro ⟨g,_,h,e⟩
      exact ⟨p.index g,h,e⟩
  actionTest := InternalNameAssignments.valueAt 0 1 3 2
  action_spec := by
    rintro _ ⟨k,rfl⟩ a y
    rw [p.index_lift, InternalNameAssignments.realize_valueAt]
    change InternalNameAssignments.Value E p.S.carrier k.val a.val y ↔
      y = InternalNameAssignments.act p.zf p.S.carrier k.val a.val
    have h := InternalNameAssignments.value_act p.zf k.val a.property
    exact ⟨fun hy => InternalNameAssignments.unique p.zf hy h,fun e => e.symm ▸ h⟩
  action := by
    rintro _ ⟨k,rfl⟩
    exact p.occurs k

theorem exists_extension [Countable M] (q : Condition p.S) :
    ∃ (G : Set (Condition p.S)) (hG : Generic p.S G), q ∈ G ∧
      Countable (p.system G hG).Q ∧ ZFModel (p.system G hG).R := by
  obtain ⟨G,hG,hq⟩ := GroundPoset.exists_generic p.S q
  exact ⟨G,hG,hq,(p.system G hG).countable,(p.system G hG).zfModel⟩

end Presentation

end
end Berkeley.Symmetric
