import Boffa.InternalReflection
import Boffa.InternalDefinabilityAdequacy

/-! ZF for the concrete hierarchy over a set, using actual internal reflection
for each standard instance of Separation and Replacement. -/
namespace Boffa.InternalHierarchyZF

open MembershipLanguage InternalSets InternalFunctionFormulas InternalOrdinals
  InternalOmega InternalConstructibleClass InternalClassRelativization
  InternalSatisfactionHierarchy InternalDefinabilityAdequacy InternalReflection

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E) (A : M)
abbrev Inner (E : M → M → Prop) (A : M) := {x // InHierarchy E A x}
abbrev innerMem (E : M → M → Prop) (A : M) := onClass E (InHierarchy E A)
local notation "L" => Inner E A
local notation "J" => innerMem E A

include hz in
theorem params_in_one_level {n} (v : Fin n → L) :
    ∃ β V, IsLevel E A β V ∧ ∀ i, E (v i).val V := by
  induction n with
  | zero => exact ⟨_,_,isLevel_zero hz A,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨α,V,hV,hv⟩ := v 0 |>.property
    obtain ⟨β,W,hW,hw⟩ := ih (fun i => v i.succ)
    obtain ⟨γ,X,hX,hsub,hsub'⟩ := larger_level hz hV hW
    exact ⟨γ,X,hX,Fin.cases (hsub _ hv) (fun i => hsub' _ (hw i))⟩

include hz in
/-- A class-definable subclass with an ambient set bound of class members
is a set of the hierarchy. The reflecting stage contains all those members
and the finite tuple of parameters. -/
theorem definable_set {n} (φ : Formula (n+1)) (v : Fin n → L) (X : M)
    (hX : ∀ x, E x X → InHierarchy E A x)
    (spec : ∀ x : L, E x.val X ↔ Realize J φ (extend x v)) :
    InHierarchy E A X := by
  obtain ⟨β,V,_,hV,hXV⟩ := exists_stage_bound hz A X hX
  obtain ⟨γ,W,hW,hv⟩ := params_in_one_level hz A v
  obtain ⟨α,U,hU,hVU,hWU⟩ := larger_level hz hV hW
  obtain ⟨δ,T,hαδ,hT,hTT⟩ := exists_reflecting_stage hz φ A α (isOrdinal_of_isLevel hU)
  have sub := levels_subset_of_mem hz hU hT hαδ
  have inT : ∀ x, E x X → E x T := fun x hx => sub x (hVU x (hXV x hx))
  have hv' : ∀ i, E (v i).val T := fun i => sub _ (hWU _ (hv i))
  refine mem_of_level (isLevel_successor hz hT)
    (standard_definable_mem_Def hz φ (fun i => (v i).val) hv' (fun x => ?_))
  have step (hx : E x T) :
      InternalFormulaCompilation.RealizeWithin E T φ (extend x (fun i => (v i).val)) ↔
        Realize J φ (extend (⟨x,mem_of_level hT hx⟩ : L) v) :=
    (reflect_of_closed φ (contains_stage_members hT) hTT _ (Fin.cases hx hv')).trans (by
      rw [realize_subtype,MembershipLanguage.map_extend])
  exact ⟨fun hx => ⟨inT x hx,(step (inT x hx)).mpr ((spec ⟨x,hX x hx⟩).mp hx)⟩,
    fun ⟨hx,hφ⟩ => (spec ⟨x,mem_of_level hT hx⟩).mpr ((step hx).mp hφ)⟩

include hz in
theorem inner_transitive_iff (x : L) :
    Transitive J x ↔ Transitive E x.val := by
  constructor
  · intro h y hy z hz'
    let b : L := ⟨y,mem_of_mem hz x.property hy⟩
    let c : L := ⟨z,mem_of_mem hz b.property hz'⟩
    exact h b hy c hz'
  · exact fun h y hy z hz' => h y.val hy z.val hz'

include hz in
theorem ordinal_iff (x : L) : IsOrdinal J x ↔ IsOrdinal E x.val := by
  constructor
  · intro h
    refine ⟨(inner_transitive_iff hz A x).mp h.1,?_,?_⟩
    · intro y hy
      exact (inner_transitive_iff hz A (⟨y,mem_of_mem hz x.property hy⟩ : L)).mp (h.2.1 _ hy)
    · intro y hy z hz'
      let y' : L := ⟨y,mem_of_mem hz x.property hy⟩
      let z' : L := ⟨z,mem_of_mem hz x.property hz'⟩
      rcases h.2.2 y' hy z' hz' with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr h)
  · intro h
    refine ⟨(inner_transitive_iff hz A x).mpr h.1,?_,?_⟩
    · exact fun y hy => (inner_transitive_iff hz A y).mpr (h.2.1 _ hy)
    · intro y hy z hz'
      rcases h.2.2 y.val hy z.val hz' with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h)

include hz in
include hz in
theorem contains_ordinals : ∀ β, IsOrdinal E β → InHierarchy E A β := by
  classical
  intro β hβ
  by_contra hbad
  let p : Formula 2 := (inHierarchyAt 1 0).neg
  let v : Fin 1 → M := fun _ => A
  have spec x : Realize E p (extend x v) ↔ ¬ InHierarchy E A x := by
    simp only [p,realize_neg,realize_inHierarchyAt]
    rfl
  have ho := isOrdinal_succ hz hβ
  obtain ⟨δ,hδ,_⟩ := definable_min hz (succ hz β) ho p v
    ⟨β,(mem_succ hz _ _).mpr (Or.inr rfl),(spec β).mpr hbad⟩
  have hδOrd := isOrdinal_of_mem ho hδ.1
  have hδBad := (spec δ).mp hδ.2.1
  have hclass : ∀ x, E x δ → InHierarchy E A x := by
    intro x hx
    exact Classical.byContradiction (fun hn => hδ.2.2 x (ho.1 δ hδ.1 _ hx) ((spec x).mpr hn) hx)
  apply hδBad
  refine definable_set hz A ordinalFormula Fin.elim0 δ hclass (fun x => ?_)
  rw [realize_ordinalFormula]
  change E x.val δ ↔ IsOrdinal J x
  rw [ordinal_iff hz A x]
  refine ⟨isOrdinal_of_mem hδOrd,fun hx => ?_⟩
  rcases ordinal_trichotomy hz hx hδOrd with h|h|h
  · exact h
  · exact (hδBad (h ▸ x.property)).elim
  · exact (hδBad (mem_of_mem hz x.property h)).elim

theorem pair_mem_class (x y : L) : InHierarchy E A (pair hz x.val y.val) := by
  apply definable_set hz A ((Formula.equal 0 1).or (.equal 0 2))
    (extend x (extend y Fin.elim0)) (pair hz x.val y.val)
  · intro a ha
    rcases (mem_pair hz _ _ _).mp ha with h|h
    · exact h.symm ▸ x.property
    · exact h.symm ▸ y.property
  · intro a
    rw [mem_pair hz,realize_or]
    exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm

theorem union_mem_class (x : L) : InHierarchy E A (union hz x.val) := by
  apply definable_set hz A (n := 1) ((Formula.member 0 2).and (.member 1 0)).exists_ (fun _ => x) (union hz x.val)
  · intro a ha
    obtain ⟨b,hb,hab⟩ := (mem_union hz _ _).mp ha
    exact mem_of_mem hz (mem_of_mem hz x.property hb) hab
  · intro a
    rw [mem_union hz,realize_exists]
    simp only [realize_and,Realize]
    exact ⟨fun ⟨b,hb,hab⟩ => ⟨⟨b,mem_of_mem hz x.property hb⟩,hb,hab⟩,
      fun ⟨b,hb,hab⟩ => ⟨b.val,hb,hab⟩⟩

include hz in
theorem subset_iff (x y : L) : Subset J x y ↔ Subset E x.val y.val :=
  ⟨fun h a ha => h ⟨a,mem_of_mem hz x.property ha⟩ ha,fun h a ha => h a.val ha⟩

include hz in
theorem exists_inner_power (x : L) :
    ∃ p : L, IsPowerset J x p := by
  obtain ⟨p,hp⟩ := hz.separation 1 (inHierarchyAt 1 0) (fun _ => A) (power hz x.val)
  have spec y : E y p ↔ Subset E y x.val ∧ InHierarchy E A y := by
    rw [hp,realize_inHierarchyAt,mem_power hz]
    rfl
  let φ : Formula 2 := .all (.implies (.member 0 1) (.member 0 2))
  have hp' : InHierarchy E A p := by
    apply definable_set hz A φ (fun _ => x) p (fun y hy => ((spec y).mp hy).2)
    intro y
    exact (spec y.val).trans ((and_iff_left y.property).trans (subset_iff hz A y x).symm)
  exact ⟨⟨p,hp'⟩,fun y => (spec y.val).trans
    ((and_iff_left y.property).trans (subset_iff hz A y x).symm)⟩

def sepFormula {n} (p : Formula (n+1)) : Formula (n+2) :=
  (Formula.member 0 1).and (p.rename (Fin.cases 0 (fun i => i.succ.succ)))

theorem sep_spec {N : Type u} {D : N → N → Prop} {n} (p : Formula (n+1))
    (x a : N) (v : Fin n → N) :
    Realize D (sepFormula p) (extend x (extend a v)) ↔ D x a ∧ Realize D p (extend x v) := by
  simp only [sepFormula,realize_and,realize_rename,Realize]
  have h : (fun i => extend x (extend a v) (Fin.cases 0 (fun j => j.succ.succ) i)) = extend x v := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  rw [h]
  rfl

include hz in
include hz in
theorem separation : Separation J := by
  intro n p v a
  let ψ := (hierarchyFormula p).rename swapHead
  obtain ⟨X,hX⟩ := hz.separation (n+1) ψ (extend A (fun i => (v i).val)) a.val
  have sub x (hx : E x X) := mem_of_mem hz a.property ((hX x).mp hx).1
  have spec (x : L) : E x.val X ↔ J x a ∧ Realize J p (extend x v) := by
    rw [hX,realize_rename,swapHead_valuation,hierarchy_spec,realize_subtype,map_extend]
    rfl
  have hClass := definable_set hz A (sepFormula p) (extend a v) X sub
    (fun x => (spec x).trans (sep_spec p x a v).symm)
  exact ⟨⟨X,hClass⟩,spec⟩

def repGraph {n} (p : Formula (n+2)) : Formula (n+3) :=
  (inHierarchyAt 2 1).and
    ((hierarchyFormula p).rename (Fin.cases 2 (Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ)))))

theorem rep_graph_spec {n} (p : Formula (n+2)) (v : Fin n → L) (x : L) (y : M) :
    Realize E (repGraph p) (extend x.val (extend y (extend A (fun i => (v i).val)))) ↔
      ∃ hy : InHierarchy E A y, Realize J p (extend x (extend ⟨y,hy⟩ v)) := by
  have he :
      (fun i => extend x.val (extend y (extend A (fun i => (v i).val)))
        (Fin.cases 2 (Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))) i)) =
          extend A (extend x.val (extend y (fun i => (v i).val))) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    exact Fin.cases rfl (fun l => rfl) k
  rw [repGraph,realize_and,realize_inHierarchyAt,realize_rename,he,hierarchy_spec]
  constructor
  · rintro ⟨hy,h⟩
    refine ⟨hy,(realize_subtype _ p _).mpr ?_⟩
    simpa only [map_extend] using h
  · rintro ⟨hy,h⟩
    refine ⟨hy,?_⟩
    simpa only [map_extend] using (realize_subtype _ p _).mp h

def repImage {n} (p : Formula (n+2)) : Formula (n+2) :=
  ((Formula.member 0 2).and (p.rename (Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))))).exists_

theorem rep_image_spec {N : Type u} {D : N → N → Prop} {n}
    (p : Formula (n+2)) (a y : N) (v : Fin n → N) :
    Realize D (repImage p) (extend y (extend a v)) ↔
      ∃ x, D x a ∧ Realize D p (extend x (extend y v)) := by
  simp only [repImage,realize_exists,realize_and,Realize,realize_rename]
  have he x : (fun i => extend x (extend y (extend a v))
      (Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ)) i)) = extend x (extend y v) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun k => rfl) j
  simp only [he]
  rfl

include hz in
include hz in
theorem replacement : Replacement J := by
  intro n p v a hfun
  let w := extend A (fun i => (v i).val)
  have htotal : ∀ x, E x a.val → ∃! y, Realize E (repGraph p) (extend x (extend y w)) := by
    intro x hx
    let x' : L := ⟨x,mem_of_mem hz a.property hx⟩
    obtain ⟨y,hy,hu⟩ := hfun x' hx
    refine ⟨y.val,(rep_graph_spec A p v x' y.val).mpr ⟨y.property,hy⟩,?_⟩
    intro z hz'
    obtain ⟨hzC,hp⟩ := (rep_graph_spec A p v x' z).mp hz'
    exact congrArg Subtype.val (hu ⟨z,hzC⟩ hp)
  obtain ⟨X,hX⟩ := hz.replacement (n+1) (repGraph p) w a.val htotal
  have hsub y (hy : E y X) : InHierarchy E A y := by
    obtain ⟨x,hx,hp⟩ := (hX y).mp hy
    obtain ⟨h,_⟩ := (rep_graph_spec A p v ⟨x,mem_of_mem hz a.property hx⟩ y).mp hp
    exact h
  have spec (y : L) : E y.val X ↔ ∃ x : L, J x a ∧ Realize J p (extend x (extend y v)) := by
    rw [hX]
    constructor
    · rintro ⟨x,hx,hp⟩
      let x' : L := ⟨x,mem_of_mem hz a.property hx⟩
      obtain ⟨_,hφ⟩ := (rep_graph_spec A p v x' y.val).mp hp
      exact ⟨x',hx,hφ⟩
    · rintro ⟨x,hx,hp⟩
      exact ⟨x.val,hx,(rep_graph_spec A p v x y.val).mpr ⟨y.property,hp⟩⟩
  have hc := definable_set hz A (repImage p) (extend a v) X hsub
    (fun y => (spec y).trans (rep_image_spec p a y v).symm)
  exact ⟨⟨X,hc⟩,spec⟩

include hz in
/-- The pure membership structure of the concrete hierarchy is an inner ZF
model in the ambient model's sense, including the complete standard schemas. -/
theorem zfModel : ZFModel J where
  extensionality a b h := Subtype.ext (hz.extensionality _ _ (by
    intro x
    constructor
    · intro hx
      exact (h ⟨x,mem_of_mem hz a.property hx⟩).mp hx
    · intro hx
      exact (h ⟨x,mem_of_mem hz b.property hx⟩).mpr hx))
  empty_set := ⟨⟨empty hz,empty_mem hz A⟩,fun x => mem_empty hz x.val⟩
  pairing a b := ⟨⟨pair hz a.val b.val,pair_mem_class hz A a b⟩,fun x =>
    (mem_pair hz _ _ _).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)⟩
  union a := ⟨⟨union hz a.val,union_mem_class hz A a⟩,fun x =>
    (mem_union hz _ _).trans ⟨fun ⟨y,hy,hxy⟩ => ⟨⟨y,mem_of_mem hz a.property hy⟩,hy,hxy⟩,
      fun ⟨y,hy,hxy⟩ => ⟨y.val,hy,hxy⟩⟩⟩
  power_set := exists_inner_power hz A
  infinity := by
    refine ⟨⟨omega hz,contains_ordinals hz A _ (omega_isOrdinal hz)⟩,
      ⟨empty hz,empty_mem hz A⟩,fun x => mem_empty hz x.val,empty_mem_omega hz,?_⟩
    intro x hx
    have hs := succ_mem_omega hz hx
    exact ⟨⟨succ hz x.val,contains_ordinals hz A _ (natural_isOrdinal hz hs)⟩,
      fun y => (mem_succ hz _ _).trans (or_congr Iff.rfl Subtype.ext_iff.symm),hs⟩
  separation := separation hz A
  replacement := replacement hz A
  foundation a h := by
    obtain ⟨x,hx,hx'⟩ := hz.foundation a.val (by obtain ⟨x,hx⟩ := h; exact ⟨x.val,hx⟩)
    exact ⟨⟨x,mem_of_mem hz a.property hx⟩,hx,fun y hy => hx' y.val hy⟩

end Boffa.InternalHierarchyZF
