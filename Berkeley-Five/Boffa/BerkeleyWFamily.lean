import Boffa.BerkeleyWNamesData
import Boffa.BerkeleyBridge

/-! Sections 6–7. A single ground graph for the whole family, and the two
incidence relations in the symmetric model. -/
namespace Berkeley
open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalUnboundedFunctions InternalNameOperations
  InternalCardinalProducts InternalCheckNames InternalDisplacement
  GroundNameMap Symmetric WNames WCode ForcingSymmetry
noncomputable section
variable {M : Type} {E : M → M → Prop} (d : System E)

namespace Symmetric.System
theorem name_table {A : M} {τ : Domain E A → d.A} (h : DefinableNames d.code τ) :
    ∃ f, ∀ x : Domain E A, ∀ y, Rel E f x.val y ↔ y = d.code (τ x) := by
  obtain ⟨B,hB⟩ := exists_name_image d.zf h
  refine ⟨graph d.zf h.graph h.params A B,fun x y => ?_⟩
  rw [rel_graph,h.graph_iff x]
  exact ⟨fun h => h.2.2,fun he => ⟨x.property,(hB y).mpr ⟨x,he.symm⟩,he⟩⟩

theorem fixed_set (L : M) (h : ∀ F ∈ d.group, ∀ a : d.All, E a.val L →
    E (F.names a).val L) : ∀ F ∈ d.group, ∀ a : d.All, E a.val L ↔ E (F.names a).val L := by
  intro F hF a
  refine ⟨h F hF a,fun ha => ?_⟩
  have k := h F.symm (d.inverse F hF) _ ha
  change E (F.names.symm (F.names a)).val L at k
  rwa [Equiv.symm_apply_apply] at k

theorem stable_set (L : M) (h : ∀ F ∈ d.group, ∀ a : d.All, E a.val L →
    E (F.names a).val L) : d.Stabilized L := by
  obtain ⟨s,hs⟩ := d.initial
  exact ⟨s,hs,fun F hF _ => d.fixed_set L h F hF⟩

theorem gathered {A : M} {τ : Domain E A → d.A} (h : DefinableNames d.code τ)
    (hfix : ∀ F ∈ d.group, ∀ x, ∃ y, F.names (τ x).val = (τ y).val) :
    ∃ Y : d.Q, ∀ z, d.R z Y ↔ ∃ x, z = d.cl (τ x) := by
  obtain ⟨L,hL⟩ := exists_name_image d.zf h
  have hl : d.Admitted L := by
    intro a ha
    obtain ⟨x,rfl⟩ := (hL a).mp ha
    exact ⟨τ x,rfl⟩
  have hs : d.Stabilized L := by
    apply d.stable_set
    intro F hF a ha
    obtain ⟨x,hx⟩ := (hL _).mp ha
    obtain ⟨y,hy⟩ := hfix F hF x
    rw [← show (τ x).val = a from Subtype.ext hx,hy]
    exact (hL _).mpr ⟨y,rfl⟩
  refine ⟨d.cl (d.gather L hl hs),fun z => ?_⟩
  rw [d.gather_mem]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨x,hx⟩ := (hL _).mp ha
    exact ⟨x,congrArg d.cl (d.code_inj hx).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨τ x,(hL _).mpr ⟨x,rfl⟩,rfl⟩

end Symmetric.System

namespace WNames
variable {S D I R T X : M} (h : Family d.zf S D I R T X)
  (ac : Action d I R T) (c : Copies d I R T)

structure Fiber (d : System E) (I R T : M) (A : M) : Prop where
  shape : ∀ x, E x A → Shape d.zf I x
  act : ∀ x g, E x A → Automorphism E I R T g → ∃ x', E x' A ∧ Moves d.zf g x x'

def fiber {s A : M} (hs : Rel E X s A) : Fiber d I R T A :=
  ⟨fun x => h.shaped s A x hs,fun x g hx => h.act s A x g hs hx⟩

variable {A B : M}
def point (a : Fiber d I R T A) (x : Domain E A) : d.A :=
  c.copy x.val (a.shape _ x.property)

def bag (a : Fiber d I R T A) : M :=
  Classical.choose (exists_name_image d.zf (c.definable a.shape))

theorem bag_iff (a : Fiber d I R T A) (z : M) :
    E z (bag d c a) ↔ ∃ x : Domain E A, d.code (point d c a x) = z :=
  Classical.choose_spec (exists_name_image d.zf (c.definable a.shape)) z

theorem bag_adm (a : Fiber d I R T A) : d.Admitted (bag d c a) := by
  intro z hz
  obtain ⟨x,hx⟩ := (bag_iff d c a z).mp hz
  exact ⟨_,hx.symm⟩

theorem point_move (a : Fiber d I R T A) (F) (hF : F ∈ d.group) {C g : M}
    (l : Lift d I R T F C g) (x y : Domain E A) (hm : Moves d.zf g x.val y.val) :
    F.names (point d c a x).val = (point d c a y).val :=
  congrArg Subtype.val (c.action F hF C g l _ _ _ _ hm)

include ac in
theorem bag_forward (a : Fiber d I R T A) (F) (hF : F ∈ d.group)
    (z : d.All) (hz : E z.val (bag d c a)) : E (F.names z).val (bag d c a) := by
  obtain ⟨x,hx⟩ := (bag_iff d c a _).mp hz
  obtain ⟨C,g,l⟩ := ac.lifts F hF
  obtain ⟨y,hy,hm⟩ := a.act x.val g x.property l.over.1
  rw [← show (point d c a x).val = z from Subtype.ext hx,
    point_move d c a F hF l x ⟨y,hy⟩ hm]
  exact (bag_iff d c a _).mpr ⟨_,rfl⟩

def copiesOf (a : Fiber d I R T A) : d.A :=
  d.gather _ (bag_adm d c a) (d.stable_set _ (bag_forward d ac c a))

theorem copies_fixed (a : Fiber d I R T A) (F) (hF : F ∈ d.group) :
    (d.perm F hF).names (copiesOf d ac c a) = copiesOf d ac c a :=
  Subtype.ext (d.gather_action _ _ _ _ _ _ F hF (d.fixed_set _ (bag_forward d ac c a) F hF))

theorem cover (a : Fiber d I R T A) (z : d.Q) :
    d.R z (d.cl (copiesOf d ac c a)) ↔ ∃ x, z = d.cl (point d c a x) := by
  rw [copiesOf,d.gather_mem]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,hx⟩ := (bag_iff d c a _).mp hu
    exact ⟨x,congrArg d.cl (d.code_inj hx).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(bag_iff d c a _).mpr ⟨x,rfl⟩,rfl⟩


theorem joint_table :
    ∃ f, ∀ s A, ∀ hs : Rel E X s A, ∀ x : Domain E A, ∀ v,
      Rel E f x.val v ↔ v = d.code (point d c (fiber d h hs) x) := by
  let V := union d.zf (fullRange d.zf h.fn)
  have parts (x) : E x V ↔ ∃ s A, Rel E X s A ∧ E x A := by
    rw [mem_union d.zf]
    constructor
    · rintro ⟨A,hA,hx⟩
      obtain ⟨s,hs⟩ := (isRange_fullRange d.zf h.fn A).mp hA
      exact ⟨s,A,hs,hx⟩
    · rintro ⟨s,A,hs,hx⟩
      exact ⟨A,(isRange_fullRange d.zf h.fn A).mpr ⟨s,hs⟩,hx⟩
  have shaped (x) (hx : E x V) : Shape d.zf I x := by
    obtain ⟨s,A,hs,ha⟩ := (parts x).mp hx
    exact h.shaped s A x hs ha
  obtain ⟨f,hf⟩ := d.name_table (c.definable shaped)
  exact ⟨f,fun s A hs x => hf ⟨x.val,(parts _).mpr ⟨s,A,hs,x.property⟩⟩⟩

def rowFormula : Formula 6 :=
  ((relAt 6 4 3).and
    ((Formula.all (.iff (.member 0 3) (.exists_ (.and (.member 0 5) (relAt 9 0 1))))).and
    ((checkAt 4 1 8).and ((productAt 0 2 9).and (orderedPairCodeAt 5 1 0 9))))).exists_.exists_.exists_.exists_

def rowParams (X f : M) : Fin 4 → M :=
  extend X (extend f (params2 d.top.val (singleton d.zf d.top.val)))

def familyCell (s : Domain E S) : d.A :=
  let t := h.fn.2.2 s.val s.property
  d.opName (checked d s.val) (copiesOf d ac c (fiber d h (Classical.choose_spec t)))

theorem row_eq (s : Domain E S) (hs : Rel E X s.val A) :
    familyCell d h ac c s = d.opName (checked d s.val) (copiesOf d ac c (fiber d h hs)) := by
  have he := h.fn.2.1 _ _ _ hs (Classical.choose_spec (h.fn.2.2 s.val s.property))
  subst A
  rfl

def rowMap : DefinableNames d.code (familyCell d h ac c) := by
  let f := Classical.choose (joint_table d h c)
  have hf := Classical.choose_spec (joint_table d h c)
  refine ⟨4,rowFormula,rowParams d X f,?_⟩
  intro s z
  obtain ⟨A,hs⟩ := h.fn.2.2 s.val s.property
  let a := fiber d h hs
  have him (L : M) : (∀ y, E y L ↔ ∃ x, E x A ∧ Rel E f x y) ↔ L = bag d c a := by
    have hiff (y) : E y (bag d c a) ↔ ∃ x, E x A ∧ Rel E f x y := by
      rw [bag_iff d]
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x.val,x.property,(hf _ _ hs x _).mpr rfl⟩
      · rintro ⟨x,hx,hy⟩
        exact ⟨⟨x,hx⟩,((hf _ _ hs ⟨x,hx⟩ _).mp hy).symm⟩
    exact ⟨fun k => d.zf.extensionality _ _ (fun y => (k y).trans (hiff y).symm),
      fun he => he.symm ▸ hiff⟩
  rw [row_eq d h ac c s hs]
  simp only [rowFormula,realize_exists,realize_and,realize_relAt,realize_iff,Realize,
    realize_checkAt,realize_productAt,realize_orderedPairCodeAt,
    isCheck_iff_eq d.zf,isProduct_iff_eq d.zf,isOrderedPairCode_iff_eq d.zf]
  let P := singleton d.zf d.top.val
  change (∃ B L n b, Rel E X s.val B ∧ (∀ y, E y L ↔ ∃ x, E x B ∧ Rel E f x y) ∧
    n = check d.zf d.top.val s.val ∧ b = product d.zf L P ∧ z = orderedPairCode d.zf P n b) ↔ _
  constructor
  · rintro ⟨B,L,n,b,hB,hL,rfl,rfl,rfl⟩
    obtain rfl := h.fn.2.1 _ _ _ hs hB
    obtain rfl := (him L).mp hL
    rfl
  · intro he
    exact ⟨A,bag d c a,_,_,hs,(him _).mpr rfl,rfl,rfl,he⟩

theorem family_in_model :
    ∃ Y, IsFunctionOn d.R Y (d.old S) ∧
      ∀ s A, ∀ hs : Rel E X s A, ∀ z, Rel d.R Y (d.old s) z ↔
        z = d.cl (copiesOf d ac c (fiber d h hs)) := by
  have fix (F) (hF : F ∈ d.group) (s) :
      ∃ t, F.names (familyCell d h ac c s).val = (familyCell d h ac c t).val := by
    obtain ⟨A,hs⟩ := h.fn.2.2 s.val s.property
    refine ⟨s,?_⟩
    have he : (d.perm F hF).names (checked d s.val) = checked d s.val :=
      Subtype.ext (d.fixes_check F hF _)
    rw [row_eq d h ac c s hs,d.opName_action F hF,he,copies_fixed d ac c _ F hF]
  obtain ⟨Y,hY⟩ := d.gathered (rowMap d h ac c) fix
  have cell (s : Domain E S) {A} (hs : Rel E X s.val A) :
      d.cl (familyCell d h ac c s) = orderedPair d.zfModel (d.old s.val)
        (d.cl (copiesOf d ac c (fiber d h hs))) := by
    rw [row_eq d h ac c s hs,d.opName_value]
    rfl
  have rel (s A) (hs : Rel E X s A) (z) :
      Rel d.R Y (d.old s) z ↔ z = d.cl (copiesOf d ac c (fiber d h hs)) := by
    rw [rel_iff_mem_orderedPair d.zfModel,hY]
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨B,hB⟩ := h.fn.2.2 t.val t.property
      rw [cell t hB] at ht
      obtain ⟨e,k⟩ := (orderedPair_eq_iff d.zfModel _ _ _ _).mp ht
      obtain rfl := d.old_injective e
      obtain rfl := h.fn.2.1 _ _ _ hs hB
      exact k
    · rintro rfl
      exact ⟨⟨s,functionOn_typed d.zf h.fn hs⟩,(cell ⟨s,functionOn_typed d.zf h.fn hs⟩ hs).symm⟩
  have typed (z) (hz : d.R z Y) : ∃ x, d.R x (d.old S) ∧ ∃ y, IsOrderedPair d.R z x y := by
    obtain ⟨s,rfl⟩ := (hY z).mp hz
    obtain ⟨A,hs⟩ := h.fn.2.2 s.val s.property
    exact ⟨_,(d.old_mem _ _).mpr s.property,_,(isOrderedPair_iff d.zfModel _ _ _).mpr (cell s hs)⟩
  refine ⟨Y,⟨typed,?_,?_⟩,rel⟩
  · intro x y z hy hz
    obtain ⟨s,hs,rfl⟩ := (d.mem_old _ _).mp (input_mem d.zfModel typed hy)
    obtain ⟨A,ha⟩ := h.fn.2.2 s hs
    exact ((rel _ _ ha _).mp hy).trans ((rel _ _ ha _).mp hz).symm
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := (d.mem_old _ _).mp hx
    obtain ⟨A,ha⟩ := h.fn.2.2 s hs
    exact ⟨_,(rel _ _ ha _).mpr rfl⟩

end WNames
end
end Berkeley
