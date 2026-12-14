import Boffa.InternalWellOrders
import Boffa.InternalUnboundedFunctions

/-!
# Actual ordinal order types of internal wellorders

Collapse graphs and every collection of their earlier restrictions are actual
ground objects. The construction uses definable internal wellorder induction
and Replacement, without assuming external well-foundedness.
-/

namespace Boffa.InternalOrderTypes

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalFunctionUpdates InternalFunctionRestrictions
  InternalOrdinals InternalWellOrders InternalUnboundedFunctions InternalCompatibleUnions

universe u
variable {M : Type u} {E : M → M → Prop}

def IsOrderIso (E : M → M → Prop) (f r A α : M) : Prop :=
  IsInjection E f A α ∧ (∀ y : M, E y α → ∃ x : M, Rel E f x y) ∧
    ∀ x y a b : M, Rel E f x a → Rel E f y b → (Rel E r x y ↔ E a b)

def IsOrderType (E : M → M → Prop) (r A α : M) : Prop :=
  IsOrdinal E α ∧ ∃ f : M, IsOrderIso E f r A α

def orderIsoFormula : Formula 4 :=
  (injectionAt 0 2 3).and
    ((Formula.all ((Formula.member 0 4).implies (relAt 2 0 1).exists_)).and
      (.all (.all (.all (.all ((relAt 4 3 1).implies
        ((relAt 4 2 0).implies ((relAt 5 3 2).iff (Formula.member 1 0)))))))))

@[simp] theorem realize_orderIsoFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E orderIsoFormula env ↔
      IsOrderIso E (env 0) (env 1) (env 2) (env 3) := by
  simp only [orderIsoFormula, Realize, realize_and, realize_injectionAt,
    realize_exists, realize_relAt, realize_iff, IsOrderIso]
  rfl

def orderTypeFormula : Formula 3 :=
  (ordinalFormula.rename (unaryVars 2)).and orderIsoFormula.exists_

@[simp] theorem realize_orderTypeFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E orderTypeFormula env ↔ IsOrderType E (env 0) (env 1) (env 2) := by
  simp only [orderTypeFormula, realize_and, realize_rename, realize_ordinalFormula,
    realize_exists, realize_orderIsoFormula, IsOrderType]
  rfl

def orderTypeAt {n : ℕ} (r A α : Fin n) : Formula n :=
  orderTypeFormula.rename (ternaryVars r A α)

@[simp] theorem realize_orderTypeAt (E : M → M → Prop) {n : ℕ}
    (r A α : Fin n) (env : Fin n → M) :
    Realize E (orderTypeAt r A α) env ↔ IsOrderType E (env r) (env A) (env α) := by
  simp only [orderTypeAt, realize_rename, realize_orderTypeFormula]
  rfl

/-- Each assigned value is exactly the collection of earlier assigned values. -/
def IsCollapse (E : M → M → Prop) (r A f : M) : Prop :=
  IsFunctionOn E f A ∧ ∀ x y : M, Rel E f x y →
    ∀ z : M, E z y ↔ ∃ w : M, E w A ∧ Rel E r w x ∧ Rel E f w z

def collapseFormula : Formula 3 :=
  (functionOnAt 0 2).and
    (.all (.all ((relAt 2 1 0).implies
      (.all ((Formula.member 0 1).iff
        (((Formula.member 0 6).and ((relAt 5 0 3).and (relAt 4 0 1))).exists_))))))

@[simp] theorem realize_collapseFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E collapseFormula env ↔ IsCollapse E (env 1) (env 2) (env 0) := by
  simp only [collapseFormula, Realize, realize_and, realize_functionOnAt,
    realize_relAt, realize_exists, realize_iff, IsCollapse]
  rfl

def collapseAt {n : ℕ} (f r A : Fin n) : Formula n :=
  collapseFormula.rename (ternaryVars f r A)

@[simp] theorem realize_collapseAt (E : M → M → Prop) {n : ℕ}
    (f r A : Fin n) (env : Fin n → M) :
    Realize E (collapseAt f r A) env ↔ IsCollapse E (env r) (env A) (env f) := by
  simp only [collapseAt, realize_rename, realize_collapseFormula]
  rfl

def disagreementFormula : Formula 3 :=
  ((relAt 3 2 1).and ((relAt 4 2 0).and (Formula.equal 1 0).neg)).exists_.exists_

theorem realize_disagreementFormula (x f g : M) :
    Realize E disagreementFormula (extend x (params2 f g)) ↔
      ∃ y z : M, Rel E f x y ∧ Rel E g x z ∧ y ≠ z := by
  simp only [disagreementFormula, realize_exists, realize_and, realize_relAt,
    realize_neg, Realize]
  rfl

/-- Collapse graphs on downward closed domains agree on every common input.
Only an actual separated set of disagreements is minimized. -/
theorem collapses_agree (hZF : ZFModel E) {r A D C f g : M}
    (hr : IsWellOrder E r A) (hD : Downward E r A D) (hC : Downward E r A C)
    (hf : IsCollapse E r D f) (hg : IsCollapse E r C g) :
    ∀ x y z : M, Rel E f x y → Rel E g x z → y = z := by
  classical
  intro x y z hxy hxz
  by_contra hyz
  obtain ⟨S, hS⟩ := hZF.separation 2 disagreementFormula (params2 f g) A
  have hs : ∀ i : M, E i S ↔ E i A ∧
      ∃ a b : M, Rel E f i a ∧ Rel E g i b ∧ a ≠ b := by
    intro i
    rw [hS i, realize_disagreementFormula]
  obtain ⟨i, hiS, hmin⟩ := hr.2.2.2 S (fun i hi => ((hs i).mp hi).1)
    ⟨x, (hs x).mpr ⟨hD.1 x (functionOn_typed hZF hf.1 hxy), y, z, hxy, hxz, hyz⟩⟩
  obtain ⟨hiA, a, b, hia, hib, hab⟩ := (hs i).mp hiS
  have hprev : ∀ w v t : M, E w A → Rel E r w i →
      Rel E f w v → Rel E g w t → v = t := by
    intro w v t hw hwi hwv hwt
    by_contra hvt
    exact hmin w ((hs w).mpr ⟨hw, v, t, hwv, hwt, hvt⟩) hwi
  apply hab
  apply hZF.extensionality
  intro v
  constructor
  · intro hva
    obtain ⟨w, hwD, hwi, hwv⟩ := (hf.2 i a hia v).mp hva
    have hwC := hC.2 i w (functionOn_typed hZF hg.1 hib) (hD.1 w hwD) hwi
    obtain ⟨t, hwt⟩ := hg.1.2.2 w hwC
    have hvt := hprev w v t (hD.1 w hwD) hwi hwv hwt
    exact (hg.2 i b hib v).mpr ⟨w, hwC, hwi, hvt.symm ▸ hwt⟩
  · intro hvb
    obtain ⟨w, hwC, hwi, hwv⟩ := (hg.2 i b hib v).mp hvb
    have hwD := hD.2 i w (functionOn_typed hZF hf.1 hia) (hC.1 w hwC) hwi
    obtain ⟨t, hwt⟩ := hf.1.2.2 w hwD
    have htv := hprev w t v (hC.1 w hwC) hwi hwt hwv
    exact (hf.2 i a hia v).mpr ⟨w, hwD, hwi, htv ▸ hwt⟩

theorem collapse_unique (hZF : ZFModel E) {r A f g : M}
    (hr : IsWellOrder E r A) (hf : IsCollapse E r A f) (hg : IsCollapse E r A g) :
    f = g := by
  have hdown : Downward E r A A := ⟨fun _ h => h, fun _ _ _ h _ => h⟩
  have hagree := collapses_agree hZF hr hdown hdown hf hg
  apply functionOn_ext hZF hf.1 hg.1
  intro x y
  constructor
  · intro hxy
    obtain ⟨z, hxz⟩ := hg.1.2.2 x (functionOn_typed hZF hf.1 hxy)
    exact (hagree x y z hxy hxz).symm ▸ hxz
  · intro hxy
    obtain ⟨z, hxz⟩ := hf.1.2.2 x (functionOn_typed hZF hg.1 hxy)
    exact hagree x z y hxz hxy ▸ hxz

theorem orderIso_collapse (hZF : ZFModel E) {r A α f : M}
    (hα : IsOrdinal E α) (hf : IsOrderIso E f r A α) : IsCollapse E r A f := by
  refine ⟨functionOn_of_function hf.1.1, ?_⟩
  intro x y hxy z
  constructor
  · intro hzy
    have hzα := hα.1 y (rel_typed hZF hf.1.1.1.1 hxy).2 z hzy
    obtain ⟨w, hwz⟩ := hf.2.1 z hzα
    exact ⟨w, (rel_typed hZF hf.1.1.1.1 hwz).1,
      (hf.2.2 w x z y hwz hxy).mpr hzy, hwz⟩
  · rintro ⟨w, _, hwr, hwz⟩
    exact (hf.2.2 w x z y hwz hxy).mp hwr

theorem orderType_unique (hZF : ZFModel E) {r A α β : M}
    (hr : IsWellOrder E r A) (hα : IsOrderType E r A α) (hβ : IsOrderType E r A β) :
    α = β := by
  obtain ⟨hoα, f, hf⟩ := hα
  obtain ⟨hoβ, g, hg⟩ := hβ
  have hfg := collapse_unique hZF hr (orderIso_collapse hZF hoα hf)
    (orderIso_collapse hZF hoβ hg)
  subst g
  apply hZF.extensionality
  intro y
  constructor
  · intro hy
    obtain ⟨x, hxy⟩ := hf.2.1 y hy
    exact (rel_typed hZF hg.1.1.1.1 hxy).2
  · intro hy
    obtain ⟨x, hxy⟩ := hg.2.1 y hy
    exact (rel_typed hZF hf.1.1.1.1 hxy).2

def IsClosedSegment (E : M → M → Prop) (C r A x : M) : Prop :=
  ∀ y : M, E y C ↔ E y A ∧ (Rel E r y x ∨ y = x)

def closedSegmentFormula : Formula 4 :=
  .all ((Formula.member 0 1).iff
    ((Formula.member 0 3).and ((relAt 2 0 4).or (Formula.equal 0 4))))

@[simp] theorem realize_closedSegmentFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E closedSegmentFormula env ↔
      IsClosedSegment E (env 0) (env 1) (env 2) (env 3) := by
  simp only [closedSegmentFormula, Realize, realize_iff, realize_and, realize_or,
    realize_relAt, IsClosedSegment]
  rfl

def closedSegmentAt {n : ℕ} (C r A x : Fin n) : Formula n :=
  closedSegmentFormula.rename (fourVars C r A x)

@[simp] theorem realize_closedSegmentAt (E : M → M → Prop) {n : ℕ}
    (C r A x : Fin n) (env : Fin n → M) :
    Realize E (closedSegmentAt C r A x) env ↔
      IsClosedSegment E (env C) (env r) (env A) (env x) := by
  simp only [closedSegmentAt, realize_rename, realize_closedSegmentFormula]
  rfl

theorem closedSegment_insert (hZF : ZFModel E) {r A x : M} (hx : E x A) :
    IsClosedSegment E (insert hZF x (segment hZF r A x)) r A x := by
  intro y
  rw [mem_insert hZF, mem_segment hZF]
  constructor
  · rintro (h | ⟨hy, hyx⟩)
    · subst y
      exact ⟨hx, Or.inr rfl⟩
    · exact ⟨hy, Or.inl hyx⟩
  · rintro ⟨hy, hyx | heq⟩
    · exact Or.inr ⟨hy, hyx⟩
    · exact Or.inl heq

theorem closedSegment_eq (hZF : ZFModel E) {C r A x : M}
    (hx : E x A) (hC : IsClosedSegment E C r A x) :
    C = insert hZF x (segment hZF r A x) := by
  apply hZF.extensionality
  intro y
  exact (hC y).trans (closedSegment_insert hZF hx y).symm

theorem closedSegment_downward (hZF : ZFModel E) {C r A x : M}
    (hr : IsWellOrder E r A) (hx : E x A) (hC : IsClosedSegment E C r A x) :
    Downward E r A C := by
  rw [closedSegment_eq hZF hx hC]
  exact closed_segment_downward hZF hr hx

theorem closedSegment_in_segment (hZF : ZFModel E) {C r A x y : M}
    (hr : IsWellOrder E r A) (hx : E x A) (hy : E y A)
    (hyx : Rel E r y x) (hC : IsClosedSegment E C r A y) :
    Subset E C (segment hZF r A x) := by
  intro z hz
  obtain ⟨hzA, hzy | hzy⟩ := (hC z).mp hz
  · exact (mem_segment hZF r A x z).mpr ⟨hzA, hr.2.1 z y x hzA hy hx hzy hyx⟩
  · subst z
    exact (mem_segment hZF r A x y).mpr ⟨hy, hyx⟩

def ClosedCollapse (E : M → M → Prop) (r A x f : M) : Prop :=
  ∃ C : M, IsClosedSegment E C r A x ∧ IsCollapse E r C f

/-- Free slots `[x,f,r,A]`. -/
def closedCollapseFormula : Formula 4 :=
  ((closedSegmentAt 0 3 4 1).and (collapseAt 2 3 0)).exists_

@[simp] theorem realize_closedCollapseFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E closedCollapseFormula env ↔
      ClosedCollapse E (env 2) (env 3) (env 0) (env 1) := by
  simp only [closedCollapseFormula, realize_exists, realize_and,
    realize_closedSegmentAt, realize_collapseAt, ClosedCollapse]
  rfl

def hasClosedFormula : Formula 3 :=
  (closedCollapseFormula.rename (fourVars 1 0 2 3)).exists_

@[simp] theorem realize_hasClosedFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E hasClosedFormula env ↔
      ∃ f : M, ClosedCollapse E (env 1) (env 2) (env 0) f := by
  simp only [hasClosedFormula, realize_exists, realize_rename, realize_closedCollapseFormula]
  rfl

theorem closedCollapse_unique (hZF : ZFModel E) {r A x f g : M}
    (hr : IsWellOrder E r A) (hx : E x A)
    (hf : ClosedCollapse E r A x f) (hg : ClosedCollapse E r A x g) : f = g := by
  obtain ⟨C, hC, hfc⟩ := hf
  obtain ⟨D, hD, hgd⟩ := hg
  have hCD : C = D := (closedSegment_eq hZF hx hC).trans (closedSegment_eq hZF hx hD).symm
  subst D
  exact collapse_unique hZF (wellOrder_subset hr (closedSegment_downward hZF hr hx hC).1) hfc hgd

theorem collapse_union (hZF : ZFModel E) {r A D S : M}
    (hr : IsWellOrder E r A) (hD : Downward E r A D)
    (hS : ∀ f : M, E f S → ∃ C : M,
      Downward E r A C ∧ Subset E C D ∧ IsCollapse E r C f)
    (hcover : ∀ x : M, E x D → ∃ f : M, E f S ∧ ∃ y : M, Rel E f x y) :
    IsCollapse E r D (union hZF S) := by
  have hcompat : Compatible E S := by
    intro f g hf hg
    obtain ⟨C, hC, _, hfc⟩ := hS f hf
    obtain ⟨C', hC', _, hgc⟩ := hS g hg
    exact collapses_agree hZF hr hC hC' hfc hgc
  have hfun : IsFunctionOn E (union hZF S) D := union_functionOn hZF
    (fun f hf => by
      obtain ⟨C, _, hCD, hfc⟩ := hS f hf
      exact ⟨C, hCD, hfc.1⟩) hcompat hcover
  refine ⟨hfun, ?_⟩
  intro x y hxy z
  obtain ⟨f, hf, hfxy⟩ := (rel_union hZF S x y).mp hxy
  obtain ⟨C, hC, hCD, hfc⟩ := hS f hf
  constructor
  · intro hzy
    obtain ⟨w, hwC, hwx, hwz⟩ := (hfc.2 x y hfxy z).mp hzy
    exact ⟨w, hCD w hwC, hwx, (rel_union hZF S w z).mpr ⟨f, hf, hwz⟩⟩
  · rintro ⟨w, hwD, hwx, hwz⟩
    have hwC := hC.2 x w (functionOn_typed hZF hfc.1 hfxy) (hD.1 w hwD) hwx
    obtain ⟨v, hwv⟩ := hfc.1.2.2 w hwC
    have hvz : v = z := hfun.2.1 w v z
      ((rel_union hZF S w v).mpr ⟨f, hf, hwv⟩) hwz
    exact (hfc.2 x y hfxy z).mpr ⟨w, hwC, hwx, hvz ▸ hwv⟩

/-- Add the image of an open initial segment as the value at its endpoint. -/
theorem extend_segment_collapse (hZF : ZFModel E) {r A i f : M}
    (hr : IsWellOrder E r A) (hi : E i A)
    (hf : IsCollapse E r (segment hZF r A i) f) :
    ∃ g : M, ClosedCollapse E r A i g := by
  obtain ⟨R, hR⟩ := exists_fullRange hZF hf.1
  have hfresh : ¬ E i (segment hZF r A i) := by
    intro h
    exact hr.1 i hi ((mem_segment hZF r A i i).mp h).2
  refine ⟨update hZF f i R, insert hZF i (segment hZF r A i),
    closedSegment_insert hZF hi, functionOn_update hZF hf.1 hfresh, ?_⟩
  intro x y hxy z
  rcases (rel_update hZF f i R x y).mp hxy with hxy | ⟨hxi, hyR⟩
  · have hxseg := functionOn_typed hZF hf.1 hxy
    have hxA := ((mem_segment hZF r A i x).mp hxseg).1
    have hxi := ((mem_segment hZF r A i x).mp hxseg).2
    constructor
    · intro hzy
      obtain ⟨w, hw, hwx, hwz⟩ := (hf.2 x y hxy z).mp hzy
      exact ⟨w, (mem_insert hZF w i _).mpr (Or.inr hw), hwx,
        (rel_update hZF f i R w z).mpr (Or.inl hwz)⟩
    · rintro ⟨w, _, hwx, hwz⟩
      rcases (rel_update hZF f i R w z).mp hwz with hwz | ⟨hwi, _⟩
      · exact (hf.2 x y hxy z).mpr
          ⟨w, functionOn_typed hZF hf.1 hwz, hwx, hwz⟩
      · subst w
        exact False.elim (hr.1 i hi (hr.2.1 i x i hi hxA hi hwx hxi))
  · subst x
    subst y
    constructor
    · intro hzR
      obtain ⟨w, hwz⟩ := (hR z).mp hzR
      have hw := functionOn_typed hZF hf.1 hwz
      exact ⟨w, (mem_insert hZF w i _).mpr (Or.inr hw),
        ((mem_segment hZF r A i w).mp hw).2,
        (rel_update hZF f i R w z).mpr (Or.inl hwz)⟩
    · rintro ⟨w, _, hwi, hwz⟩
      rcases (rel_update hZF f i R w z).mp hwz with hwz | ⟨hwi', _⟩
      · exact (hR z).mpr ⟨w, hwz⟩
      · subst w
        exact False.elim (hr.1 i hi hwi)

theorem exists_closedCollapse (hZF : ZFModel E) {r A : M}
    (hr : IsWellOrder E r A) :
    ∀ i : M, E i A → ∃ f : M, ClosedCollapse E r A i f := by
  have hprove : ∀ i : M, E i A →
      Realize E hasClosedFormula (extend i (params2 r A)) := by
    apply definable_induction hZF hr hasClosedFormula (params2 r A)
    intro i hi ih
    have hex : ∀ j : M, E j (segment hZF r A i) →
        ∃! f : M, Realize E closedCollapseFormula
          (extend j (extend f (params2 r A))) := by
      intro j hj
      have hj' := (mem_segment hZF r A i j).mp hj
      obtain ⟨f, hf⟩ := (realize_hasClosedFormula E _).mp (ih j hj'.1 hj'.2)
      refine ⟨f, (realize_closedCollapseFormula E _).mpr hf, ?_⟩
      intro g hg
      exact closedCollapse_unique hZF hr hj'.1
        ((realize_closedCollapseFormula E _).mp hg) hf
    obtain ⟨S, hS⟩ := hZF.replacement 2 closedCollapseFormula
      (params2 r A) (segment hZF r A i) hex
    have hmembers : ∀ f : M, E f S ↔ ∃ j : M,
        E j (segment hZF r A i) ∧ ClosedCollapse E r A j f := by
      intro f
      rw [hS f]
      simp only [realize_closedCollapseFormula]
      rfl
    have hcoll : IsCollapse E r (segment hZF r A i) (union hZF S) := by
      apply collapse_union hZF hr (segment_downward hZF hr hi)
      · intro f hf
        obtain ⟨j, hj, C, hC, hfc⟩ := (hmembers f).mp hf
        have hj' := (mem_segment hZF r A i j).mp hj
        exact ⟨C, closedSegment_downward hZF hr hj'.1 hC,
          closedSegment_in_segment hZF hr hi hj'.1 hj'.2 hC, hfc⟩
      · intro j hj
        obtain ⟨f, hf, _⟩ := hex j hj
        have hfc := (realize_closedCollapseFormula E _).mp hf
        obtain ⟨C, hC, hcollapse⟩ := hfc
        have hjA := ((mem_segment hZF r A i j).mp hj).1
        obtain ⟨y, hjy⟩ := hcollapse.1.2.2 j ((hC j).mpr ⟨hjA, Or.inr rfl⟩)
        exact ⟨f, (hmembers f).mpr ⟨j, hj, C, hC, hcollapse⟩, y, hjy⟩
    exact (realize_hasClosedFormula E _).mpr (extend_segment_collapse hZF hr hi hcoll)
  intro i hi
  exact (realize_hasClosedFormula E _).mp (hprove i hi)

/-- The collapse of the entire internally wellordered carrier is an
actual ground function graph, constructed by Replacement and Union. -/
theorem exists_collapse (hZF : ZFModel E) {r A : M} (hr : IsWellOrder E r A) :
    ∃ f : M, IsCollapse E r A f := by
  have hex : ∀ i : M, E i A → ∃! f : M,
      Realize E closedCollapseFormula (extend i (extend f (params2 r A))) := by
    intro i hi
    obtain ⟨f, hf⟩ := exists_closedCollapse hZF hr i hi
    refine ⟨f, (realize_closedCollapseFormula E _).mpr hf, ?_⟩
    intro g hg
    exact closedCollapse_unique hZF hr hi ((realize_closedCollapseFormula E _).mp hg) hf
  obtain ⟨S, hS⟩ := hZF.replacement 2 closedCollapseFormula (params2 r A) A hex
  have hmembers : ∀ f : M, E f S ↔ ∃ i : M, E i A ∧ ClosedCollapse E r A i f := by
    intro f
    rw [hS f]
    simp only [realize_closedCollapseFormula]
    rfl
  refine ⟨union hZF S, ?_⟩
  apply collapse_union hZF hr ⟨fun _ h => h, fun _ _ _ h _ => h⟩
  · intro f hf
    obtain ⟨i, hi, C, hC, hfc⟩ := (hmembers f).mp hf
    have hdown := closedSegment_downward hZF hr hi hC
    exact ⟨C, hdown, hdown.1, hfc⟩
  · intro i hi
    obtain ⟨f, hf, _⟩ := hex i hi
    obtain ⟨C, hC, hcollapse⟩ := (realize_closedCollapseFormula E _).mp hf
    obtain ⟨y, hiy⟩ := hcollapse.1.2.2 i ((hC i).mpr ⟨hi, Or.inr rfl⟩)
    exact ⟨f, (hmembers f).mpr ⟨i, hi, C, hC, hcollapse⟩, y, hiy⟩

theorem collapse_preserves (hZF : ZFModel E) {r A f x y a b : M}
    (hf : IsCollapse E r A f) (hxa : Rel E f x a) (hyb : Rel E f y b)
    (hxy : Rel E r x y) : E a b :=
  (hf.2 y b hyb a).mpr ⟨x, functionOn_typed hZF hf.1 hxa, hxy, hxa⟩

theorem collapse_injective (hZF : ZFModel E) {r A f : M}
    (hr : IsWellOrder E r A) (hf : IsCollapse E r A f) :
    ∀ x y a : M, Rel E f x a → Rel E f y a → x = y := by
  intro x y a hxa hya
  rcases hr.2.2.1 x y (functionOn_typed hZF hf.1 hxa)
    (functionOn_typed hZF hf.1 hya) with hxy | heq | hyx
  · exact False.elim (not_mem_self hZF a (collapse_preserves hZF hf hxa hya hxy))
  · exact heq
  · exact False.elim (not_mem_self hZF a (collapse_preserves hZF hf hya hxa hyx))

theorem collapse_order_iff (hZF : ZFModel E) {r A f x y a b : M}
    (hr : IsWellOrder E r A) (hf : IsCollapse E r A f)
    (hxa : Rel E f x a) (hyb : Rel E f y b) :
    Rel E r x y ↔ E a b := by
  constructor
  · exact collapse_preserves hZF hf hxa hyb
  · intro hab
    obtain ⟨w, _, hwy, hwa⟩ := (hf.2 y b hyb a).mp hab
    have hwx := collapse_injective hZF hr hf w x a hwa hxa
    exact hwx ▸ hwy

theorem collapse_value_transitive (hZF : ZFModel E) {r A f x a : M}
    (hr : IsWellOrder E r A) (hf : IsCollapse E r A f) (hxa : Rel E f x a) :
    Transitive E a := by
  intro z hza t htz
  obtain ⟨w, hw, hwx, hwz⟩ := (hf.2 x a hxa z).mp hza
  obtain ⟨v, hv, hvw, hvt⟩ := (hf.2 w z hwz t).mp htz
  exact (hf.2 x a hxa t).mpr ⟨v, hv,
    hr.2.1 v w x hv hw (functionOn_typed hZF hf.1 hxa) hvw hwx, hvt⟩

/-- The actual range of a wellorder collapse is an internal ordinal.
Its transitivity and linearity follow directly from the collapse equations. -/
theorem collapse_range_ordinal (hZF : ZFModel E) {r A f α : M}
    (hr : IsWellOrder E r A) (hf : IsCollapse E r A f) (hα : IsRange E α f) :
    IsOrdinal E α := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hba
    obtain ⟨x, hxa⟩ := (hα a).mp ha
    obtain ⟨y, _, _, hyb⟩ := (hf.2 x a hxa b).mp hba
    exact (hα b).mpr ⟨y, hyb⟩
  · intro a ha
    obtain ⟨x, hxa⟩ := (hα a).mp ha
    exact collapse_value_transitive hZF hr hf hxa
  · intro a ha b hb
    obtain ⟨x, hxa⟩ := (hα a).mp ha
    obtain ⟨y, hyb⟩ := (hα b).mp hb
    rcases hr.2.2.1 x y (functionOn_typed hZF hf.1 hxa)
      (functionOn_typed hZF hf.1 hyb) with hxy | heq | hyx
    · exact Or.inl (collapse_preserves hZF hf hxa hyb hxy)
    · subst y
      exact Or.inr (Or.inl (hf.1.2.1 x a b hxa hyb))
    · exact Or.inr (Or.inr (collapse_preserves hZF hf hyb hxa hyx))

theorem exists_orderType (hZF : ZFModel E) {r A : M} (hr : IsWellOrder E r A) :
    ∃ α : M, IsOrderType E r A α := by
  obtain ⟨f, hf⟩ := exists_collapse hZF hr
  obtain ⟨α, hα⟩ := exists_fullRange hZF hf.1
  refine ⟨α, collapse_range_ordinal hZF hr hf hα, f,
    ⟨function_of_range hf.1 hα, collapse_injective hZF hr hf⟩, ?_, ?_⟩
  · intro y hy
    exact (hα y).mp hy
  · intro x y a b hxa hyb
    exact collapse_order_iff hZF hr hf hxa hyb

/-- Every actual internally wellordered ground carrier has one unique
ordinal order type, with an actual internal isomorphism graph. -/
theorem exists_unique_orderType (hZF : ZFModel E) {r A : M}
    (hr : IsWellOrder E r A) : ∃! α : M, IsOrderType E r A α := by
  obtain ⟨α, hα⟩ := exists_orderType hZF hr
  exact ⟨α, hα, fun β hβ => orderType_unique hZF hr hβ hα⟩

end Boffa.InternalOrderTypes
