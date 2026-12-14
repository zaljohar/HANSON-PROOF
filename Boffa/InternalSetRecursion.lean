import Boffa.InternalTransfiniteRecursion
import Boffa.InternalRelationOperations

/-!
# Unbounded-output recursion on actual transitive ground sets

All graphs and domains here are objects of the supplied ZF structure. A
standard formula gives a unique value from each actual predecessor graph.
Membership-minimal disagreements prove compatibility. Separation collects
all nodes admitting partial recursions, Replacement collects their unique
values, and Foundation shows that the resulting domain is the whole bound.
No external well-foundedness, internal Choice, or output bound is assumed.
-/

namespace Boffa.InternalSetRecursion

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalFunctionRestrictions InternalOrdinals
  InternalUnboundedFunctions InternalBoundedRecursion InternalRelationOperations
  InternalTransfiniteRecursion

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Two actual recursions on transitive subdomains agree wherever both
are defined. The disagreement set is separated before Foundation is used. -/
theorem recursions_agree (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {D : M}
    (hstep : ∀ x : M, E x D → ∀ g : M, IsFunctionOn E g x →
      ∃! y : M, Step E φ params x g y)
    {d e f g : M} (hd : Transitive E d) (hdD : Subset E d D)
    (he : Transitive E e) (_heD : Subset E e D)
    (hf : IsRecursion E φ params d f) (hg : IsRecursion E φ params e g) :
    ∀ x y z : M, Rel E f x y → Rel E g x z → y = z := by
  classical
  intro x y z hxy hxz
  by_contra hyz
  obtain ⟨B, hB⟩ := hZF.separation 2 disagreementFormula
    (extend f (extend g Fin.elim0)) D
  have hbad : ∃ i : M, E i B :=
    ⟨x, (hB x).mpr ⟨hdD x (functionOn_typed hZF hf.1 hxy),
      (realize_disagreementFormula x f g).mpr ⟨y, z, hxy, hxz, hyz⟩⟩⟩
  obtain ⟨i, hiB, hmin⟩ := hZF.foundation B hbad
  have hi := (hB i).mp hiB
  obtain ⟨a, b, hia, hib, hab⟩ := (realize_disagreementFormula i f g).mp hi.2
  have hid := functionOn_typed hZF hf.1 hia
  have hie := functionOn_typed hZF hg.1 hib
  have hprev : ∀ j a' b' : M, E j i → Rel E f j a' → Rel E g j b' → a' = b' := by
    intro j a' b' hji hja hjb
    by_contra hne
    exact hmin j hji ((hB j).mpr ⟨hdD j (hd i hid j hji),
      (realize_disagreementFormula j f g).mpr ⟨a', b', hja, hjb, hne⟩⟩)
  obtain ⟨Bf, hfB⟩ := functionOn_bound hZF hf.1
  obtain ⟨Bg, hgB⟩ := functionOn_bound hZF hg.1
  have hhist : restrict hZF f i = restrict hZF g i := by
    apply restrict_eq_of_agree hZF hfB.1.1 hgB.1.1
    intro j v hji
    constructor
    · intro hjv
      obtain ⟨w, hjw⟩ := hg.1.2.2 j (he i hie j hji)
      exact (hprev j v w hji hjv hjw).symm ▸ hjw
    · intro hjv
      obtain ⟨w, hjw⟩ := hf.1.2.2 j (hd i hid j hji)
      exact hprev j w v hji hjw hjv ▸ hjw
  obtain ⟨c, _, hc⟩ := hstep i hi.1 (restrict hZF f i)
    (functionOn_restrict hZF hf.1 (hd i hid))
  have ha := (recurrence_iff_restrict hZF φ params d f).mp hf.2 i a hid hia
  have hb : Step E φ params i (restrict hZF f i) b := by
    rw [hhist]
    exact (recurrence_iff_restrict hZF φ params e g).mp hg.2 i b hie hib
  exact hab ((hc a ha).trans (hc b hb).symm)

theorem recursion_unique (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {D : M}
    (hD : Transitive E D)
    (hstep : ∀ x : M, E x D → ∀ g : M, IsFunctionOn E g x →
      ∃! y : M, Step E φ params x g y)
    {f g : M} (hf : IsRecursion E φ params D f) (hg : IsRecursion E φ params D g) :
    f = g := by
  have ha := recursions_agree hZF hstep hD (fun _ h => h) hD (fun _ h => h) hf hg
  apply functionOn_ext hZF hf.1 hg.1
  intro x y
  constructor
  · intro hxy
    obtain ⟨z, hxz⟩ := hg.1.2.2 x (functionOn_typed hZF hf.1 hxy)
    exact (ha x y z hxy hxz).symm ▸ hxz
  · intro hxy
    obtain ⟨z, hxz⟩ := hf.1.2.2 x (functionOn_typed hZF hg.1 hxy)
    exact ha x z y hxz hxy ▸ hxz

theorem recursion_restrict (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {D d f : M}
    (hd : Transitive E d) (hdD : Subset E d D)
    (hf : IsRecursion E φ params D f) :
    IsRecursion E φ params d (restrict hZF f d) := by
  refine ⟨functionOn_restrict hZF hf.1 hdD, ?_⟩
  apply (recurrence_iff_restrict hZF φ params d _).mpr
  intro x y hx hxy
  rw [restrict_restrict_of_subset hZF (hd x hx)]
  exact (recurrence_iff_restrict hZF φ params D f).mp hf.2 x y (hdD x hx)
    ((rel_restrict hZF f d x y).mp hxy).1

/-- A value witnessed by an actual recursion on a transitive subdomain. -/
def GoodValue {n : ℕ} (E : M → M → Prop) (φ : Formula (n + 3))
    (params : Fin n → M) (D x y : M) : Prop :=
  ∃ d f : M, Transitive E d ∧ Subset E d D ∧
    IsRecursion E φ params d f ∧ Rel E f x y

/-- Select `[f,d,params]` within `[f,d,x,y,D,params]`. -/
def goodValueRecursionVars {n : ℕ} : Fin (n + 2) → Fin (n + 5) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ))

theorem goodValueRecursion_valuation {n : ℕ} (f d x y D : M)
    (params : Fin n → M) :
    (fun k => extend f (extend d (extend x (extend y (extend D params))))
      (goodValueRecursionVars k)) = extend f (extend d params) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j <;> rfl

/-- Free slots `[x,y,D,params]`. -/
def goodValueFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 3) :=
  ((transitiveAt 1).and
    ((subsetFormula.rename (binaryVars 1 4)).and
      (((recursionFormula φ).rename goodValueRecursionVars).and
        (relAt 0 2 3)))).exists_.exists_

theorem realize_goodValueFormula {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (D x y : M) :
    Realize E (goodValueFormula φ) (extend x (extend y (extend D params))) ↔
      GoodValue E φ params D x y := by
  simp only [goodValueFormula, realize_exists, realize_and, realize_transitiveAt,
    realize_rename, realize_subsetFormula, realize_relAt,
    goodValueRecursion_valuation, realize_recursionFormula, GoodValue]
  rfl

def goodNodeVars {n : ℕ} : Fin (n + 3) → Fin (n + 3) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

theorem goodNode_valuation {n : ℕ} (y x D : M) (params : Fin n → M) :
    (fun k => extend y (extend x (extend D params)) (goodNodeVars k)) =
      extend x (extend y (extend D params)) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j <;> rfl

/-- Free slots `[x,D,params]`. -/
def goodNodeFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 2) :=
  ((goodValueFormula φ).rename goodNodeVars).exists_

theorem realize_goodNodeFormula {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (D x : M) :
    Realize E (goodNodeFormula φ) (extend x (extend D params)) ↔
      ∃ y : M, GoodValue E φ params D x y := by
  simp only [goodNodeFormula, realize_exists, realize_rename,
    goodNode_valuation, realize_goodValueFormula]

theorem goodValue_typed (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {D x y : M}
    (h : GoodValue E φ params D x y) : E x D := by
  obtain ⟨d, f, _, hdD, hf, hxy⟩ := h
  exact hdD x (functionOn_typed hZF hf.1 hxy)

theorem goodValue_unique (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {D : M}
    (hstep : ∀ x : M, E x D → ∀ g : M, IsFunctionOn E g x →
      ∃! y : M, Step E φ params x g y)
    {x y z : M} (hy : GoodValue E φ params D x y)
    (hz : GoodValue E φ params D x z) : y = z := by
  obtain ⟨d, f, hd, hdD, hf, hxy⟩ := hy
  obtain ⟨e, g, he, heD, hg, hxz⟩ := hz
  exact recursions_agree hZF hstep hd hdD he heD hf hg x y z hxy hxz

theorem goodValue_downward (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {D x y z : M}
    (h : GoodValue E φ params D x y) (hz : E z x) :
    ∃ w : M, GoodValue E φ params D z w := by
  obtain ⟨d, f, hd, hdD, hf, hxy⟩ := h
  obtain ⟨w, hzw⟩ := hf.1.2.2 z (hd x (functionOn_typed hZF hf.1 hxy) z hz)
  exact ⟨w, d, f, hd, hdD, hf, hzw⟩

/-- All good nodes and their values form actual ground objects. Replacement
collects values; Separation on the product makes the complete graph. -/
theorem exists_goodRecursion (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) (D : M)
    (hstep : ∀ x : M, E x D → ∀ g : M, IsFunctionOn E g x →
      ∃! y : M, Step E φ params x g y) :
    ∃ B f : M,
      (∀ x : M, E x B ↔ ∃ y : M, GoodValue E φ params D x y) ∧
      Transitive E B ∧ Subset E B D ∧ IsRecursion E φ params B f := by
  obtain ⟨B, hB₀⟩ := hZF.separation (n + 1) (goodNodeFormula φ) (extend D params) D
  have hB : ∀ x : M, E x B ↔ ∃ y : M, GoodValue E φ params D x y := by
    intro x
    rw [hB₀ x, realize_goodNodeFormula]
    exact ⟨fun h => h.2, fun h => ⟨goodValue_typed hZF h.choose_spec, h⟩⟩
  have hBD : Subset E B D := by
    intro x hx
    obtain ⟨y, hy⟩ := (hB x).mp hx
    exact goodValue_typed hZF hy
  have htrans : Transitive E B := by
    intro x hx z hz
    obtain ⟨y, hy⟩ := (hB x).mp hx
    exact (hB z).mpr (goodValue_downward hZF hy hz)
  have htotal : ∀ x : M, E x B → ∃! y : M,
      Realize E (goodValueFormula φ) (extend x (extend y (extend D params))) := by
    intro x hx
    obtain ⟨y, hy⟩ := (hB x).mp hx
    refine ⟨y, (realize_goodValueFormula φ params D x y).mpr hy, ?_⟩
    intro z hz
    exact goodValue_unique hZF hstep
      ((realize_goodValueFormula φ params D x z).mp hz) hy
  obtain ⟨R, hR⟩ := hZF.replacement (n + 1) (goodValueFormula φ) (extend D params) B htotal
  let f := graph hZF (goodValueFormula φ) (extend D params) B R
  have hrel : ∀ x y : M, Rel E f x y ↔ E x B ∧ GoodValue E φ params D x y := by
    intro x y
    rw [rel_graph hZF, realize_goodValueFormula]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · rintro ⟨hx, hxy⟩
      exact ⟨hx, (hR y).mpr ⟨x, hx,
        (realize_goodValueFormula φ params D x y).mpr hxy⟩, hxy⟩
  have hf : IsFunctionOn E f B := by
    apply functionOn_of_function (B := R)
    apply graph_function hZF
    · intro x y z _ _ _ hy hz
      exact goodValue_unique hZF hstep
        ((realize_goodValueFormula φ params D x y).mp hy)
        ((realize_goodValueFormula φ params D x z).mp hz)
    · intro x hx
      obtain ⟨y, hy, _⟩ := htotal x hx
      exact ⟨y, (hR y).mpr ⟨x, hx, hy⟩, hy⟩
  refine ⟨B, f, hB, htrans, hBD, hf, ?_⟩
  apply (recurrence_iff_restrict hZF φ params B f).mpr
  intro x y hx hxy
  obtain ⟨d, g, hd, hdD, hg, hgxy⟩ := ((hrel x y).mp hxy).2
  have hxd := functionOn_typed hZF hg.1 hgxy
  obtain ⟨Rf, hfR⟩ := functionOn_bound hZF hf
  obtain ⟨Rg, hgR⟩ := functionOn_bound hZF hg.1
  have hhist : restrict hZF f x = restrict hZF g x := by
    apply restrict_eq_of_agree hZF hfR.1.1 hgR.1.1
    intro z v hzx
    constructor
    · intro hzv
      obtain ⟨w, hzw⟩ := hg.1.2.2 z (hd x hxd z hzx)
      have heq := goodValue_unique hZF hstep ((hrel z v).mp hzv).2
        ⟨d, g, hd, hdD, hg, hzw⟩
      exact heq.symm ▸ hzw
    · intro hzv
      exact (hrel z v).mpr ⟨htrans x hx z hzx, d, g, hd, hdD, hg, hzv⟩
  rw [hhist]
  exact (recurrence_iff_restrict hZF φ params d g).mp hg.2 x y hxd hgxy

/-- An actual recursion on a transitive domain can be extended at a missing
node whose members already belong to that domain. -/
theorem extend_recursion (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {B f x y : M}
    (hB : Transitive E B) (hx : ¬ E x B) (hprev : Subset E x B)
    (hf : IsRecursion E φ params B f)
    (hy : Step E φ params x (restrict hZF f x) y) :
    Transitive E (insert hZF x B) ∧
      IsRecursion E φ params (insert hZF x B) (update hZF f x y) := by
  have htrans : Transitive E (insert hZF x B) := by
    intro z hz w hw
    rcases (mem_insert hZF z x B).mp hz with hzx | hzB
    · subst z
      exact (mem_insert hZF w x B).mpr (Or.inr (hprev w hw))
    · exact (mem_insert hZF w x B).mpr (Or.inr (hB z hzB w hw))
  refine ⟨htrans, functionOn_update hZF hf.1 hx, ?_⟩
  apply (recurrence_iff_restrict hZF φ params _ _).mpr
  intro z v hz hzv
  rcases (mem_insert hZF z x B).mp hz with hzx | hzB
  · subst z
    have hv : v = y := by
      rcases (rel_update hZF f x y x v).mp hzv with hold | ⟨_, heq⟩
      · exact False.elim (hx (functionOn_typed hZF hf.1 hold))
      · exact heq
    subst v
    rw [restrict_update_of_not_mem hZF f x y x (not_mem_self hZF x)]
    exact hy
  · have hxz : ¬ E x z := fun h => hx (hB z hzB x h)
    have hnot : z ≠ x := fun h => hx (h ▸ hzB)
    have hold : Rel E f z v := by
      rcases (rel_update hZF f x y z v).mp hzv with hold | ⟨heq, _⟩
      · exact hold
      · exact False.elim (hnot heq)
    rw [restrict_update_of_not_mem hZF f x y z hxz]
    exact (recurrence_iff_restrict hZF φ params B f).mp hf.2 z v hzB hold

/-- A unique standard-formula step gives an actual recursion graph on any
transitive ground set, including externally ill-founded ground domains. -/
theorem exists_recursion (hZF : ZFModel E) {D : M} (hD : Transitive E D)
    {n : ℕ} (φ : Formula (n + 3)) (params : Fin n → M)
    (hstep : ∀ x : M, E x D → ∀ g : M, IsFunctionOn E g x →
      ∃! y : M, Step E φ params x g y) :
    ∃ f : M, IsRecursion E φ params D f := by
  classical
  obtain ⟨B, f, hB, htrans, hBD, hf⟩ := exists_goodRecursion hZF φ params D hstep
  have hDB : Subset E D B := by
    intro a ha
    by_contra hnot
    obtain ⟨C, hC⟩ := hZF.separation 1 (Formula.member 0 1).neg
      (fun _ : Fin 1 => B) D
    have hC' : ∀ z : M, E z C ↔ E z D ∧ ¬ E z B := by
      intro z
      exact hC z
    obtain ⟨x, hxC, hmin⟩ := hZF.foundation C ⟨a, (hC' a).mpr ⟨ha, hnot⟩⟩
    obtain ⟨hxD, hxB⟩ := (hC' x).mp hxC
    have hprev : Subset E x B := by
      intro z hz
      by_contra hzB
      exact hmin z hz ((hC' z).mpr ⟨hD x hxD z hz, hzB⟩)
    obtain ⟨y, hy, _⟩ := hstep x hxD (restrict hZF f x)
      (functionOn_restrict hZF hf.1 hprev)
    obtain ⟨hnewtrans, hnew⟩ := extend_recursion hZF htrans hxB hprev hf hy
    have hnewD : Subset E (insert hZF x B) D := by
      intro z hz
      rcases (mem_insert hZF z x B).mp hz with hzx | hzB
      · exact hzx.symm ▸ hxD
      · exact hBD z hzB
    exact hxB ((hB x).mpr ⟨y, insert hZF x B, update hZF f x y,
      hnewtrans, hnewD, hnew, rel_update_at hZF f x y⟩)
  have hEq : B = D := hZF.extensionality B D
    (fun x => ⟨hBD x, hDB x⟩)
  exact ⟨f, hEq ▸ hf⟩

theorem exists_unique_recursion (hZF : ZFModel E) {D : M} (hD : Transitive E D)
    {n : ℕ} (φ : Formula (n + 3)) (params : Fin n → M)
    (hstep : ∀ x : M, E x D → ∀ g : M, IsFunctionOn E g x →
      ∃! y : M, Step E φ params x g y) :
    ∃! f : M, IsFunctionOn E f D ∧ Recurrence E φ params D f := by
  obtain ⟨f, hf⟩ := exists_recursion hZF hD φ params hstep
  exact ⟨f, hf, fun g hg => recursion_unique hZF hD hstep hg hf⟩

end Boffa.InternalSetRecursion
