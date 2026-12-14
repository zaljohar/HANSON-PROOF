import Boffa.InternalBoundedRecursion
import Boffa.InternalUnboundedFunctions
import Boffa.InternalInduction
import Boffa.InternalOmega

/-!
# Actual internal transfinite recursion without an output bound

A standard formula with a unique next value on every actual history has an
actual recursion graph on any internal ordinal. Unique closed-segment graphs
are collected by Replacement and unioned. The proofs use separated least
counterexamples and internal formula induction, not external well-foundedness.
-/

namespace Boffa.InternalTransfiniteRecursion

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalFunctionRestrictions InternalOrdinals
  InternalUnboundedFunctions InternalBoundedRecursion InternalOmega
  InternalCompatibleUnions

universe u
variable {M : Type u} {E : M → M → Prop}

def IsRecursion {n : ℕ} (E : M → M → Prop) (φ : Formula (n + 3))
    (params : Fin n → M) (d f : M) : Prop :=
  IsFunctionOn E f d ∧ Recurrence E φ params d f

/-- Free slots `[f,d,parameters]`. -/
def recursionFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 2) :=
  (functionOnAt 0 1).and (recurrenceFormula φ)

theorem realize_recursionFormula {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (f d : M) :
    Realize E (recursionFormula φ) (extend f (extend d params)) ↔
      IsRecursion E φ params d f := by
  simp only [recursionFormula, realize_and, realize_functionOnAt,
    realize_recurrenceFormula, IsRecursion]
  rfl

/-- Least disagreement is an actual separated subset of the common ordinal
bound. Its earlier histories agree, so uniqueness forces the next values equal. -/
theorem recursions_agree (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {I : M}
    (hI : IsOrdinal E I)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunctionOn E g i →
      ∃! y : M, Step E φ params i g y)
    {d e f g : M} (hd : IsOrdinal E d) (hdI : Subset E d I)
    (he : IsOrdinal E e) (_heI : Subset E e I)
    (hf : IsRecursion E φ params d f) (hg : IsRecursion E φ params e g) :
    ∀ x y z : M, Rel E f x y → Rel E g x z → y = z := by
  classical
  intro x y z hxy hxz
  by_contra hyz
  have hbad : ∃ i : M, E i I ∧ Realize E disagreementFormula
      (extend i (extend f (extend g Fin.elim0))) :=
    ⟨x, hdI x (functionOn_typed hZF hf.1 hxy),
      (realize_disagreementFormula x f g).mpr ⟨y, z, hxy, hxz, hyz⟩⟩
  obtain ⟨i, hi, _⟩ := definable_min hZF I hI disagreementFormula
    (extend f (extend g Fin.elim0)) hbad
  obtain ⟨a, b, hia, hib, hab⟩ := (realize_disagreementFormula i f g).mp hi.2.1
  have hid : E i d := functionOn_typed hZF hf.1 hia
  have hie : E i e := functionOn_typed hZF hg.1 hib
  have hprev : ∀ j a' b' : M, E j i → Rel E f j a' → Rel E g j b' → a' = b' := by
    intro j a' b' hji hja hjb
    by_contra hne
    exact hi.2.2 j (hI.1 i hi.1 j hji)
      ((realize_disagreementFormula j f g).mpr ⟨a', b', hja, hjb, hne⟩) hji
  obtain ⟨B, hfB⟩ := functionOn_bound hZF hf.1
  obtain ⟨C, hgC⟩ := functionOn_bound hZF hg.1
  have hhist : restrict hZF f i = restrict hZF g i := by
    apply restrict_eq_of_agree hZF hfB.1.1 hgC.1.1
    intro j v hji
    constructor
    · intro hjv
      obtain ⟨w, hjw⟩ := hg.1.2.2 j (he.1 i hie j hji)
      exact (hprev j v w hji hjv hjw).symm ▸ hjw
    · intro hjv
      obtain ⟨w, hjw⟩ := hf.1.2.2 j (hd.1 i hid j hji)
      exact hprev j w v hji hjw hjv ▸ hjw
  obtain ⟨c, _, hc⟩ := hstep i hi.1 (restrict hZF f i)
    (functionOn_restrict hZF hf.1 (hd.1 i hid))
  have ha := (recurrence_iff_restrict hZF φ params d f).mp hf.2 i a hid hia
  have hb : Step E φ params i (restrict hZF f i) b := by
    rw [hhist]
    exact (recurrence_iff_restrict hZF φ params e g).mp hg.2 i b hie hib
  exact hab ((hc a ha).trans (hc b hb).symm)

theorem recursion_unique (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {I : M}
    (hI : IsOrdinal E I)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunctionOn E g i →
      ∃! y : M, Step E φ params i g y)
    {f g : M} (hf : IsRecursion E φ params I f) (hg : IsRecursion E φ params I g) :
    f = g := by
  have ha := recursions_agree hZF hI hstep hI (fun _ h => h)
    hI (fun _ h => h) hf hg
  apply functionOn_ext hZF hf.1 hg.1
  intro x y
  constructor
  · intro hxy
    obtain ⟨z, hxz⟩ := hg.1.2.2 x (functionOn_typed hZF hf.1 hxy)
    exact (ha x y z hxy hxz).symm ▸ hxz
  · intro hxy
    obtain ⟨z, hxz⟩ := hf.1.2.2 x (functionOn_typed hZF hg.1 hxy)
    exact ha x z y hxz hxy ▸ hxz

/-- Restricting an actual recursion to an ordinal initial segment preserves
its law; all histories are the same actual graph restrictions. -/
theorem recursion_restrict (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {I d f : M}
    (hd : IsOrdinal E d) (hdI : Subset E d I)
    (hf : IsRecursion E φ params I f) :
    IsRecursion E φ params d (restrict hZF f d) := by
  refine ⟨functionOn_restrict hZF hf.1 hdI, ?_⟩
  apply (recurrence_iff_restrict hZF φ params d _).mpr
  intro i y hi hiy
  rw [restrict_restrict_of_subset hZF (hd.1 i hi)]
  exact (recurrence_iff_restrict hZF φ params I f).mp hf.2 i y (hdI i hi)
    ((rel_restrict hZF f d i y).mp hiy).1

/-- A supplied actual family of compatible ordinal recursions has its actual
union as a recursion on the covered domain. -/
theorem union_recursion (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {I A S : M}
    (hI : IsOrdinal E I)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunctionOn E g i →
      ∃! y : M, Step E φ params i g y)
    (hAI : Subset E A I)
    (hS : ∀ f : M, E f S → ∃ d : M,
      IsOrdinal E d ∧ Subset E d A ∧ IsRecursion E φ params d f)
    (hcover : ∀ x : M, E x A → ∃ f : M, E f S ∧ ∃ y : M, Rel E f x y) :
    IsRecursion E φ params A (union hZF S) := by
  have hcompat : Compatible E S := by
    intro f g hf hg
    obtain ⟨d, hd, hdA, hfr⟩ := hS f hf
    obtain ⟨e, he, heA, hgr⟩ := hS g hg
    exact recursions_agree hZF hI hstep hd (fun x hx => hAI x (hdA x hx))
      he (fun x hx => hAI x (heA x hx)) hfr hgr
  have hfun : IsFunctionOn E (union hZF S) A := union_functionOn hZF
    (fun f hf => by
      obtain ⟨d, _, hdA, hfr⟩ := hS f hf
      exact ⟨d, hdA, hfr.1⟩) hcompat hcover
  refine ⟨hfun, ?_⟩
  apply (recurrence_iff_restrict hZF φ params A (union hZF S)).mpr
  intro i y _ hiy
  obtain ⟨f, hf, hfiy⟩ := (rel_union hZF S i y).mp hiy
  obtain ⟨d, hd, _, hfr⟩ := hS f hf
  have hid := functionOn_typed hZF hfr.1 hfiy
  have hrest := functionOn_restrict hZF hfr.1 (hd.1 i hid)
  obtain ⟨B, hrestB⟩ := functionOn_bound hZF hrest
  obtain ⟨C, hUC⟩ := functionOn_bound hZF hfun
  have hsub : Subset E (restrict hZF f i) (union hZF S) := by
    intro z hz
    exact member_subset_union hZF hf z (restrict_subset hZF f i z hz)
  rw [restrict_eq_of_extension hZF hrestB hUC.1 hsub]
  exact (recurrence_iff_restrict hZF φ params d f).mp hfr.2 i y hid hfiy

theorem extend_recursion (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {I i f : M}
    (hI : IsOrdinal E I)
    (hstep : ∀ j : M, E j I → ∀ g : M, IsFunctionOn E g j →
      ∃! y : M, Step E φ params j g y)
    (hi : E i I) (hf : IsRecursion E φ params i f) :
    ∃ g : M, IsRecursion E φ params (succ hZF i) g := by
  have hiord := isOrdinal_of_mem hI hi
  obtain ⟨y, hy, _⟩ := hstep i hi f hf.1
  have hfup : IsFunctionOn E (update hZF f i y) (succ hZF i) :=
    functionOn_update hZF hf.1 (not_mem_self hZF i)
  refine ⟨update hZF f i y, hfup, ?_⟩
  apply (recurrence_iff_restrict hZF φ params _ _).mpr
  intro j v hj hjv
  rcases (mem_succ hZF j i).mp hj with hji | hji
  · have hjv' : Rel E f j v := by
      rcases (rel_update hZF f i y j v).mp hjv with hold | ⟨heq, _⟩
      · exact hold
      · exact False.elim (not_mem_self hZF i (heq ▸ hji))
    rw [restrict_update_before_domain hZF hiord hji]
    exact (recurrence_iff_restrict hZF φ params i f).mp hf.2 j v hji hjv'
  · subst j
    have hv : v = y := by
      rcases (rel_update hZF f i y i v).mp hjv with hold | ⟨_, hv⟩
      · exact False.elim (not_mem_self hZF i (functionOn_typed hZF hf.1 hold))
      · exact hv
    subst v
    obtain ⟨B, hfB⟩ := functionOn_bound hZF hf.1
    rw [restrict_update_at_domain hZF hfB.1.1]
    exact hy

/-- A closed recursion through i is coded without a semantic successor symbol. -/
def ClosedRecursion {n : ℕ} (E : M → M → Prop) (φ : Formula (n + 3))
    (params : Fin n → M) (i f : M) : Prop :=
  ∃ d : M, IsSuccessor E d i ∧ IsRecursion E φ params d f

/-- In `[d,i,f,parameters]`, select `[f,d,parameters]`. -/
def closedRecursionVars {n : ℕ} : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 2 (Fin.cases 0 (fun k => k.succ.succ.succ))

theorem closedRecursion_valuation {n : ℕ} (d i f : M) (params : Fin n → M) :
    (fun k => extend d (extend i (extend f params)) (closedRecursionVars k)) =
      extend f (extend d params) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j <;> rfl

/-- Free slots `[i,f,parameters]`. -/
def closedRecursionFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 2) :=
  ((successorAt 0 1).and ((recursionFormula φ).rename closedRecursionVars)).exists_

theorem realize_closedRecursionFormula {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (i f : M) :
    Realize E (closedRecursionFormula φ) (extend i (extend f params)) ↔
      ClosedRecursion E φ params i f := by
  simp only [closedRecursionFormula, realize_exists, realize_and,
    realize_successorAt, realize_rename, closedRecursion_valuation,
    realize_recursionFormula]
  rfl

def closedExistsVars {n : ℕ} : Fin (n + 2) → Fin (n + 2) :=
  Fin.cases 1 (Fin.cases 0 (fun k => k.succ.succ))

theorem closedExists_valuation {n : ℕ} (f i : M) (params : Fin n → M) :
    (fun k => extend f (extend i params) (closedExistsVars k)) =
      extend i (extend f params) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j <;> rfl

/-- Free slots `[i,parameters]`. -/
def hasClosedRecursionFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 1) :=
  ((closedRecursionFormula φ).rename closedExistsVars).exists_

theorem realize_hasClosedRecursionFormula {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (i : M) :
    Realize E (hasClosedRecursionFormula φ) (extend i params) ↔
      ∃ f : M, ClosedRecursion E φ params i f := by
  simp only [hasClosedRecursionFormula, realize_exists, realize_rename,
    closedExists_valuation, realize_closedRecursionFormula]

theorem closedRecursion_iff (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) (i f : M) :
    ClosedRecursion E φ params i f ↔ IsRecursion E φ params (succ hZF i) f := by
  constructor
  · rintro ⟨d, hd, hrec⟩
    exact (isSuccessor_iff hZF d i).mp hd ▸ hrec
  · intro hrec
    exact ⟨succ hZF i, fun x => mem_succ hZF x i, hrec⟩

theorem successor_subset (hZF : ZFModel E) {i I : M}
    (hI : IsOrdinal E I) (hi : E i I) : Subset E (succ hZF i) I := by
  intro x hx
  rcases (mem_succ hZF x i).mp hx with hxi | hxi
  · exact hI.1 i hi x hxi
  · exact hxi.symm ▸ hi

theorem closedRecursion_unique (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {I i f g : M}
    (hI : IsOrdinal E I)
    (hstep : ∀ j : M, E j I → ∀ h : M, IsFunctionOn E h j →
      ∃! y : M, Step E φ params j h y)
    (hi : E i I)
    (hf : ClosedRecursion E φ params i f) (hg : ClosedRecursion E φ params i g) :
    f = g := by
  exact recursion_unique hZF (isOrdinal_succ hZF (isOrdinal_of_mem hI hi))
    (fun j hj => hstep j (successor_subset hZF hI hi j hj))
    ((closedRecursion_iff hZF φ params i f).mp hf)
    ((closedRecursion_iff hZF φ params i g).mp hg)

/-- Internal induction proves a closed recursion through every member of I.
Replacement collects the unique earlier graphs at each step. -/
theorem exists_closedRecursion (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) {I : M}
    (hI : IsOrdinal E I)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunctionOn E g i →
      ∃! y : M, Step E φ params i g y) :
    ∀ i : M, E i I → ∃ f : M, ClosedRecursion E φ params i f := by
  have hp : ∀ i : M, E i I →
      Realize E (hasClosedRecursionFormula φ) (extend i params) := by
    apply InternalInduction.transitive_bound_induction hZF I
      (fun i j hi hj => hI.1 i hi j hj) (hasClosedRecursionFormula φ) params
    intro i hi ih
    have hex : ∀ j : M, E j i → ∃! f : M,
        Realize E (closedRecursionFormula φ) (extend j (extend f params)) := by
      intro j hj
      obtain ⟨f, hf⟩ := (realize_hasClosedRecursionFormula φ params j).mp (ih j hj)
      refine ⟨f, (realize_closedRecursionFormula φ params j f).mpr hf, ?_⟩
      intro g hg
      exact closedRecursion_unique hZF hI hstep (hI.1 i hi j hj)
        ((realize_closedRecursionFormula φ params j g).mp hg) hf
    obtain ⟨S, hS⟩ := hZF.replacement n (closedRecursionFormula φ) params i hex
    have hmembers : ∀ f : M, E f S ↔ ∃ j : M, E j i ∧ ClosedRecursion E φ params j f := by
      intro f
      rw [hS f]
      simp only [realize_closedRecursionFormula]
    have hrec : IsRecursion E φ params i (union hZF S) := by
      apply union_recursion hZF hI hstep (hI.1 i hi)
      · intro f hf
        obtain ⟨j, hj, hfr⟩ := (hmembers f).mp hf
        exact ⟨succ hZF j, isOrdinal_succ hZF (isOrdinal_of_mem (isOrdinal_of_mem hI hi) hj),
          successor_subset hZF (isOrdinal_of_mem hI hi) hj,
          (closedRecursion_iff hZF φ params j f).mp hfr⟩
      · intro j hj
        obtain ⟨f, hf, _⟩ := hex j hj
        have hfr := (realize_closedRecursionFormula φ params j f).mp hf
        have hfun := ((closedRecursion_iff hZF φ params j f).mp hfr).1
        obtain ⟨y, hjy⟩ := hfun.2.2 j ((mem_succ hZF j j).mpr (Or.inr rfl))
        exact ⟨f, (hmembers f).mpr ⟨j, hj, hfr⟩, y, hjy⟩
    obtain ⟨g, hg⟩ := extend_recursion hZF hI hstep hi hrec
    exact (realize_hasClosedRecursionFormula φ params i).mpr
      ⟨g, (closedRecursion_iff hZF φ params i g).mpr hg⟩
  intro i hi
  exact (realize_hasClosedRecursionFormula φ params i).mp (hp i hi)

/-- A total unique definable step produces an actual ground recursion graph
on any internal ordinal, with no preselected bound on the output values. -/
theorem exists_recursion (hZF : ZFModel E) {I : M}
    (hI : IsOrdinal E I) {n : ℕ} (φ : Formula (n + 3)) (params : Fin n → M)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunctionOn E g i →
      ∃! y : M, Step E φ params i g y) :
    ∃ f : M, IsRecursion E φ params I f := by
  have hex : ∀ i : M, E i I → ∃! f : M,
      Realize E (closedRecursionFormula φ) (extend i (extend f params)) := by
    intro i hi
    obtain ⟨f, hf⟩ := exists_closedRecursion hZF φ params hI hstep i hi
    refine ⟨f, (realize_closedRecursionFormula φ params i f).mpr hf, ?_⟩
    intro g hg
    exact closedRecursion_unique hZF hI hstep hi
      ((realize_closedRecursionFormula φ params i g).mp hg) hf
  obtain ⟨S, hS⟩ := hZF.replacement n (closedRecursionFormula φ) params I hex
  have hmembers : ∀ f : M, E f S ↔ ∃ i : M, E i I ∧ ClosedRecursion E φ params i f := by
    intro f
    rw [hS f]
    simp only [realize_closedRecursionFormula]
  refine ⟨union hZF S, ?_⟩
  apply union_recursion hZF hI hstep (fun _ h => h)
  · intro f hf
    obtain ⟨i, hi, hfr⟩ := (hmembers f).mp hf
    exact ⟨succ hZF i, isOrdinal_succ hZF (isOrdinal_of_mem hI hi),
      successor_subset hZF hI hi, (closedRecursion_iff hZF φ params i f).mp hfr⟩
  · intro i hi
    obtain ⟨f, hf, _⟩ := hex i hi
    have hfr := (realize_closedRecursionFormula φ params i f).mp hf
    have hfun := ((closedRecursion_iff hZF φ params i f).mp hfr).1
    obtain ⟨y, hiy⟩ := hfun.2.2 i ((mem_succ hZF i i).mpr (Or.inr rfl))
    exact ⟨f, (hmembers f).mpr ⟨i, hi, hfr⟩, y, hiy⟩

theorem exists_unique_recursion (hZF : ZFModel E) {I : M}
    (hI : IsOrdinal E I) {n : ℕ} (φ : Formula (n + 3)) (params : Fin n → M)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunctionOn E g i →
      ∃! y : M, Step E φ params i g y) :
    ∃! f : M, IsFunctionOn E f I ∧ Recurrence E φ params I f := by
  obtain ⟨f, hf⟩ := exists_recursion hZF hI φ params hstep
  exact ⟨f, hf, fun g hg => recursion_unique hZF hI hstep hg hf⟩

end Boffa.InternalTransfiniteRecursion
