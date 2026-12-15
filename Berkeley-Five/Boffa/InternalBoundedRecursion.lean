import Boffa.InternalFunctionRestrictions
import Boffa.InternalCompatibleUnions
import Boffa.InternalOrdinalUnions

/-!
# Bounded internal recursion on an arbitrary internal ordinal

The recursion is constructed as one actual ground graph.  Its possible
approximations form a ground subset of the set of bounded partial functions.
The least-disagreement argument uses Separation and internal Foundation,
and the union of all approximations is extended if its domain is proper.
Thus no external well-foundedness of the ordinal is required.

The step rule is a fixed first-order formula with ground parameters.  It
has a unique bounded output on every history of the required internal
length.  No recursion-existence assumption is used.
-/

namespace Boffa.InternalBoundedRecursion

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionUpdates InternalFunctionRestrictions InternalOrdinals

universe u
variable {M : Type u} {E : M → M → Prop}

/-- The step formula has slots `[index,history,value,parameters]`. -/
def Step {n : ℕ} (E : M → M → Prop) (φ : Formula (n + 3))
    (params : Fin n → M) (i g y : M) : Prop :=
  Realize E φ (extend i (extend g (extend y params)))

/-- A recursion law written with a raw first-order restriction predicate. -/
def Recurrence {n : ℕ} (E : M → M → Prop) (φ : Formula (n + 3))
    (params : Fin n → M) (d f : M) : Prop :=
  ∀ i : M, E i d → ∀ y : M, Rel E f i y →
    ∃ g : M, IsRestriction E g f i ∧ Step E φ params i g y

def IsApproximationAt {n : ℕ} (E : M → M → Prop) (φ : Formula (n + 3))
    (params : Fin n → M) (I B d f : M) : Prop :=
  IsOrdinal E d ∧ Subset E d I ∧ IsFunction E f d B ∧
    Recurrence E φ params d f

def IsApproximation {n : ℕ} (E : M → M → Prop) (φ : Formula (n + 3))
    (params : Fin n → M) (I B f : M) : Prop :=
  ∃ d : M, IsApproximationAt E φ params I B d f

/-- In `[g,y,i,f,d,parameters]`, select `[i,g,y,parameters]`. -/
def recurrenceStepVars {n : ℕ} : Fin (n + 3) → Fin (n + 5) :=
  Fin.cases 2 (Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ)))

theorem recurrenceStep_valuation {n : ℕ} (g y i f d : M)
    (params : Fin n → M) :
    (fun k => extend g (extend y (extend i (extend f (extend d params))))
      (recurrenceStepVars k)) = extend i (extend g (extend y params)) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun m => ?_) l <;> rfl

/-- Free slots `[f,d,parameters]`. -/
def recurrenceFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 2) :=
  .all ((Formula.member 0 2).implies
    (.all ((relAt 2 1 0).implies
      ((restrictionAt 0 3 2).and (φ.rename recurrenceStepVars)).exists_)))

theorem realize_recurrenceFormula {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (f d : M) :
    Realize E (recurrenceFormula φ) (extend f (extend d params)) ↔
      Recurrence E φ params d f := by
  simp only [recurrenceFormula, Realize, realize_relAt, realize_exists,
    realize_and, realize_restrictionAt, realize_rename, recurrenceStep_valuation]
  rfl

def approximationRecurrenceVars {n : ℕ} : Fin (n + 2) → Fin (n + 4) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ))

theorem approximationRecurrence_valuation {n : ℕ} (f d I B : M)
    (params : Fin n → M) :
    (fun k => extend f (extend d (extend I (extend B params)))
      (approximationRecurrenceVars k)) = extend f (extend d params) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j <;> rfl

/-- Free slots `[f,d,I,B,parameters]`. -/
def approximationAtFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 4) :=
  (ordinalFormula.rename (unaryVars 1)).and
    ((subsetFormula.rename (binaryVars 1 2)).and
      ((functionFormula.rename (ternaryVars 0 1 3)).and
        ((recurrenceFormula φ).rename approximationRecurrenceVars)))

theorem realize_approximationAtFormula {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (f d I B : M) :
    Realize E (approximationAtFormula φ)
      (extend f (extend d (extend I (extend B params)))) ↔
      IsApproximationAt E φ params I B d f := by
  simp only [approximationAtFormula, realize_and, realize_rename,
    realize_ordinalFormula, realize_subsetFormula, realize_functionFormula,
    approximationRecurrence_valuation, realize_recurrenceFormula]
  rfl

def approximationExistentialVars {n : ℕ} : Fin (n + 4) → Fin (n + 4) :=
  Fin.cases 1 (Fin.cases 0 (Fin.cases 2 (Fin.cases 3
    (fun i => i.succ.succ.succ.succ))))

theorem approximationExistential_valuation {n : ℕ} (d f I B : M)
    (params : Fin n → M) :
    (fun k => extend d (extend f (extend I (extend B params)))
      (approximationExistentialVars k)) =
        extend f (extend d (extend I (extend B params))) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun m => ?_) l
      · rfl
      · refine Fin.cases ?_ (fun a => ?_) m <;> rfl

/-- Free slots `[f,I,B,parameters]`. -/
def approximationFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 3) :=
  ((approximationAtFormula φ).rename approximationExistentialVars).exists_

theorem realize_approximationFormula {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (f I B : M) :
    Realize E (approximationFormula φ) (extend f (extend I (extend B params))) ↔
      IsApproximation E φ params I B f := by
  simp only [approximationFormula, realize_exists, realize_rename,
    approximationExistential_valuation, realize_approximationAtFormula]
  rfl

theorem approximation_partialFunction {n : ℕ} {φ : Formula (n + 3)}
    {params : Fin n → M} {I B f : M}
    (hf : IsApproximation E φ params I B f) : IsPartialFunction E f I B := by
  obtain ⟨d, hd, hsub, hfun, _⟩ := hf
  exact partialFunction_mono hfun.1 hsub (fun _ h => h)

/-- The approximation collection is an actual ground set. -/
theorem exists_approximations (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) (I B : M) :
    ∃ S : M, ∀ f : M, E f S ↔ IsApproximation E φ params I B f := by
  obtain ⟨S, hS⟩ := hZF.separation (n + 2) (approximationFormula φ)
    (extend I (extend B params)) (allPartialFunctions hZF I B)
  refine ⟨S, ?_⟩
  intro f
  rw [hS f, realize_approximationFormula]
  constructor
  · exact fun h => h.2
  · intro hf
    exact ⟨(mem_allPartialFunctions hZF f I B).mpr (approximation_partialFunction hf), hf⟩

/-- Free slots `[i,f,g]`: the two graphs disagree at i. -/
def disagreementFormula : Formula 3 :=
  ((relAt 3 2 1).and ((relAt 4 2 0).and (Formula.equal 1 0).neg)).exists_.exists_

theorem realize_disagreementFormula (i f g : M) :
    Realize E disagreementFormula (extend i (extend f (extend g Fin.elim0))) ↔
      ∃ y z : M, Rel E f i y ∧ Rel E g i z ∧ y ≠ z := by
  simp only [disagreementFormula, realize_exists, realize_and, realize_relAt,
    realize_neg, Realize]
  rfl

theorem recurrence_iff_restrict (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) (d f : M) :
    Recurrence E φ params d f ↔
      ∀ i y : M, E i d → Rel E f i y →
        Step E φ params i (restrict hZF f i) y := by
  constructor
  · intro h i y hi hiy
    obtain ⟨g, hg, hs⟩ := h i hi y hiy
    exact (isRestriction_iff_eq hZF g f i).mp hg ▸ hs
  · intro h i hi y hiy
    exact ⟨restrict hZF f i, isRestriction_restrict hZF f i, h i y hi hiy⟩

/-- Any two valid approximations agree on their common inputs.  A supposed
disagreement produces an actual separated subset of I, whose least member
has equal earlier histories and therefore equal outputs. -/
theorem approximations_agree (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {I B : M}
    (hI : IsOrdinal E I)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunction E g i B →
      ∃! y : M, E y B ∧ Step E φ params i g y)
    {f g : M} (hf : IsApproximation E φ params I B f)
    (hg : IsApproximation E φ params I B g) :
    ∀ x y z : M, Rel E f x y → Rel E g x z → y = z := by
  classical
  obtain ⟨d, hd, hdI, hfun, hrec⟩ := hf
  obtain ⟨e, he, heI, hgun, hreq⟩ := hg
  intro x y z hxy hxz
  by_contra hyz
  have hbad : ∃ i : M, E i I ∧ Realize E disagreementFormula
      (extend i (extend f (extend g Fin.elim0))) :=
    ⟨x, hdI x (rel_typed hZF hfun.1.1 hxy).1,
      (realize_disagreementFormula x f g).mpr ⟨y, z, hxy, hxz, hyz⟩⟩
  obtain ⟨i, hi, _⟩ := definable_min hZF I hI disagreementFormula
    (extend f (extend g Fin.elim0)) hbad
  obtain ⟨a, b, hia, hib, hab⟩ := (realize_disagreementFormula i f g).mp hi.2.1
  have hid : E i d := (rel_typed hZF hfun.1.1 hia).1
  have hie : E i e := (rel_typed hZF hgun.1.1 hib).1
  have hearlier : ∀ j a' b' : M, E j i → Rel E f j a' → Rel E g j b' → a' = b' := by
    intro j a' b' hji hja hjb
    by_contra hne
    exact hi.2.2 j (hI.1 i hi.1 j hji)
      ((realize_disagreementFormula j f g).mpr ⟨a', b', hja, hjb, hne⟩) hji
  have hhist : restrict hZF f i = restrict hZF g i := by
    apply restrict_eq_of_agree hZF hfun.1.1 hgun.1.1
    intro j v hji
    constructor
    · intro hjv
      obtain ⟨w, hjw⟩ := hgun.2 j (he.1 i hie j hji)
      exact (hearlier j v w hji hjv hjw).symm ▸ hjw
    · intro hjv
      obtain ⟨w, hjw⟩ := hfun.2 j (hd.1 i hid j hji)
      exact hearlier j w v hji hjw hjv ▸ hjw
  have hhistfun : IsFunction E (restrict hZF f i) i B :=
    restrict_function hZF hfun (hd.1 i hid)
  obtain ⟨c, _, hc⟩ := hstep i hi.1 (restrict hZF f i) hhistfun
  have ha : E a B ∧ Step E φ params i (restrict hZF f i) a :=
    ⟨(rel_typed hZF hfun.1.1 hia).2,
      (recurrence_iff_restrict hZF φ params d f).mp hrec i a hid hia⟩
  have hb : E b B ∧ Step E φ params i (restrict hZF f i) b := by
    refine ⟨(rel_typed hZF hgun.1.1 hib).2, ?_⟩
    rw [hhist]
    exact (recurrence_iff_restrict hZF φ params e g).mp hreq i b hie hib
  exact hab ((hc a ha).trans (hc b hb).symm)

/-- An approximation whose domain is a member of I can be extended at its
next index.  The successor graph and every earlier restriction are actual
ground objects. -/
theorem extend_approximation (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {I B : M}
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunction E g i B →
      ∃! y : M, E y B ∧ Step E φ params i g y)
    {d f : M} (hf : IsApproximationAt E φ params I B d f) (hdI : E d I) :
    ∃ y : M, IsApproximationAt E φ params I B (succ hZF d) (update hZF f d y) := by
  obtain ⟨hd, hdsub, hfun, hrec⟩ := hf
  obtain ⟨y, hy, _⟩ := hstep d hdI f hfun
  refine ⟨y, isOrdinal_succ hZF hd, ?_, function_update_on_succ hZF hfun hy.1, ?_⟩
  · intro x hx
    rcases (mem_succ hZF x d).mp hx with hx | hx
    · exact hdsub x hx
    · exact hx.symm ▸ hdI
  · apply (recurrence_iff_restrict hZF φ params _ _).mpr
    intro i v hi hiv
    rcases (mem_succ hZF i d).mp hi with hid | hid
    · have hiv' : Rel E f i v := by
        rcases (rel_update hZF f d y i v).mp hiv with hold | ⟨heq, _⟩
        · exact hold
        · exact False.elim (not_mem_self hZF d (heq ▸ hid))
      rw [restrict_update_before_domain hZF hd hid]
      exact (recurrence_iff_restrict hZF φ params d f).mp hrec i v hid hiv'
    · subst i
      have hv : v = y := by
        rcases (rel_update hZF f d y d v).mp hiv with hold | ⟨_, hv⟩
        · exact False.elim (not_mem_self hZF d (rel_typed hZF hfun.1.1 hold).1)
        · exact hv
      subst v
      rw [restrict_update_at_domain hZF hfun.1.1]
      exact hy.2

/-- The union of the actual collection of all approximations is again an
approximation, with its actual bounded domain. -/
theorem union_approximation (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {I B S : M}
    (hI : IsOrdinal E I)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunction E g i B →
      ∃! y : M, E y B ∧ Step E φ params i g y)
    (hS : ∀ f : M, E f S ↔ IsApproximation E φ params I B f) :
    IsApproximationAt E φ params I B (domain hZF (union hZF S) I) (union hZF S) := by
  have hpartial : ∀ f : M, E f S → IsPartialFunction E f I B :=
    fun f hf => approximation_partialFunction ((hS f).mp hf)
  have hcompat : InternalCompatibleUnions.Compatible E S := by
    intro f g hf hg
    exact approximations_agree hZF hI hstep ((hS f).mp hf) ((hS g).mp hg)
  have hU := InternalCompatibleUnions.union_partialFunction hZF hpartial hcompat
  have hdom : ∀ f : M, E f S → ∃ d : M, IsDomain E d f ∧ Transitive E d := by
    intro f hf
    obtain ⟨d, hd, _, hfun, _⟩ := (hS f).mp hf
    refine ⟨d, ?_, hd.1⟩
    intro x
    exact ⟨hfun.2 x, fun ⟨y, hxy⟩ => (rel_typed hZF hfun.1.1 hxy).1⟩
  refine ⟨InternalCompatibleUnions.union_domain_ordinal hZF hI
    (fun f hf => (hpartial f hf).1) hdom, ?_,
    InternalCompatibleUnions.function_on_domain hZF hU, ?_⟩
  · intro x hx
    exact ((mem_domain hZF x (union hZF S) I).mp hx).1
  · apply (recurrence_iff_restrict hZF φ params _ _).mpr
    intro i y _ hiy
    obtain ⟨f, hf, hfiy⟩ := (InternalCompatibleUnions.rel_union hZF S i y).mp hiy
    obtain ⟨d, hd, _, hfun, hrec⟩ := (hS f).mp hf
    have hid : E i d := (rel_typed hZF hfun.1.1 hfiy).1
    have hrestricted : IsFunction E (restrict hZF f i) i B :=
      restrict_function hZF hfun (hd.1 i hid)
    have hsub : Subset E (restrict hZF f i) (union hZF S) := by
      intro z hz
      exact InternalCompatibleUnions.member_subset_union hZF hf z
        (restrict_subset hZF f i z hz)
    rw [restrict_eq_of_extension hZF hrestricted hU hsub]
    exact (recurrence_iff_restrict hZF φ params d f).mp hrec i y hid hfiy

/-- The union of all approximations has full domain: otherwise its next
extension would itself be one of those approximations, putting the old
domain into itself. -/
theorem union_approximations_full_domain (hZF : ZFModel E) {n : ℕ}
    {φ : Formula (n + 3)} {params : Fin n → M} {I B S : M}
    (hI : IsOrdinal E I)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunction E g i B →
      ∃! y : M, E y B ∧ Step E φ params i g y)
    (hS : ∀ f : M, E f S ↔ IsApproximation E φ params I B f) :
    domain hZF (union hZF S) I = I := by
  have hU := union_approximation hZF hI hstep hS
  rcases ordinal_subset_initial hZF hU.1 hI hU.2.1 with heq | hproper
  · exact heq
  · obtain ⟨y, hy⟩ := extend_approximation hZF hstep hU hproper
    have hfS : E (update hZF (union hZF S) (domain hZF (union hZF S) I) y) S :=
      (hS _).mpr ⟨_, hy⟩
    have hrel : Rel E (union hZF S) (domain hZF (union hZF S) I) y :=
      (InternalCompatibleUnions.rel_union hZF S _ y).mpr
        ⟨_, hfS, rel_update_at hZF _ _ y⟩
    exact False.elim (not_mem_self hZF _ (rel_typed hZF hU.2.2.1.1.1 hrel).1)

/-- A fixed definable step rule with unique bounded outputs has one actual
ground recursion graph on the supplied internal ordinal. -/
theorem exists_bounded_recursion (hZF : ZFModel E) {I : M}
    (hI : IsOrdinal E I) {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (B : M)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunction E g i B →
      ∃! y : M, E y B ∧ Realize E φ (extend i (extend g (extend y params)))) :
    ∃ f : M, IsFunction E f I B ∧ ∀ i y : M, E i I → Rel E f i y →
      Realize E φ (extend i (extend (restrict hZF f i) (extend y params))) := by
  obtain ⟨S, hS⟩ := exists_approximations hZF φ params I B
  have hU := union_approximation hZF hI hstep hS
  have hfull := union_approximations_full_domain hZF hI hstep hS
  rw [hfull] at hU
  exact ⟨union hZF S, hU.2.2.1,
    (recurrence_iff_restrict hZF φ params I _).mp hU.2.2.2⟩

/-- Uniqueness is an internal least-disagreement argument, not an external
transfinite-induction principle on the carrier of the ground model. -/
theorem bounded_recursion_unique (hZF : ZFModel E) {I B : M}
    (hI : IsOrdinal E I) {n : ℕ} {φ : Formula (n + 3)}
    {params : Fin n → M}
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunction E g i B →
      ∃! y : M, E y B ∧ Step E φ params i g y)
    {f g : M} (hf : IsFunction E f I B) (hg : IsFunction E g I B)
    (hfrec : Recurrence E φ params I f) (hgrec : Recurrence E φ params I g) :
    f = g := by
  have hagree := approximations_agree hZF hI hstep
    (show IsApproximation E φ params I B f from
      ⟨I, hI, fun _ h => h, hf, hfrec⟩)
    (show IsApproximation E φ params I B g from
      ⟨I, hI, fun _ h => h, hg, hgrec⟩)
  apply graph_ext hZF hf.1.1 hg.1.1
  intro x y
  constructor
  · intro hxy
    obtain ⟨z, hxz⟩ := hg.2 x (rel_typed hZF hf.1.1 hxy).1
    exact (hagree x y z hxy hxz).symm ▸ hxz
  · intro hxy
    obtain ⟨z, hxz⟩ := hf.2 x (rel_typed hZF hg.1.1 hxy).1
    exact hagree x z y hxz hxy ▸ hxz

theorem exists_unique_bounded_recursion (hZF : ZFModel E) {I : M}
    (hI : IsOrdinal E I) {n : ℕ} (φ : Formula (n + 3))
    (params : Fin n → M) (B : M)
    (hstep : ∀ i : M, E i I → ∀ g : M, IsFunction E g i B →
      ∃! y : M, E y B ∧ Step E φ params i g y) :
    ∃! f : M, IsFunction E f I B ∧ Recurrence E φ params I f := by
  obtain ⟨f, hf, hrec⟩ := exists_bounded_recursion hZF hI φ params B hstep
  have hfr : Recurrence E φ params I f :=
    (recurrence_iff_restrict hZF φ params I f).mpr hrec
  refine ⟨f, ⟨hf, hfr⟩, ?_⟩
  intro g hg
  exact bounded_recursion_unique hZF hI hstep hg.1 hf hg.2 hfr

end Boffa.InternalBoundedRecursion
