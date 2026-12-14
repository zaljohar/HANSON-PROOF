import Boffa.InternalOmega
import Boffa.InternalCardinals
import Boffa.InternalRelationOperations

/-!
# Successor absorption for internal infinite ordinals

An actual ground graph shifts the internal natural numbers, sends the new
last point to zero, and fixes the other old points. It injects beta+1 into
beta whenever beta contains the actual internal omega. Consequently an
internal initial ordinal containing omega is closed under successor below
it. No infinite-cardinal square injection is assumed or concluded here.
-/

namespace Boffa.InternalInfiniteCardinals

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOrdinals InternalOmega InternalCardinals

universe u
variable {M : Type u} {E : M → M → Prop}

theorem succ_ne_empty (hZF : ZFModel E) (x : M) : succ hZF x ≠ empty hZF := by
  intro h
  have hx := (mem_succ hZF x x).mpr (Or.inr rfl)
  rw [h] at hx
  exact mem_empty hZF x hx

theorem ordinal_succ_injective (hZF : ZFModel E) {x y : M}
    (hx : IsOrdinal E x) (h : succ hZF x = succ hZF y) : x = y := by
  have hxy : E x y ∨ x = y := by
    apply (mem_succ hZF x y).mp
    rw [← h]
    exact (mem_succ hZF x x).mpr (Or.inr rfl)
  rcases hxy with hxy | heq
  · have hyx : E y x ∨ y = x := by
      apply (mem_succ hZF y x).mp
      rw [h]
      exact (mem_succ hZF y y).mpr (Or.inr rfl)
    rcases hyx with hyx | heq
    · exact False.elim (not_mem_self hZF x (hx.1 y hyx x hxy))
    · exact heq.symm
  · exact heq

def ShiftRel (E : M → M → Prop) (β N z x y : M) : Prop :=
  (x = β ∧ y = z) ∨ (E x N ∧ IsSuccessor E y x) ∨
    (¬ E x N ∧ x ≠ β ∧ y = x)

/-- Slots `[input,output,beta,omega,zero]`. -/
def shiftFormula : Formula 5 :=
  ((Formula.equal 0 2).and (Formula.equal 1 4)).or
    (((Formula.member 0 3).and (successorAt 1 0)).or
      ((Formula.member 0 3).neg.and
        ((Formula.equal 0 2).neg.and (Formula.equal 1 0))))

@[simp] theorem realize_shiftFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E shiftFormula env ↔
      ShiftRel E (env 2) (env 3) (env 4) (env 0) (env 1) := by
  simp only [shiftFormula, realize_or, realize_and, Realize, realize_successorAt,
    realize_neg, ShiftRel]

theorem beta_not_mem_omega (hZF : ZFModel E) {β : M}
    (hω : Subset E (omega hZF) β) : ¬ E β (omega hZF) :=
  fun h => not_mem_self hZF β (hω β h)

theorem shiftRel_functional (hZF : ZFModel E) {β : M}
    (hω : Subset E (omega hZF) β) {x y z : M}
    (hy : ShiftRel E β (omega hZF) (empty hZF) x y)
    (hz : ShiftRel E β (omega hZF) (empty hZF) x z) : y = z := by
  rcases hy with ⟨rfl, rfl⟩ | ⟨hx, hy⟩ | ⟨hx, hxb, rfl⟩
  · rcases hz with ⟨_, rfl⟩ | ⟨hx, _⟩ | ⟨_, hxb, _⟩
    · rfl
    · exact False.elim (beta_not_mem_omega hZF hω hx)
    · exact False.elim (hxb rfl)
  · rcases hz with ⟨rfl, _⟩ | ⟨_, hz⟩ | ⟨hx', _, _⟩
    · exact False.elim (beta_not_mem_omega hZF hω hx)
    · exact ((isSuccessor_iff hZF y x).mp hy).trans
        ((isSuccessor_iff hZF z x).mp hz).symm
    · exact False.elim (hx' hx)
  · rcases hz with ⟨hxb', _⟩ | ⟨hx', _⟩ | ⟨_, _, rfl⟩
    · exact False.elim (hxb hxb')
    · exact False.elim (hx hx')
    · rfl

theorem shiftRel_injective (hZF : ZFModel E) {β x y z : M}
    (hxz : ShiftRel E β (omega hZF) (empty hZF) x z)
    (hyz : ShiftRel E β (omega hZF) (empty hZF) y z) : x = y := by
  rcases hxz with ⟨rfl, rfl⟩ | ⟨hx, hxz⟩ | ⟨hx, hxb, rfl⟩
  · rcases hyz with ⟨rfl, _⟩ | ⟨_, hyz⟩ | ⟨hy, _, heq⟩
    · rfl
    · exact False.elim (succ_ne_empty hZF y ((isSuccessor_iff hZF _ y).mp hyz).symm)
    · exact False.elim (hy (heq ▸ empty_mem_omega hZF))
  · have hz : z = succ hZF x := (isSuccessor_iff hZF z x).mp hxz
    rcases hyz with ⟨_, heq⟩ | ⟨hy, hyz⟩ | ⟨hy, _, heq⟩
    · exact False.elim (succ_ne_empty hZF x (hz.symm.trans heq))
    · exact ordinal_succ_injective hZF (natural_isOrdinal hZF hx)
        (hz.symm.trans ((isSuccessor_iff hZF z y).mp hyz))
    · have hyω : E y (omega hZF) := (hz.symm.trans heq) ▸ succ_mem_omega hZF hx
      exact False.elim (hy hyω)
  · rcases hyz with ⟨_, heq⟩ | ⟨hy, hyz⟩ | ⟨_, _, heq⟩
    · exact False.elim (hx (heq.symm ▸ empty_mem_omega hZF))
    · exact False.elim (hx (((isSuccessor_iff hZF _ y).mp hyz).symm ▸ succ_mem_omega hZF hy))
    · exact heq

theorem exists_successor_injection (hZF : ZFModel E) {β : M}
    (hω : Subset E (omega hZF) β) : Injects E (succ hZF β) β := by
  classical
  let params : Fin 3 → M := extend β (extend (omega hZF) (extend (empty hZF) Fin.elim0))
  refine ⟨graph hZF shiftFormula params (succ hZF β) β, ?_⟩
  apply graph_injection hZF shiftFormula params (succ hZF β) β
  · intro x y z _ _ _ hy hz
    exact shiftRel_functional hZF hω
      ((realize_shiftFormula E _).mp hy) ((realize_shiftFormula E _).mp hz)
  · intro x hx
    by_cases hxb : x = β
    · exact ⟨empty hZF, hω _ (empty_mem_omega hZF),
        (realize_shiftFormula E _).mpr (Or.inl ⟨hxb, rfl⟩)⟩
    · by_cases hxω : E x (omega hZF)
      · exact ⟨succ hZF x, hω _ (succ_mem_omega hZF hxω),
          (realize_shiftFormula E _).mpr
            (Or.inr (Or.inl ⟨hxω, fun y => mem_succ hZF y x⟩))⟩
      · have hxβ : E x β := ((mem_succ hZF x β).mp hx).resolve_right hxb
        exact ⟨x, hxβ, (realize_shiftFormula E _).mpr
          (Or.inr (Or.inr ⟨hxω, hxb, rfl⟩))⟩
  · intro x y z _ _ _ hx hy
    exact shiftRel_injective hZF
      ((realize_shiftFormula E _).mp hx) ((realize_shiftFormula E _).mp hy)

/-- Every successor below an initial ordinal containing omega remains
strictly below it. The absorption injection is constructed above. -/
theorem infinite_cardinal_successor_closed (hZF : ZFModel E) {μ : M}
    (hμ : IsCardinal E μ) (hω : Subset E (omega hZF) μ) :
    ∀ β : M, E β μ → E (succ hZF β) μ := by
  intro β hβ
  have hβord := isOrdinal_of_mem hμ.1 hβ
  have hsuccsub : Subset E (succ hZF β) μ := by
    intro x hx
    rcases (mem_succ hZF x β).mp hx with hx | hx
    · exact hμ.1.1 β hβ x hx
    · exact hx.symm ▸ hβ
  rcases ordinal_subset_initial hZF (isOrdinal_succ hZF hβord) hμ.1 hsuccsub with hEq | hmem
  · have hβω : E β (omega hZF) ∨ Subset E (omega hZF) β := by
      rcases ordinal_trichotomy hZF hβord (omega_isOrdinal hZF) with h | h | h
      · exact Or.inl h
      · exact Or.inr (h ▸ (fun _ hx => hx))
      · exact Or.inr (hβord.1 _ h)
    rcases hβω with hβω | hωβ
    · exact hω _ (succ_mem_omega hZF hβω)
    · have hInj : Injects E μ β := hEq ▸ exists_successor_injection hZF hωβ
      exact False.elim (hμ.2 β hβ hInj)
  · exact hmem

/-- Redirect one exceptional target b to c, retaining other values. -/
def Redirect (E : M → M → Prop) (f b c x y : M) : Prop :=
  ∃ z : M, Rel E f x z ∧ ((z = b ∧ y = c) ∨ (z ≠ b ∧ y = z))

def redirectFormula : Formula 5 :=
  ((relAt 3 1 0).and
    (((Formula.equal 0 4).and (Formula.equal 2 5)).or
      ((Formula.equal 0 4).neg.and (Formula.equal 2 0)))).exists_

@[simp] theorem realize_redirectFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E redirectFormula env ↔
      Redirect E (env 2) (env 3) (env 4) (env 0) (env 1) := by
  simp only [redirectFormula, realize_exists, realize_and, realize_or,
    realize_relAt, realize_neg, Realize, Redirect]
  rfl

theorem redirect_functional {f b c x y z : M} (hf : IsFunctional E f)
    (hy : Redirect E f b c x y) (hz : Redirect E f b c x z) : y = z := by
  obtain ⟨a, hxa, ha⟩ := hy
  obtain ⟨d, hxd, hd⟩ := hz
  have had := hf x a d hxa hxd
  subst d
  rcases ha with ⟨rfl, rfl⟩ | ⟨hab, rfl⟩
  · rcases hd with ⟨_, hzc⟩ | ⟨hbb, _⟩
    · exact hzc.symm
    · exact False.elim (hbb rfl)
  · rcases hd with ⟨hab', _⟩ | ⟨_, rfl⟩
    · exact False.elim (hab hab')
    · rfl

theorem redirect_injective {f b c x y z : M}
    (hf : ∀ a d v : M, Rel E f a v → Rel E f d v → a = d)
    (hxc : ¬ Rel E f x c) (hyc : ¬ Rel E f y c)
    (hxz : Redirect E f b c x z) (hyz : Redirect E f b c y z) : x = y := by
  obtain ⟨a, hxa, ha⟩ := hxz
  obtain ⟨d, hyd, hd⟩ := hyz
  rcases ha with ⟨rfl, rfl⟩ | ⟨hab, rfl⟩
  · rcases hd with ⟨rfl, _⟩ | ⟨_, hcd⟩
    · exact hf x y _ hxa hyd
    · exact False.elim (hyc (hcd.symm ▸ hyd))
  · rcases hd with ⟨rfl, hac⟩ | ⟨_, had⟩
    · exact False.elim (hxc (hac ▸ hxa))
    · exact hf x y _ hxa (had.symm ▸ hyd)

/-- Removing one source point and one target point preserves existence
of an injection. The necessary output redirection is an actual graph. -/
theorem injection_remove_point (hZF : ZFModel E) {f A B a b : M}
    (hf : IsInjection E f (insert hZF a A) (insert hZF b B))
    (ha : ¬ E a A) : Injects E A B := by
  classical
  obtain ⟨c, hac⟩ := hf.1.2 a ((mem_insert hZF a a A).mpr (Or.inl rfl))
  have hAvoid : ∀ x : M, E x A → ¬ Rel E f x c := by
    intro x hx hxc
    have hxa := hf.2 x a c hxc hac
    exact ha (hxa ▸ hx)
  let params : Fin 3 → M := extend f (extend b (extend c Fin.elim0))
  refine ⟨graph hZF redirectFormula params A B, ?_⟩
  apply graph_injection hZF redirectFormula params A B
  · intro x y z _ _ _ hxy hxz
    exact redirect_functional hf.1.1.2
      ((realize_redirectFormula E _).mp hxy) ((realize_redirectFormula E _).mp hxz)
  · intro x hx
    obtain ⟨z, hxz⟩ := hf.1.2 x ((mem_insert hZF x a A).mpr (Or.inr hx))
    have hzB := (mem_insert hZF z b B).mp (rel_typed hZF hf.1.1.1 hxz).2
    by_cases hzb : z = b
    · have hcB : E c B := by
        rcases (mem_insert hZF c b B).mp (rel_typed hZF hf.1.1.1 hac).2 with hcb | hcB
        · exact False.elim (hAvoid x hx ((hzb.trans hcb.symm) ▸ hxz))
        · exact hcB
      exact ⟨c, hcB, (realize_redirectFormula E _).mpr
        ⟨z, hxz, Or.inl ⟨hzb, rfl⟩⟩⟩
    · exact ⟨z, hzB.resolve_left hzb, (realize_redirectFormula E _).mpr
        ⟨z, hxz, Or.inr ⟨hzb, rfl⟩⟩⟩
  · intro x y z hx hy _ hxz hyz
    exact redirect_injective hf.2 (hAvoid x hx) (hAvoid y hy)
      ((realize_redirectFormula E _).mp hxz) ((realize_redirectFormula E _).mp hyz)

/-- No injection from the successor of n into n. The successor object is
specified inside the formula, so induction is a genuine ground instance. -/
def pigeonholeFormula : Formula 1 :=
  (((successorAt 0 1).and (injectsAt 0 1)).exists_).neg

theorem realize_pigeonholeFormula (hZF : ZFModel E) (env : Fin 1 → M) :
    Realize E pigeonholeFormula env ↔ ¬ Injects E (succ hZF (env 0)) (env 0) := by
  simp only [pigeonholeFormula, realize_neg, realize_exists,
    realize_and, realize_successorAt, realize_injectsAt]
  constructor
  · intro h hinj
    exact h ⟨succ hZF (env 0), (isSuccessor_iff hZF _ _).mpr rfl, hinj⟩
  · rintro h ⟨s, hs, hinj⟩
    exact h ((isSuccessor_iff hZF s _).mp hs ▸ hinj)

theorem natural_no_successor_injection (hZF : ZFModel E) {n : M}
    (hn : E n (omega hZF)) : ¬ Injects E (succ hZF n) n := by
  have h := omega_induction hZF pigeonholeFormula Fin.elim0 ?_ ?_
  · exact (realize_pigeonholeFormula hZF _).mp (h n hn)
  · apply (realize_pigeonholeFormula hZF _).mpr
    rintro ⟨f, hf⟩
    obtain ⟨y, hxy⟩ := hf.1.2 (empty hZF)
      ((mem_succ hZF _ _).mpr (Or.inr rfl))
    exact mem_empty hZF y (rel_typed hZF hf.1.1.1 hxy).2
  · intro x _ hx
    apply (realize_pigeonholeFormula hZF _).mpr
    rintro ⟨f, hf⟩
    exact (realize_pigeonholeFormula hZF _).mp hx
      (injection_remove_point hZF hf (not_mem_self hZF (succ hZF x)))

/-- Omega is an actual initial ordinal, proved by internal finite
pigeonhole induction rather than external induction on natural numerals. -/
theorem omega_isCardinal (hZF : ZFModel E) : IsCardinal E (omega hZF) := by
  refine ⟨omega_isOrdinal hZF, ?_⟩
  intro n hn hinj
  apply natural_no_successor_injection hZF hn
  exact injects_mono_domain hZF (omega_transitive hZF _ (succ_mem_omega hZF hn)) hinj

theorem natural_isCardinal (hZF : ZFModel E) {n : M}
    (hn : E n (omega hZF)) : IsCardinal E n := by
  have hnord := natural_isOrdinal hZF hn
  refine ⟨hnord, ?_⟩
  intro β hβ hinj
  have hβω := omega_transitive hZF n hn β hβ
  apply natural_no_successor_injection hZF hβω
  apply injects_mono_domain hZF (B := n) ?_ hinj
  intro x hx
  rcases (mem_succ hZF x β).mp hx with hx | hx
  · exact hnord.1 β hβ x hx
  · exact hx.symm ▸ hβ

end Boffa.InternalInfiniteCardinals
