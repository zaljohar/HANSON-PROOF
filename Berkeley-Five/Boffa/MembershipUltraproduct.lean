import Boffa.CountableSyntax
import Boffa.FormulaOperations
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Data.Nat.Find

/-! A sequential ultraproduct for the actual membership syntax, including
the finite-tuple extension property needed for back and forth. -/
namespace Boffa.MembershipUltraproduct
open MembershipLanguage Filter

universe u
variable {A : ℕ → Type u}

noncomputable abbrev U := hyperfilter ℕ
abbrev Space (A : ℕ → Type u) := Quotient (productSetoid U.toFilter A)

noncomputable def point (a : ∀ i, A i) : Space A := Quotient.mk _ a

def mem (E : ∀ i, A i → A i → Prop) (a b : Space A) : Prop :=
  Quotient.liftOn₂ a b (fun x y => ∀ᶠ i in U, E i (x i) (y i)) (by
    intro x y x' y' hx hy
    change ∀ᶠ i in U, x i = x' i at hx
    change ∀ᶠ i in U, y i = y' i at hy
    apply propext
    apply eventually_congr
    exact (hx.and hy).mono (fun i h => by rw [h.1,h.2]))

variable (E : ∀ i, A i → A i → Prop) [∀ i, Nonempty (A i)]

theorem los {n : ℕ} (φ : Formula n) (a : Fin n → ∀ i, A i) :
    Realize (mem E) φ (fun j => point (a j)) ↔
      ∀ᶠ i in U, Realize (E i) φ (fun j => a j i) := by
  classical
  induction φ with
  | falsum => exact (eventually_const (f := U.toFilter)).symm
  | equal j k => exact ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
  | member j k => exact Iff.rfl
  | implies p q ip iq =>
    simp only [Realize,Ultrafilter.eventually_imp,ip,iq]
  | @all n p ih =>
    have h : ∀ x : ∀ i, A i,
        Realize (mem E) p (extend (point x) (fun j => point (a j))) ↔
        ∀ᶠ i in U, Realize (E i) p (extend (x i) (fun j => a j i)) := by
      intro x
      have hh := ih (extend x a)
      rw [map_extend] at hh
      have eq : ∀ i, (fun j => extend x a j i) = extend (x i) (fun j => a j i) :=
        fun i => map_extend (fun f : ∀ k, A k => f i) x a
      simp only [eq] at hh
      exact hh
    constructor
    · intro hall
      by_contra hbad
      have hnot := Ultrafilter.eventually_not.mpr hbad
      let P := fun i (x : A i) => Realize (E i) p (extend x (fun j => a j i))
      have pick : ∀ i, ∃ x, (¬ ∀ y, P i y) → ¬ P i x := by
        intro i
        by_cases hi : ∀ y, P i y
        · exact ⟨Classical.arbitrary _,fun he => (he hi).elim⟩
        obtain ⟨x,hx⟩ := not_forall.mp hi
        exact ⟨x,fun _ => hx⟩
      choose x hx using pick
      obtain ⟨i,hi,hi'⟩ := (hnot.and ((h x).mp (hall (point x)))).exists
      exact hx i hi hi'
    · intro hall z
      induction z using Quotient.inductionOn with
      | _ x => exact (h x).mpr (hall.mono (fun i hi => hi (x i)))

def Same {M : Type u} (D : M → M → Prop) {n : ℕ} (a b : Fin n → M) : Prop :=
  ∀ φ : Formula n, Realize D φ a ↔ Realize D φ b

theorem diagonal {P : ℕ → (i : ℕ) → A i → Prop}
    (h : ∀ n, ∀ᶠ i in U, ∃ y, ∀ k < n, P k i y) :
    ∃ y : ∀ i, A i, ∀ k, ∀ᶠ i in U, P k i (y i) := by
  classical
  let good := fun i n => ∃ y, ∀ k < n, P k i y
  let bound := fun i => Nat.findGreatest (good i) i
  have hg : ∀ i, good i (bound i) := fun i =>
    Nat.findGreatest_spec (Nat.zero_le i) (show good i 0 from
      ⟨Classical.arbitrary _,fun k hk => (Nat.not_lt_zero k hk).elim⟩)
  unfold good at hg
  choose y hy using hg
  refine ⟨y,fun k => ?_⟩
  have hlarge : ∀ᶠ i in U, k+1 ≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  exact (hlarge.and (h (k+1))).mono fun i hi =>
    hy i k (Nat.le_findGreatest (P := good i) hi.1 hi.2)

def conj {n : ℕ} (φ : ℕ → Formula n) : ℕ → Formula n
  | 0 => .implies .falsum .falsum
  | k+1 => (conj φ k).and (φ k)

theorem conj_spec {M : Type u} (D : M → M → Prop) {n : ℕ}
    (φ : ℕ → Formula n) (a : Fin n → M) (m : ℕ) :
    Realize D (conj φ m) a ↔ ∀ k < m, Realize D (φ k) a := by
  induction m with
  | zero => simp [conj,Realize]
  | succ m ih => rw [conj,realize_and,ih,Nat.forall_lt_succ_right]

theorem extend_same {n : ℕ} {a b : Fin n → Space A} (hs : Same (mem E) a b)
    (x : Space A) : ∃ y, Same (mem E) (extend x a) (extend y b) := by
  classical
  letI : Nonempty (Formula (n+1)) := ⟨.falsum⟩
  obtain ⟨enum,he⟩ := exists_surjective_nat (Formula (n+1))
  let φ := fun k => if Realize (mem E) (enum k) (extend x a) then enum k else (enum k).neg
  have hφ : ∀ k, Realize (mem E) (φ k) (extend x a) := by
    intro k
    unfold φ
    split
    · assumption
    · exact (realize_neg _ _).mpr (by assumption)
  let c := fun j => Quotient.out (b j)
  have hc : (fun j => point (c j)) = b := funext fun j => Quotient.out_eq _
  let P := fun k i (y : A i) => Realize (E i) (φ k) (extend y (fun j => c j i))
  have h : ∀ m, ∀ᶠ i in U, ∃ y, ∀ k < m, P k i y := by
    intro m
    have hb := (hs (conj φ m).exists_).mp ((realize_exists _ _).mpr
      ⟨x,(conj_spec _ _ _ _).mpr (fun k _ => hφ k)⟩)
    rw [← hc] at hb
    have ht := (los E _ c).mp hb
    simp only [realize_exists,conj_spec] at ht
    exact ht
  obtain ⟨y,hy⟩ := diagonal h
  have hy' : ∀ k, Realize (mem E) (φ k) (extend (point y) b) := by
    intro k
    have heq : ∀ i, (fun j => extend y c j i) = extend (y i) (fun j => c j i) :=
      fun i => map_extend (fun f : ∀ m, A m => f i) y c
    have ht := los E (φ k) (extend y c)
    rw [map_extend,hc] at ht
    simp only [heq] at ht
    exact ht.mpr (hy k)
  refine ⟨point y,?_⟩
  intro ψ
  obtain ⟨k,rfl⟩ := he ψ
  have hh := hy' k
  unfold φ at hh
  split at hh
  · exact iff_of_true (by assumption) hh
  · exact iff_of_false (by assumption) ((realize_neg _ _).mp hh)

end Boffa.MembershipUltraproduct
