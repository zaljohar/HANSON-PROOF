import Mathlib.Data.Set.Countable
import Boffa.BackAndForth

namespace Boffa.BackAndForth
open MembershipLanguage MembershipUltraproduct
universe u
variable {N M : Type u} {D : N → N → Prop} {l r : ℕ → N}

def restricted (D : N → N → Prop) (l : ℕ → N) (x y : Set.range l) : Prop := D x.val y.val

theorem elementary (h : Closed D l) {n} (φ : Formula n) (a : Fin n → Set.range l) :
    Realize (restricted D l) φ a ↔ Realize D φ (fun j => (a j).val) := by
  classical
  induction φ with
  | falsum => rfl
  | equal i j => exact Subtype.ext_iff
  | member i j => rfl
  | implies p q ip iq => exact imp_congr (ip _) (iq _)
  | all p ih =>
    have he (x : Set.range l) := ih (extend x a)
    simp only [map_extend] at he
    constructor
    · intro ha
      by_contra hb
      choose b hb' using fun i => (a i).property
      have eq : (fun j => l (b j)) = (fun j => (a j).val) := funext hb'
      obtain ⟨i,hi⟩ := h p b (by rw [eq]; exact not_forall.mp hb)
      rw [eq] at hi
      exact hi ((he ⟨l i,i,rfl⟩).mp (ha _))
    · exact fun ha x => (he x).mpr (ha x.val)

theorem iso (hr : Set.range l = Set.range r)
    (hs : ∀ {n} (a : Fin n → ℕ), Same D (fun j => l (a j)) (fun j => r (a j))) :
    ∃ j : MembershipIso (restricted D l) (restricted D l),
      ∀ i, (j.toEquiv ⟨l i,i,rfl⟩).val = r i := by
  classical
  let pair := fun i j : ℕ => fun k : Fin 2 => if k.val = 0 then i else j
  have he : ∀ i j, l i = l j ↔ r i = r j := fun i j => hs (pair i j) (.equal 0 1)
  have hm : ∀ i j, D (l i) (l j) ↔ D (r i) (r j) := fun i j => hs (pair i j) (.member 0 1)
  choose k hk using fun x : Set.range l => x.property
  let f : Set.range l → Set.range l := fun x => ⟨r (k x),by rw [hr]; exact ⟨_,rfl⟩⟩
  have hf : ∀ i, (f ⟨l i,i,rfl⟩).val = r i := fun i => (he _ _).mp (hk _)
  have bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext ((hk x).symm.trans (((he _ _).mpr (congrArg Subtype.val hxy)).trans (hk y)))
    · intro x
      obtain ⟨i,hi⟩ := show x.val ∈ Set.range r from hr ▸ x.property
      exact ⟨⟨l i,i,rfl⟩,Subtype.ext ((hf i).trans hi)⟩
  refine ⟨⟨Equiv.ofBijective f bij,?_⟩,hf⟩
  intro x y
  have hh := (hm (k x) (k y)).symm
  rw [hk,hk] at hh
  exact hh

def Embeds (E : M → M → Prop) (D : N → N → Prop) (f : M → N) : Prop :=
  Function.Injective f ∧ ∀ {n} (φ : Formula n) (a : Fin n → M),
    Realize D φ (fun j => f (a j)) ↔ Realize E φ a

theorem extension [Countable M] [Nonempty M] (E : M → M → Prop) {m} (x y : Fin m → M)
    (ht : Same E x y) :
    ∃ (K : Type u) (_ : Countable K) (F : K → K → Prop) (f : M → K)
      (j : MembershipIso F F), Embeds E F f ∧ ∀ i, j.toEquiv (f (x i)) = f (y i) := by
  classical
  let A : ℕ → Type u := fun _ => M
  letI : Inhabited M := Classical.inhabited_of_nonempty inferInstance
  let D := mem (A := A) (fun _ => E)
  let e : M → Space A := fun z => point (fun _ => z)
  letI : Inhabited (Space A) := ⟨e default⟩
  have el : ∀ {n} (φ : Formula n) (a : Fin n → M),
      Realize D φ (fun i => e (a i)) ↔ Realize E φ a := by
    intro n φ a
    exact (los (A := A) (fun _ => E) φ (fun i _ => a i)).trans (Filter.eventually_const (f := U.toFilter) (p := Realize E φ a))
  have hh : Same D (fun i => e (x i)) (fun i => e (y i)) :=
    fun φ => (el φ x).trans ((ht φ).trans (el φ y).symm)
  let p : State D := ⟨m,fun s i => if s then e (y i) else e (x i),hh⟩
  obtain ⟨l,r,hc,he,hr,hx,hy,hs⟩ :=
    streams (D := D) (fun h z => extend_same (A := A) (fun _ => E) h z) e p
  obtain ⟨j,hj⟩ := iso hr hs
  let f : M → Set.range l := fun z => ⟨e z,he z⟩
  have ef : ∀ {n} (φ : Formula n) (a : Fin n → M),
      Realize (restricted D l) φ (fun i => f (a i)) ↔ Realize E φ a :=
    fun φ a => (elementary hc φ (fun i => f (a i))).trans (el φ a)
  refine ⟨Set.range l,(Set.countable_range l).to_subtype,restricted D l,f,j,⟨?_,ef⟩,?_⟩
  · intro z w hz
    exact (ef (.equal (0 : Fin 2) 1) (fun i => if i.val = 0 then z else w)).mp hz
  · intro i
    let k := m-1-i.val
    have hk : k < m := by unfold k; omega
    have hi : (⟨m-1-k,by omega⟩ : Fin m) = i := Fin.ext (by simp; unfold k; omega)
    have hl : l k = e (x i) := by rw [hx k hk]; simp [State.get,p,hk,hi]
    have hu : r k = e (y i) := by rw [hy k hk]; simp [State.get,p,hk,hi]
    have eq : f (x i) = ⟨l k,k,rfl⟩ := Subtype.ext hl.symm
    rw [eq]
    exact Subtype.ext ((hj k).trans hu)

end Boffa.BackAndForth
