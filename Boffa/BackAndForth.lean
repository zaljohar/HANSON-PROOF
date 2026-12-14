import Boffa.MembershipUltraproduct
import Boffa.GeneralFilters

namespace Boffa.BackAndForth
open MembershipLanguage MembershipUltraproduct
universe u
variable {N : Type u} {D : N → N → Prop}

def Rich (D : N → N → Prop) : Prop :=
  ∀ {n : ℕ} {a b : Fin n → N}, Same D a b → ∀ x, ∃ y, Same D (extend x a) (extend y b)

structure State (D : N → N → Prop) where
  n : ℕ
  row : Bool → Fin n → N
  good : Same D (row false) (row true)

namespace State
variable [Inhabited N]

def get (p : State D) (s : Bool) (i : ℕ) : N :=
  if h : i < p.n then p.row s ⟨p.n-1-i,by omega⟩ else default

instance : Preorder (State D) where
  le q p := p.n ≤ q.n ∧ ∀ s i, i < p.n → q.get s i = p.get s i
  le_refl _ := ⟨le_rfl,fun _ _ _ => rfl⟩
  le_trans _ _ _ h k := ⟨Nat.le_trans k.1 h.1,fun s i hi =>
    (h.2 s i (Nat.lt_of_lt_of_le hi k.1)).trans (k.2 s i hi)⟩

theorem add (h : Rich D) (p : State D) (s : Bool) (x : N) :
    ∃ q ≤ p, p.n < q.n ∧ q.get s p.n = x := by
  have ex : ∃ f : Bool → N, f s = x ∧
      Same D (extend (f false) (p.row false)) (extend (f true) (p.row true)) := by
    cases s with
    | false =>
      obtain ⟨y,hy⟩ := h p.good x
      exact ⟨fun b => if b then y else x,rfl,hy⟩
    | true =>
      obtain ⟨y,hy⟩ := h (a := p.row true) (b := p.row false) (fun φ => (p.good φ).symm) x
      exact ⟨fun b => if b then x else y,rfl,fun φ => (hy φ).symm⟩
  obtain ⟨f,hf,he⟩ := ex
  let q : State D := ⟨p.n+1,fun b => extend (f b) (p.row b),he⟩
  refine ⟨q,⟨Nat.le_succ _,?_⟩,Nat.lt_succ_self _,?_⟩
  · intro b i hi
    simp only [get,q,dif_pos hi,dif_pos (Nat.lt_succ_of_lt hi)]
    have eq : (⟨p.n+1-1-i,by omega⟩ : Fin (p.n+1)) =
        (⟨p.n-1-i,by omega⟩ : Fin p.n).succ := Fin.ext (by simp; omega)
    rw [eq]
    simp [extend]
  · simp [q,get,extend,hf]

theorem long (h : Rich D) (p : State D) (i : ℕ) : ∃ q ≤ p, i < q.n := by
  induction i with
  | zero =>
    obtain ⟨q,hq,hn,_⟩ := add h p false default
    exact ⟨q,hq,Nat.lt_of_le_of_lt (Nat.zero_le _) hn⟩
  | succ i ih =>
    obtain ⟨q,hq,hn⟩ := ih
    obtain ⟨r,hr,hm,_⟩ := add h q false default
    exact ⟨r,le_trans hr hq,Nat.lt_of_le_of_lt hn hm⟩

theorem covers (h : Rich D) (p : State D) {n} (a : Fin n → ℕ) :
    ∃ q ≤ p, ∀ i, a i < q.n := by
  induction n with
  | zero => exact ⟨p,le_rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q,hq,ha⟩ := ih (fun i => a i.succ)
    obtain ⟨r,hr,hr'⟩ := long h q (a 0)
    exact ⟨r,le_trans hr hq,Fin.cases hr' (fun i => Nat.lt_of_lt_of_le (ha i) hr.1)⟩

end State

def Closed (D : N → N → Prop) (l : ℕ → N) : Prop :=
  ∀ {n} (φ : Formula (n+1)) (a : Fin n → ℕ),
    (∃ x, ¬ Realize D φ (extend x (fun j => l (a j)))) →
    ∃ i, ¬ Realize D φ (extend (l i) (fun j => l (a j)))

open State
variable {M : Type u} [Countable M] [Inhabited N]

theorem streams (h : Rich D) (e : M → N) (p : State D) :
    ∃ l r : ℕ → N, Closed D l ∧ (∀ x, ∃ i, l i = e x) ∧
      Set.range l = Set.range r ∧ (∀ i < p.n, l i = p.get false i) ∧ (∀ i < p.n, r i = p.get true i) ∧
      ∀ {n} (a : Fin n → ℕ), Same D (fun j => l (a j)) (fun j => r (a j)) := by
  classical
  let T := M ⊕ (Bool × ℕ) ⊕ UniversalInstance ℕ
  let req : T → State D → Prop
    | .inl x, q => ∃ i < q.n, q.get false i = e x
    | .inr (.inl (s,i)), q => i < q.n ∧ ∃ j < q.n, q.get (!s) j = q.get s i
    | .inr (.inr ⟨_,φ,a⟩), q => (∀ i, a i < q.n) ∧
        ((∃ x, ¬ Realize D φ (extend x (fun j => q.get false (a j)))) →
        ∃ i < q.n, ¬ Realize D φ (extend (q.get false i) (fun j => q.get false (a j))))
  have dense : ∀ t, ForcingSemantics.Dense (req t) := by
    rintro (x|⟨s,i⟩|⟨n,φ,a⟩) q
    · obtain ⟨r,hr,hn,he⟩ := add h q false (e x)
      exact ⟨r,hr,q.n,hn,he⟩
    · obtain ⟨r,hr,hi⟩ := long h q i
      obtain ⟨v,hv,hn,he⟩ := add h r (!s) (r.get s i)
      exact ⟨v,le_trans hv hr,Nat.lt_of_lt_of_le hi hv.1,r.n,hn,he.trans (hv.2 s i hi).symm⟩
    · obtain ⟨r,hr,ha⟩ := covers h q a
      by_cases hb : ∃ x, ¬ Realize D φ (extend x (fun j => r.get false (a j)))
      · obtain ⟨x,hx⟩ := hb
        obtain ⟨v,hv,hn,he⟩ := add h r false x
        refine ⟨v,le_trans hv hr,fun i => Nat.lt_of_lt_of_le (ha i) hv.1,fun _ => ⟨r.n,hn,?_⟩⟩
        rw [he,show (fun j => v.get false (a j)) = _ from funext (fun j => hv.2 false _ (ha j))]
        exact hx
      · exact ⟨r,hr,ha,fun hh => (hb hh).elim⟩
  obtain ⟨G,hG,hpG,meet⟩ := GeneralFilters.exists_filter_meeting p req dense
  have big : ∀ i : ℕ, ∃ q ∈ G, i < q.n := by
    intro i
    obtain ⟨q,hq,hi,_⟩ := meet (.inr (.inl (false,i)))
    exact ⟨q,hq,hi⟩
  choose Q hQ hi using big
  let f := fun s i => (Q i).get s i
  have eq : ∀ q ∈ G, ∀ s i, i < q.n → f s i = q.get s i := by
    intro q hq s i hh
    obtain ⟨v,_,hv,hw⟩ := hG.directed _ (hQ i) q hq
    exact (hv.2 s i (hi i)).symm.trans (hw.2 s i hh)
  have cross : ∀ s i, ∃ j, f (!s) j = f s i := by
    intro s i
    obtain ⟨q,hq,h1,j,h2,h3⟩ := meet (.inr (.inl (s,i)))
    exact ⟨j,(eq q hq _ _ h2).trans (h3.trans (eq q hq _ _ h1).symm)⟩
  refine ⟨f false,f true,?_,?_,?_,eq p hpG false,eq p hpG true,?_⟩
  · intro n φ a
    obtain ⟨q,hq,ha,hw⟩ := meet (.inr (.inr ⟨n,φ,a⟩))
    rw [show (fun j => f false (a j)) = _ from funext (fun j => eq q hq false _ (ha j))]
    intro hb
    obtain ⟨i,h1,h2⟩ := hw hb
    exact ⟨i,by rw [eq q hq false i h1]; exact h2⟩
  · intro x
    obtain ⟨q,hq,i,h1,h2⟩ := meet (.inl x)
    exact ⟨i,(eq q hq _ _ h1).trans h2⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩; exact cross false i
    · rintro ⟨i,rfl⟩; exact cross true i
  · intro n a φ
    obtain ⟨q,hq,ha,_⟩ := meet (.inr (.inr ⟨n,.falsum,a⟩))
    let b : Fin n → Fin q.n := fun j => ⟨q.n-1-a j,by have := ha j; omega⟩
    have he : ∀ s, (fun j => f s (a j)) = fun j => q.row s (b j) := by
      intro s
      funext j
      rw [eq q hq s _ (ha j),State.get,dif_pos (ha j)]
    rw [he,he,← realize_rename D φ b,← realize_rename D φ b]
    exact q.good _
end Boffa.BackAndForth
