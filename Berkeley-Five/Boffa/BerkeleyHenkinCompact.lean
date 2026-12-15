import Boffa.BerkeleyHenkin
import Boffa.ZFSentences

/-! §1. Apply Henkin compactness to ZF with two constants, the
prescribed relation, and every instance of the single-variable scheme (2). -/
namespace Berkeley
open Boffa MembershipLanguage MembershipUltraproduct ZFSentences
universe u

/-- The two designated elements agree on a prescribed finite list. -/
def FiniteAgreement (rel : Formula 2) : Prop :=
  ∀ (φ : ℕ → Formula 1) (n : ℕ), ∃ (M : Type u) (E : M → M → Prop) (a : Fin 2 → M),
    ZFModel E ∧ Realize E rel a ∧
    ∀ k < n, Realize E (φ k) (fun _ => a 0) ↔ Realize E (φ k) (fun _ => a 1)

namespace Henkin

def twoNames (p : Formula 2) : Claim := ⟨2,p,Fin.val⟩
def sentenceZF (p : Formula 0) : Claim := ⟨0,p,Fin.elim0⟩
def agreement (φ : Formula 1) : Formula 2 :=
  .iff (φ.rename (fun _ => 0)) (φ.rename (fun _ => 1))

theorem agreement_spec {M : Type} {E : M → M → Prop} (φ : Formula 1) (a : Fin 2 → M) :
    Realize E (agreement φ) a ↔ (Realize E φ (fun _ => a 0) ↔ Realize E φ (fun _ => a 1)) := by
  rw [agreement,realize_iff,realize_rename,realize_rename]

def requirement (rel : Formula 2) (φ : ℕ → Formula 1) (n : ℕ) (c : Claim) : Prop :=
  (∃ p, Theory p ∧ c = sentenceZF p) ∨ c = twoNames rel ∨
    ∃ k < n, c = twoNames (agreement (φ k))

private theorem requirement_mono {rel : Formula 2} {φ : ℕ → Formula 1} {n m : ℕ} {c : Claim}
    (hle : n ≤ m) (hc : requirement rel φ n c) : requirement rel φ m c := by
  rcases hc with h|h|⟨k,hk,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨k,lt_of_lt_of_le hk hle,h⟩)

def scheme (rel : Formula 2) (φ : ℕ → Formula 1) : Set Claim :=
  {c | ∃ n, requirement rel φ n c}

private theorem bound {rel : Formula 2} {φ : ℕ → Formula 1} (t : Finset Claim)
    (ht : ↑t ⊆ scheme rel φ) : ∃ n, ∀ c ∈ t, requirement rel φ n c := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert c t _ ih =>
    obtain ⟨m,hm⟩ := ht (Finset.mem_insert_self c t)
    obtain ⟨n,hn⟩ := ih (fun _ h => ht (Finset.mem_insert_of_mem h))
    refine ⟨max m n,?_⟩
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl|h
    · exact requirement_mono (le_max_left _ _) hm
    · exact requirement_mono (le_max_right _ _) (hn _ h)

theorem satisfiable {rel : Formula 2} (h : FiniteAgreement.{0} rel) (φ : ℕ → Formula 1)
    (t : Finset Claim) (ht : ↑t ⊆ scheme rel φ) :
    ∃ (M : Type) (E : M → M → Prop) (a : ℕ → M), ∀ c ∈ t, Realize E c.2.1 (a ∘ c.2.2) := by
  obtain ⟨n,hn⟩ := bound t ht
  obtain ⟨M,E,b,hz,hr,hb⟩ := h φ n
  let a : ℕ → M := fun i => if i = 0 then b 0 else b 1
  have ha : a ∘ (Fin.val : Fin 2 → ℕ) = b := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun k => Fin.elim0 k) j
  refine ⟨M,E,a,?_⟩
  intro c hc
  rcases hn _ hc with ⟨p,hp,rfl⟩|rfl|⟨k,hk,rfl⟩
  · change Realize E p (a ∘ Fin.elim0)
    rw [show (a ∘ Fin.elim0) = (Fin.elim0 : Fin 0 → M) from
      funext (fun i => Fin.elim0 i)]
    exact models.mp hz p hp
  · change Realize E rel (a ∘ Fin.val)
    rw [ha]
    exact hr
  · change Realize E (agreement (φ k)) (a ∘ Fin.val)
    rw [ha,agreement_spec]
    exact hb _ hk

end Henkin

open Henkin

theorem compact {rel : Formula 2} (h : FiniteAgreement.{0} rel) :
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (a : Fin 2 → M),
      ZFModel E ∧ Realize E rel a ∧
      Same E (fun _ : Fin 1 => a 0) (fun _ => a 1) := by
  letI : Nonempty (Formula 1) := ⟨.falsum⟩
  obtain ⟨φ,he⟩ := exists_surjective_nat (Formula 1)
  obtain ⟨M,hM,E,a,ha⟩ := compact_claims (scheme rel φ) (satisfiable h φ)
  refine ⟨M,hM,E,a ∘ Fin.val,models.mpr ?_,
    ha (twoNames rel) ⟨0,Or.inr (Or.inl rfl)⟩,?_⟩
  · intro p hp
    have e : (a ∘ Fin.elim0) = (Fin.elim0 : Fin 0 → M) := funext (fun i => Fin.elim0 i)
    rw [← e]
    exact ha (sentenceZF p) ⟨0,Or.inl ⟨p,hp,rfl⟩⟩
  · intro p
    obtain ⟨k,rfl⟩ := he p
    exact (agreement_spec _ _).mp (ha (twoNames (agreement (φ k)))
      ⟨k+1,Or.inr (Or.inr ⟨k,Nat.lt_succ_self _,rfl⟩)⟩)

end Berkeley
