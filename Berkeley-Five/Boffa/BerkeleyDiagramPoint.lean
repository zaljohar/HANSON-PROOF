import Boffa.CountableAutomorphism
import Boffa.BerkeleyHenkin
import Mathlib.Data.Nat.Pairing

/-! Section 1. Name every element of a countable structure, reserving
one new constant for the image of the requested point. A finite part
of its type is realized by existentially closing a single conjunction. -/
namespace Berkeley.Diagram
open Boffa MembershipLanguage MembershipUltraproduct BackAndForth

open Berkeley.Henkin

def Satisfies {M : Type} (E : M → M → Prop) (a : ℕ → M) (c : Claim) : Prop :=
  Realize E c.2.1 (a ∘ c.2.2)

variable {M : Type} [Countable M] [Nonempty M] {E : M → M → Prop} {n : ℕ}

theorem point {a b : Fin n → M} (hs : Same E a b) (x : M) :
    ∃ (K : Type) (_ : Countable K) (F : K → K → Prop) (f : M → K) (y : K),
      Embeds E F f ∧ Same F (extend (f x) (f ∘ a)) (extend y (f ∘ b)) := by
  classical
  obtain ⟨num,hnum⟩ := exists_injective_nat M
  let name := fun z => (num z).succ
  let val := fun y : M => fun k : ℕ => Nat.casesOn (motive := fun _ => M) k y (Function.invFun num)
  have read (y z : M) : val y (name z) = z := Function.leftInverse_invFun hnum _
  let old := fun {k} (φ : Formula k) (u : Fin k → M) =>
    (⟨k,φ,name ∘ u⟩ : Claim)
  let ask := fun (φ : Formula (n+1)) =>
    (⟨n+1,φ,extend 0 (name ∘ b)⟩ : Claim)
  let P : Set Claim := {c | (∃ (k : ℕ) (φ : Formula k) (u : Fin k → M), Realize E φ u ∧ c = old φ u) ∨
    ∃ φ, Realize E φ (extend x a) ∧ c = ask φ}
  have finite (t : Finset Claim) (ht : ↑t ⊆ P) :
      ∃ θ : Formula (n+1), Realize E θ (extend x a) ∧
        ∀ y, Realize E θ (extend y b) → ∀ c ∈ t, Satisfies E (val y) c := by
    induction t using Finset.induction_on with
    | empty => exact ⟨.equal 0 0,rfl,fun _ _ _ h => by simp at h⟩
    | @insert c t _ ih =>
      obtain ⟨θ,hθ,h⟩ := ih (fun _ h => ht (Finset.mem_insert_of_mem h))
      have add : ∃ φ : Formula (n+1), Realize E φ (extend x a) ∧
          ∀ y, Realize E φ (extend y b) → Satisfies E (val y) c := by
        rcases ht (Finset.mem_insert_self c t) with ⟨k,φ,u,hu,rfl⟩|⟨φ,hφ,rfl⟩
        · refine ⟨.equal 0 0,rfl,?_⟩
          intro y _
          change Realize E φ (fun i => val y (name (u i)))
          simpa only [read] using hu
        · refine ⟨φ,hφ,?_⟩
          intro y hy
          change Realize E φ (fun i => val y (extend 0 (name ∘ b) i))
          rw [map_extend]
          have he : (fun i => val y ((name ∘ b) i)) = b := funext (fun i => read y (b i))
          rw [he]
          exact hy
      obtain ⟨φ,hφ,hc⟩ := add
      refine ⟨φ.and θ,(realize_and _ _ _).mpr ⟨hφ,hθ⟩,?_⟩
      intro y hy d hd
      obtain ⟨hy₁,hy₂⟩ := (realize_and _ _ _).mp hy
      rcases Finset.mem_insert.mp hd with rfl|hd
      · exact hc y hy₁
      · exact h y hy₂ d hd
  have sat (t : Finset Claim) (ht : ↑t ⊆ P) :
      ∃ (A : Type) (F : A → A → Prop) (c : ℕ → A), ∀ d ∈ t, Satisfies F c d := by
    obtain ⟨θ,hθ,h⟩ := finite t ht
    obtain ⟨y,hy⟩ := (realize_exists θ b).mp
      ((hs θ.exists_).mp ((realize_exists θ a).mpr ⟨x,hθ⟩))
    exact ⟨M,E,val y,h y hy⟩
  obtain ⟨K,hK,F,c,hc⟩ := compact_claims P sat
  let f := c ∘ name
  have diag {k} (φ : Formula k) (u : Fin k → M) (hu : Realize E φ u) :
      Realize F φ (f ∘ u) := hc _ (Or.inl ⟨k,φ,u,hu,rfl⟩)
  have elem {k} (φ : Formula k) (u : Fin k → M) : Realize F φ (f ∘ u) ↔ Realize E φ u :=
    ⟨fun h => Classical.byContradiction (fun h' => diag φ.neg u h' h),diag φ u⟩
  have emb : Embeds E F f := by
    refine ⟨?_,fun φ u => elem φ u⟩
    intro z w h
    exact (elem (.equal (0 : Fin 2) 1) (fun i => if i.val = 0 then z else w)).mp h
  have req (φ : Formula (n+1)) (hφ : Realize E φ (extend x a)) :
      Realize F φ (extend (c 0) (f ∘ b)) := by
    have h := hc (ask φ) (Or.inr ⟨φ,hφ,rfl⟩)
    change Realize F φ (fun i => c (extend 0 (name ∘ b) i)) at h
    rw [map_extend] at h
    exact h
  refine ⟨K,hK,F,f,c 0,emb,?_⟩
  intro φ
  have he := emb.2 φ (extend x a)
  rw [map_extend] at he
  exact he.trans ⟨req φ,fun h => Classical.byContradiction fun hn => req φ.neg hn h⟩

end Berkeley.Diagram
