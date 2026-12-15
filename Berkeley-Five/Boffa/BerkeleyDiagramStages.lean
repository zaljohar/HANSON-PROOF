import Boffa.BerkeleyDiagramPoint

/-! The countable elementary chain in Lemma 1. At stage k write
(k₁,k₂) for its unpairing. Extend first the domain, then the range,
to include element k₂ of model k₁. Both requests refer to an existing
model because k₁ ≤ k. Every earlier name is retained. -/
namespace Berkeley.Diagram
open Boffa MembershipLanguage MembershipUltraproduct BackAndForth

abbrev Label := (ℕ × ℕ) ⊕ (Bool × ℕ)

def start : Label → ℕ
  | .inl p => p.1
  | .inr p => (p.2+1) / 2

structure Stage (k : ℕ) where
  M : Type
  cnt : Countable M
  E : M → M → Prop
  names : ℕ × ℕ → M
  onto : Function.Surjective (fun i => names (k,i))
  left : ℕ → M
  right : ℕ → M
  agree : Same E (fun i : Fin (2*k+1) => left i.val) (fun i => right i.val)

def Stage.eval {k} (S : Stage k) : Label → S.M
  | .inl p => S.names p
  | .inr (false,i) => S.left i
  | .inr (true,i) => S.right i

structure Link {k : ℕ} (S : Stage k) (T : Stage (k+1)) where
  f : S.M → T.M
  emb : Embeds S.E T.E f
  keep : ∀ i, start i ≤ k → T.eval i = f (S.eval i)
  forth : T.left (2*k+1) = T.names (Nat.unpair k)
  back : T.right (2*k+2) = T.names (Nat.unpair k)

private def slot (n i : ℕ) : Fin (n+2) :=
  if h : i < n then (⟨i,h⟩ : Fin n).succ.succ else if i = n then 1 else 0

private theorem slot_old {n i} (hi : i < n) :
    slot n i = (⟨i,hi⟩ : Fin n).succ.succ := by simp [slot,hi]

theorem advance {k : ℕ} (S : Stage k) : ∃ T, Nonempty (Link S T) := by
  classical
  letI : Countable S.M := S.cnt
  letI : Nonempty S.M := ⟨S.left 0⟩
  let n := 2*k+1
  let x := S.names (Nat.unpair k)
  let a := fun i : Fin n => S.left i.val
  let b := fun i : Fin n => S.right i.val
  obtain ⟨L,hL,E,f,y,hf,hy⟩ := point S.agree x
  letI : Countable L := hL
  letI : Nonempty L := ⟨y⟩
  have rev : Same E (extend y (f ∘ b)) (extend (f x) (f ∘ a)) := fun φ => (hy φ).symm
  obtain ⟨K,hK,F,g,z,hg,hz⟩ := point rev (f x)
  letI : Countable K := hK
  letI : Nonempty K := ⟨z⟩
  obtain ⟨e,he⟩ := exists_surjective_nat K
  let A := extend z (g ∘ extend (f x) (f ∘ a))
  let B := extend (g (f x)) (g ∘ extend y (f ∘ b))
  let p := fun i : Fin (n+2) => slot n i.val
  have hAB : Same F (A ∘ p) (B ∘ p) := by
    intro φ
    exact (realize_rename F φ p A).symm.trans
      ((hz (φ.rename p)).symm.trans (realize_rename F φ p B))
  let d := fun q : ℕ × ℕ => if q.1 ≤ k then g (f (S.names q)) else e q.2
  have hd : Function.Surjective (fun i => d (k+1,i)) := by
    intro v
    obtain ⟨i,rfl⟩ := he v
    exact ⟨i,by simp [d]⟩
  let T : Stage (k+1) := ⟨K,hK,F,d,hd,A ∘ slot n,B ∘ slot n,hAB⟩
  have emb : Embeds S.E F (g ∘ f) :=
    ⟨hg.1.comp hf.1,fun φ w => (hg.2 φ (f ∘ w)).trans (hf.2 φ w)⟩
  refine ⟨T,⟨g ∘ f,emb,?_,?_,?_⟩⟩
  · rintro (q|⟨s,i⟩) hi
    · change d q = _
      exact if_pos hi
    · have hi' : i < n := by change (i+1) / 2 ≤ k at hi; unfold n; omega
      cases s
      · change A (slot n i) = g (f (S.left i))
        rw [slot_old hi']
        rfl
      · change B (slot n i) = g (f (S.right i))
        rw [slot_old hi']
        rfl
  · change A (slot n n) = d (Nat.unpair k)
    rw [show slot n n = 1 by simp [slot],show d (Nat.unpair k) = g (f x) from if_pos (Nat.unpair_left_le k)]
    rfl
  · change B (slot n (n+1)) = d (Nat.unpair k)
    rw [show slot n (n+1) = 0 by simp [slot],show d (Nat.unpair k) = g (f x) from if_pos (Nat.unpair_left_le k)]
    rfl

noncomputable def stages (S : Stage 0) : (k : ℕ) → Stage k
  | 0 => S
  | k+1 => Classical.choose (advance (stages S k))

theorem link (S : Stage 0) (k : ℕ) : Nonempty (Link (stages S k) (stages S (k+1))) :=
  Classical.choose_spec (advance (stages S k))

end Berkeley.Diagram
