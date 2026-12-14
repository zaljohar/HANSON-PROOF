import Boffa.HomogeneityBase

/-!
# Completing whole-stage partial graph bijections

An increasing sequence of partial graph bijections whose domains and ranges
cover every vertex determines an actual automorphism. The union relation is
proved total, single-valued, injective, and surjective before its function is
chosen. The second construction obtains such a sequence by alternating whole
source-stage extensions with whole range-stage extensions.

The stage-extension operations are explicit hypotheses of the generic
completion theorem. `HomogeneityExtension` supplies them for the constructed
graph; no limit map or completed automorphism is assumed here. Vertex colors
may have any cardinality, since whole stages rather than individual vertices
are covered. All recursion in this file is external recursion on Lean `Nat`.
-/

namespace Boffa.StagedGraph.BoundedMatch

universe u
variable {Color : Type u} {compatible : Color → Color → Prop}
variable {A B : Finset (Vertex compatible)}

/-- One-step extension along a natural chain gives extension along its order. -/
theorem chain_extends_of_le (p : ℕ → BoundedMatch A B)
    (step : ∀ n, (p (n + 1)).Extends (p n)) {m n : ℕ} (hmn : m ≤ n) :
    (p n).Extends (p m) := by
  induction hmn with
  | refl =>
      intro x y h
      exact h
  | @step n hmn ih =>
      intro x y h
      exact step n (ih h)

/-- The union relation of a natural chain of bounded partial matches. -/
def chainRel (p : ℕ → BoundedMatch A B) (x y : Vertex compatible) : Prop :=
  ∃ n, (p n).rel x y

theorem chainRel_right_unique (p : ℕ → BoundedMatch A B)
    (step : ∀ n, (p (n + 1)).Extends (p n))
    {x y z : Vertex compatible} (hy : chainRel p x y) (hz : chainRel p x z) :
    y = z := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨n, hn⟩ := hz
  exact (p (max m n)).right_unique
    (chain_extends_of_le p step (Nat.le_max_left m n) hm)
    (chain_extends_of_le p step (Nat.le_max_right m n) hn)

theorem chainRel_left_unique (p : ℕ → BoundedMatch A B)
    (step : ∀ n, (p (n + 1)).Extends (p n))
    {x y z : Vertex compatible} (hx : chainRel p x z) (hy : chainRel p y z) :
    x = y := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  exact (p (max m n)).left_unique
    (chain_extends_of_le p step (Nat.le_max_left m n) hm)
    (chain_extends_of_le p step (Nat.le_max_right m n) hn)

theorem chainRel_color_eq (p : ℕ → BoundedMatch A B)
    {x y : Vertex compatible} (h : chainRel p x y) : color x = color y := by
  obtain ⟨n, hn⟩ := h
  exact (p n).color_eq hn

theorem chainRel_adj_iff (p : ℕ → BoundedMatch A B)
    (step : ∀ n, (p (n + 1)).Extends (p n))
    {x y x' y' : Vertex compatible}
    (h : chainRel p x y) (h' : chainRel p x' y') :
    Adj x x' ↔ Adj y y' := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  exact (p (max m n)).adj_iff
    (chain_extends_of_le p step (Nat.le_max_left m n) hm)
    (chain_extends_of_le p step (Nat.le_max_right m n) hn)

/-- An increasing chain covering both sides constructs a total automorphism
extending every relation in the chain. -/
theorem exists_automorphism_of_chain (p : ℕ → BoundedMatch A B)
    (step : ∀ n, (p (n + 1)).Extends (p n))
    (sourceCover : ∀ x : Vertex compatible, ∃ n, (p n).Dom x)
    (targetCover : ∀ y : Vertex compatible, ∃ n, (p n).Ran y) :
    ∃ g : Boffa.ColoredGraph.Automorphism
        (color (compatible := compatible)) (Adj (compatible := compatible)),
      ∀ n x y, (p n).rel x y → g x = y := by
  classical
  have total : ∀ x : Vertex compatible, ∃ y, chainRel p x y := by
    intro x
    obtain ⟨n, y, hxy⟩ := sourceCover x
    exact ⟨y, n, hxy⟩
  choose f hf using total
  have hinj : Function.Injective f := by
    intro x y hxy
    apply chainRel_left_unique p step (hf x)
    simpa [hxy] using hf y
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨n, x, hxy⟩ := targetCover y
    exact ⟨x, chainRel_right_unique p step (hf x) ⟨n, hxy⟩⟩
  let g : Boffa.ColoredGraph.Automorphism
      (color (compatible := compatible)) (Adj (compatible := compatible)) :=
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
      color_eq := fun x => (chainRel_color_eq p (hf x)).symm
      adj_iff := fun x y => (chainRel_adj_iff p step (hf x) (hf y)).symm }
  refine ⟨g, ?_⟩
  intro n x y hxy
  exact chainRel_right_unique p step (hf x) ⟨n, hxy⟩

/-- A partial match covering every stage strictly below a given bound. -/
structure Covered (A B : Finset (Vertex compatible)) (n : ℕ) where
  toMatch : BoundedMatch A B
  sourceCover : ∀ x, stage x < n → toMatch.Dom x
  targetCover : ∀ y, stage y < n → toMatch.Ran y

/-- One application of source extension followed by inverse-side source
extension covers the next complete stage on both sides. -/
theorem exists_next_covered
    (extendSource : ∀ (p : BoundedMatch A B) (n : ℕ),
      (∀ x, stage x < n → p.Dom x) →
        ∃ q : BoundedMatch A B, q.Extends p ∧ ∀ x, stage x ≤ n → q.Dom x)
    (extendReverse : ∀ (p : BoundedMatch B A) (n : ℕ),
      (∀ x, stage x < n → p.Dom x) →
        ∃ q : BoundedMatch B A, q.Extends p ∧ ∀ x, stage x ≤ n → q.Dom x)
    (n : ℕ) (p : Covered A B n) :
    ∃ q : Covered A B (n + 1), q.toMatch.Extends p.toMatch := by
  obtain ⟨forward, hforward, hsource⟩ := extendSource p.toMatch n p.sourceCover
  have hrange : ∀ y, stage y < n → forward.symm.Dom y := by
    intro y hy
    exact ran_mono hforward (p.targetCover y hy)
  obtain ⟨backward, hbackward, htarget⟩ := extendReverse forward.symm n hrange
  refine ⟨⟨backward.symm, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, hxy⟩ := hsource x (Nat.lt_succ_iff.mp hx)
    exact ⟨y, hbackward hxy⟩
  · intro y hy
    exact htarget y (Nat.lt_succ_iff.mp hy)
  · intro x y hxy
    exact hbackward (hforward hxy)

/-- Complete a bounded partial match using proven whole-stage extension
operations on each side. The approximants, their union, and the resulting
automorphism are all constructed in the proof. -/
theorem exists_automorphism_extension (p₀ : BoundedMatch A B)
    (extendSource : ∀ (p : BoundedMatch A B) (n : ℕ),
      (∀ x, stage x < n → p.Dom x) →
        ∃ q : BoundedMatch A B, q.Extends p ∧ ∀ x, stage x ≤ n → q.Dom x)
    (extendReverse : ∀ (p : BoundedMatch B A) (n : ℕ),
      (∀ x, stage x < n → p.Dom x) →
        ∃ q : BoundedMatch B A, q.Extends p ∧ ∀ x, stage x ≤ n → q.Dom x) :
    ∃ g : Boffa.ColoredGraph.Automorphism
        (color (compatible := compatible)) (Adj (compatible := compatible)),
      ∀ x y, p₀.rel x y → g x = y := by
  classical
  have nextExists := exists_next_covered extendSource extendReverse
  choose next hnext using nextExists
  let initial : Covered A B 0 :=
    ⟨p₀, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  let chain : (n : ℕ) → Covered A B n := Nat.rec initial next
  let approximants : ℕ → BoundedMatch A B := fun n => (chain n).toMatch
  have step : ∀ n, (approximants (n + 1)).Extends (approximants n) := by
    intro n
    exact hnext n (chain n)
  have sourceCover : ∀ x : Vertex compatible, ∃ n, (approximants n).Dom x := by
    intro x
    exact ⟨stage x + 1, (chain (stage x + 1)).sourceCover x (Nat.lt_succ_self _)⟩
  have targetCover : ∀ y : Vertex compatible, ∃ n, (approximants n).Ran y := by
    intro y
    exact ⟨stage y + 1, (chain (stage y + 1)).targetCover y (Nat.lt_succ_self _)⟩
  obtain ⟨g, hg⟩ := exists_automorphism_of_chain approximants step sourceCover targetCover
  refine ⟨g, ?_⟩
  intro x y hxy
  exact hg 0 x y hxy

end Boffa.StagedGraph.BoundedMatch
