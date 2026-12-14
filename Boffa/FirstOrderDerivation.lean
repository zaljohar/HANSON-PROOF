import Boffa.RelationalLogic
import Mathlib.Data.Finset.Max

namespace Boffa.RelationalLogic

universe u v w
variable {R : Type u} {S : Type v} {M : Type w}

def Fresh (i : ℕ) (T : Theory R) : Prop :=
  ∀ p ∈ T, i ∉ constants p

def constantEq (i j : ℕ) : Sentence R := .eq (.inl i) (.inl j)

/-- Classical natural deduction on finite contexts. Quantifier introduction
uses a fresh parameter. Equality elimination allows replacement in a formula
with one free variable. The auxiliary constants can always denote elements
in a nonempty structure. -/
inductive Derives : List (Sentence R) → Sentence R → Prop where
  | hyp {Γ p} : p ∈ Γ → Derives Γ p
  | weak {Γ Δ p} : Derives Γ p → (∀ q ∈ Γ, q ∈ Δ) → Derives Δ p
  | impI {Γ p q} : Derives (p :: Γ) q → Derives Γ (.imp p q)
  | impE {Γ p q} : Derives Γ (.imp p q) → Derives Γ p → Derives Γ q
  | raa {Γ p} : Derives (p.neg :: Γ) .falsum → Derives Γ p
  | allI {Γ} (p : Formula R 1) (i : ℕ) :
      i ∉ constants p → (∀ q ∈ Γ, i ∉ constants q) →
      Derives Γ (inst p (.inl i)) → Derives Γ p.all
  | allE {Γ} (p : Formula R 1) (i : ℕ) :
      Derives Γ p.all → Derives Γ (inst p (.inl i))
  | eqI {Γ} (i : ℕ) : Derives Γ (constantEq i i)
  | eqE {Γ i j} (p : Formula R 1) :
      Derives Γ (constantEq i j) → Derives Γ (inst p (.inl i)) →
      Derives Γ (inst p (.inl j))

theorem Derives.sound {Γ : List (Sentence R)} {p : Sentence R} (h : Derives Γ p)
    (D : R → M → M → Prop) (c : ℕ → M) (hΓ : ∀ q ∈ Γ, Holds D c q) :
    Holds D c p := by
  classical
  induction h generalizing c with
  | hyp h => exact hΓ _ h
  | weak _ h ih => exact ih c (fun q hq => hΓ q (h q hq))
  | impI _ ih =>
    intro hp
    exact ih c (by intro q hq; rcases List.mem_cons.mp hq with rfl|hq
                   · exact hp
                   · exact hΓ _ hq)
  | impE _ _ ihP ihQ => exact ihP c hΓ (ihQ c hΓ)
  | raa _ ih =>
    by_contra hp
    exact ih c (by intro q hq; rcases List.mem_cons.mp hq with rfl|hq
                   · exact hp
                   · exact hΓ _ hq)
  | @allI Δ p i hi hΓ' _ ih =>
    intro x
    let d : ℕ → M := fun k => if k = i then x else c k
    have agree : ∀ k, k ≠ i → d k = c k := fun k hk => if_neg hk
    have hdq (q : Sentence R) (hq : q ∈ Δ) : Holds D d q := by
      apply (realize_congr q _ (c := d) (d := c) ?_).mpr (hΓ q hq)
      intro k hk
      apply agree
      rintro rfl
      exact hΓ' q hq hk
    have hi' := (realize_inst p (.inl i) Fin.elim0).mp (ih d hdq)
    have hv : termValue d Fin.elim0 (.inl i) = x := by simp [termValue,d]
    rw [hv] at hi'
    apply (realize_congr p _ (c := d) (d := c) ?_).mp hi'
    intro k hk
    apply agree
    rintro rfl
    exact hi hk
  | allE p i _ ih => exact (realize_inst p _ _).mpr (ih c hΓ (c i))
  | eqI => rfl
  | eqE p _ _ ih₁ ih₂ =>
    apply (realize_inst p _ _).mpr
    have he := ih₁ c hΓ
    exact he ▸ (realize_inst p _ _).mp (ih₂ c hΓ)

theorem Derives.map {Γ : List (Sentence R)} {p : Sentence R}
    (f : R → S) (h : Derives Γ p) : Derives (Γ.map (RelationalLogic.map f)) (RelationalLogic.map f p) := by
  induction h with
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_,h,rfl⟩)
  | weak _ h ih =>
    exact ih.weak (fun q hq => by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact List.mem_map.mpr ⟨p,h p hp,rfl⟩)
  | impI _ ih => exact .impI ih
  | impE _ _ hp hq => exact .impE hp hq
  | raa _ ih => exact .raa ih
  | allI p i hi hΓ _ ih =>
    change Derives _ (Formula.all (RelationalLogic.map f p))
    apply Derives.allI _ i (by simpa only [constants_map] using hi)
    · intro q hq
      obtain ⟨q',hq',hmap⟩ := List.mem_map.mp hq
      rw [← hmap,constants_map]
      exact hΓ q' hq'
    · simpa only [inst,map_substitute] using ih
  | allE p i _ ih =>
    simpa only [inst,map_substitute] using Derives.allE (RelationalLogic.map f p) i ih
  | eqI i => exact .eqI i
  | @eqE Γ i j p _ _ he hp =>
    simpa only [inst,map_substitute] using
      Derives.eqE (RelationalLogic.map f p) he (show Derives _ (inst (RelationalLogic.map f p) (.inl i)) by
        simpa only [inst,map_substitute] using hp)

def Provable (T : Theory R) (p : Sentence R) : Prop :=
  ∃ Γ : List (Sentence R), (∀ q ∈ Γ, q ∈ T) ∧ Derives Γ p

def Consistent (T : Theory R) : Prop := ¬ Provable T .falsum

namespace Provable
variable {T T' : Theory R} {p q : Sentence R}

theorem mono (h : Provable T p) (hle : T ⊆ T') : Provable T' p := by
  obtain ⟨Γ,hΓ,h⟩ := h
  exact ⟨Γ,fun r hr => hle (hΓ r hr),h⟩

theorem of_mem (hp : p ∈ T) : Provable T p :=
  ⟨[p],by simpa using hp,.hyp (by simp)⟩

theorem impE (hpq : Provable T (.imp p q)) (hp : Provable T p) : Provable T q := by
  obtain ⟨Γ,hΓ,h⟩ := hpq
  obtain ⟨Δ,hΔ,h'⟩ := hp
  refine ⟨Γ ++ Δ,?_ ,.impE (h.weak ?_) (h'.weak ?_)⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (hΓ r) (hΔ r)
  · exact fun _ hq => List.mem_append_left _ hq
  · exact fun _ hq => List.mem_append_right _ hq

theorem deduction (h : Provable (insert p T) q) : Provable T (.imp p q) := by
  classical
  obtain ⟨Γ,hΓ,h⟩ := h
  let Δ := Γ.filter (fun q => decide (q ∈ T))
  refine ⟨Δ,?_,.impI (h.weak ?_)⟩
  · intro r hr
    exact of_decide_eq_true (List.mem_filter.mp hr).2
  · intro r hr
    rcases hΓ r hr with eq|hr'
    · exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨hr,decide_eq_true hr'⟩))

theorem raa (h : Provable (insert p.neg T) .falsum) : Provable T p := by
  obtain ⟨Γ,hΓ,h⟩ := deduction h
  refine ⟨Γ,hΓ,.raa (.impE (h.weak ?_) (.hyp (by simp)))⟩
  exact fun r hr => List.mem_cons_of_mem _ hr

theorem contradiction (h : Provable T p) (hn : Provable T p.neg) : Provable T .falsum :=
  impE hn h

theorem allI (p : Formula R 1) (i : ℕ) (hi : i ∉ constants p) (hT : Fresh i T)
    (h : Provable T (inst p (.inl i))) : Provable T p.all := by
  obtain ⟨Γ,hΓ,h⟩ := h
  exact ⟨Γ,hΓ,.allI p i hi (fun q hq => hT q (hΓ q hq)) h⟩

theorem allE (p : Formula R 1) (i : ℕ) (h : Provable T p.all) : Provable T (inst p (.inl i)) := by
  obtain ⟨Γ,hΓ,h⟩ := h
  exact ⟨Γ,hΓ,.allE p i h⟩

theorem eqI (i : ℕ) : Provable T (constantEq i i) := ⟨[],by simp,.eqI i⟩

theorem eqE {i j : ℕ} (p : Formula R 1)
    (he : Provable T (constantEq i j)) (hp : Provable T (inst p (.inl i))) :
    Provable T (inst p (.inl j)) := by
  obtain ⟨Γ,hΓ,h⟩ := he
  obtain ⟨Δ,hΔ,h'⟩ := hp
  refine ⟨Γ ++ Δ,?_,.eqE p (h.weak ?_) (h'.weak ?_)⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (hΓ r) (hΔ r)
  · exact fun _ hq => List.mem_append_left _ hq
  · exact fun _ hq => List.mem_append_right _ hq

theorem map (f : R → S) (h : Provable T p) : Provable (RelationalLogic.map f '' T) (RelationalLogic.map f p) := by
  obtain ⟨Γ,hΓ,h⟩ := h
  refine ⟨Γ.map (RelationalLogic.map f),?_,h.map f⟩
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  exact ⟨q,hΓ q hq,rfl⟩

theorem sound (h : Provable T p) (D : R → M → M → Prop) (c : ℕ → M)
    (models : ∀ q ∈ T, Holds D c q) : Holds D c p := by
  obtain ⟨Γ,hΓ,h⟩ := h
  exact h.sound D c (fun q hq => models q (hΓ q hq))

end Provable

theorem consistent_of_model {T : Theory R} (D : R → M → M → Prop) (c : ℕ → M)
    (models : ∀ p ∈ T, Holds D c p) : Consistent T :=
  fun h => h.sound D c models

end Boffa.RelationalLogic
