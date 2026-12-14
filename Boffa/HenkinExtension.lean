import Boffa.FirstOrderDerivation

namespace Boffa.RelationalLogic

universe u
variable {R : Type u}

def addContext (T : Theory R) (Γ : List (Sentence R)) : Theory R :=
  {p | p ∈ T ∨ p ∈ Γ}

theorem addContext_cons (T : Theory R) (Γ : List (Sentence R)) (p : Sentence R) :
    addContext T (p :: Γ) = insert p (addContext T Γ) := by
  ext q
  simp only [addContext,Set.mem_setOf_eq,Set.mem_insert_iff,List.mem_cons]
  exact or_left_comm

def contextConstants : List (Sentence R) → Finset ℕ
  | [] => ∅
  | p :: Γ => constants p ∪ contextConstants Γ

theorem mem_contextConstants {Γ : List (Sentence R)} {p : Sentence R} {i : ℕ}
    (hp : p ∈ Γ) (hi : i ∈ constants p) : i ∈ contextConstants Γ := by
  induction Γ with
  | nil => contradiction
  | cons q Γ ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _ (ih hp)

theorem fresh_parameter {T : Theory R} (hT : ∀ q ∈ T, constants q = ∅)
    (Γ : List (Sentence R)) (p : Formula R 1) :
    ∃ i, i ∉ constants p ∧ Fresh i (addContext T Γ) := by
  let used := constants p ∪ contextConstants Γ
  let i := (insert 0 used).max' (Finset.insert_nonempty _ _)
  have hi : i+1 ∉ used := by
    intro h
    exact Nat.not_succ_le_self i (Finset.le_max' _ _ (Finset.mem_insert_of_mem h))
  refine ⟨i+1,fun h => hi (Finset.mem_union_left _ h),?_⟩
  rintro q (hq|hq)
  · rw [hT q hq]
    simp
  · exact fun hc => hi (Finset.mem_union_right _ (mem_contextConstants hq hc))

theorem decision_extension {T : Theory R} (hT : Consistent T) (p : Sentence R) :
    ∃ q, (q = p ∨ q = p.neg) ∧ Consistent (insert q T) := by
  classical
  by_cases hp : Consistent (insert p T)
  · exact ⟨p,Or.inl rfl,hp⟩
  · refine ⟨p.neg,Or.inr rfl,fun h => ?_⟩
    exact hT ((Provable.raa h).contradiction (Provable.deduction (not_not.mp hp)))

theorem witness_extension {T : Theory R} (hT : Consistent T) (p : Formula R 1)
    (i : ℕ) (hi : i ∉ constants p) (hfree : Fresh i T) :
    ∃ q, (q = p.all ∨ ∃ j, q = (inst p (.inl j)).neg) ∧ Consistent (insert q T) := by
  classical
  by_cases hp : Consistent (insert p.all T)
  · exact ⟨p.all,Or.inl rfl,hp⟩
  · refine ⟨(inst p (.inl i)).neg,Or.inr ⟨i,rfl⟩,fun h => ?_⟩
    exact hT ((Provable.allI p i hi hfree (Provable.raa h)).contradiction
      (Provable.deduction (not_not.mp hp)))

theorem next_context {T : Theory R} (htFree : ∀ q ∈ T, constants q = ∅)
    (Γ : List (Sentence R)) (hΓ : Consistent (addContext T Γ))
    (p : Sentence R) (b : Formula R 1) :
    ∃ Δ, Γ ⊆ Δ ∧ Consistent (addContext T Δ) ∧
      (p ∈ Δ ∨ p.neg ∈ Δ) ∧ (b.all ∈ Δ ∨ ∃ i, (inst b (.inl i)).neg ∈ Δ) := by
  obtain ⟨q,hq,hq'⟩ := decision_extension hΓ p
  rw [← addContext_cons] at hq'
  obtain ⟨i,hi,hfree⟩ := fresh_parameter htFree (q :: Γ) b
  obtain ⟨w,hw,hw'⟩ := witness_extension hq' b i hi hfree
  rw [← addContext_cons] at hw'
  refine ⟨w :: q :: Γ,fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h),hw',?_,?_⟩
  · rcases hq with rfl|rfl <;> simp
  · rcases hw with rfl|⟨j,rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨j,by simp⟩

def Decides (T : Theory R) : Prop := ∀ p : Sentence R, p ∈ T ∨ p.neg ∈ T

def Witnessed (T : Theory R) : Prop :=
  ∀ p : Formula R 1, p.all ∈ T ∨ ∃ i, (inst p (.inl i)).neg ∈ T

theorem finite_subcontext_of_union {D : ℕ → Theory R} (inc : Monotone D)
    (Γ : List (Sentence R)) (hΓ : ∀ p ∈ Γ, p ∈ ⋃ n, D n) :
    ∃ n, ∀ p ∈ Γ, p ∈ D n := by
  induction Γ with
  | nil => exact ⟨0,by simp⟩
  | cons q Γ ih =>
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hΓ q (by simp))
    obtain ⟨j,hj⟩ := ih (fun p hp => hΓ p (List.mem_cons_of_mem _ hp))
    refine ⟨max i j,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact inc (Nat.le_max_left _ _) hi
    · exact inc (Nat.le_max_right _ _) (hj p hp)

theorem henkin_extension [Countable R] {T : Theory R}
    (htFree : ∀ q ∈ T, constants q = ∅) (htCon : Consistent T) :
    ∃ H : Theory R, T ⊆ H ∧ Consistent H ∧ Decides H ∧ Witnessed H := by
  classical
  letI : Nonempty (Sentence R) := ⟨.falsum⟩
  letI : Nonempty (Formula R 1) := ⟨.falsum⟩
  obtain ⟨p,hp⟩ := exists_surjective_nat (Sentence R)
  obtain ⟨b,hb⟩ := exists_surjective_nat (Formula R 1)
  let next (n : ℕ) (s : {Γ : List (Sentence R) // Consistent (addContext T Γ)}) :=
    next_context htFree s.1 s.2 (p n) (b n)
  let stage : ℕ → {Γ : List (Sentence R) // Consistent (addContext T Γ)} :=
    Nat.rec ⟨[],fun ⟨Γ,hΓ,hd⟩ => htCon ⟨Γ,fun q hq =>
      (hΓ q hq).resolve_right (List.not_mem_nil),hd⟩⟩
      (fun n s => ⟨Classical.choose (next n s),(Classical.choose_spec (next n s)).2.1⟩)
  let D : ℕ → Theory R := fun n => addContext T (stage n).1
  have inc : Monotone D := by
    apply monotone_nat_of_le_succ
    rintro n q (hq|hq)
    · exact Or.inl hq
    · exact Or.inr ((Classical.choose_spec (next n (stage n))).1 hq)
  refine ⟨⋃ n, D n,fun q hq => Set.mem_iUnion.mpr ⟨0,Or.inl hq⟩,?_,?_,?_⟩
  · rintro ⟨Γ,hΓ,h⟩
    obtain ⟨n,hn⟩ := finite_subcontext_of_union inc Γ hΓ
    exact (stage n).2 ⟨Γ,hn,h⟩
  · intro q
    obtain ⟨n,rfl⟩ := hp q
    have ht := (Classical.choose_spec (next n (stage n))).2.2.1
    exact ht.elim (fun h => Or.inl (Set.mem_iUnion.mpr ⟨n+1,Or.inr h⟩))
      (fun h => Or.inr (Set.mem_iUnion.mpr ⟨n+1,Or.inr h⟩))
  · intro q
    obtain ⟨n,rfl⟩ := hb q
    rcases (Classical.choose_spec (next n (stage n))).2.2.2 with h|⟨i,hi⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨n+1,Or.inr h⟩)
    · exact Or.inr ⟨i,Set.mem_iUnion.mpr ⟨n+1,Or.inr hi⟩⟩

end Boffa.RelationalLogic
