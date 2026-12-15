import Boffa.HenkinModel

/-! §1, countable compactness with named elements. We use the same
natural deduction calculus as the ground consistency statement. Even
constant indices carry the given names and odd ones supply the witnesses. -/
namespace Berkeley.Henkin
open Boffa RelationalLogic

abbrev Claim := Σ n, MembershipLanguage.Formula n × (Fin n → ℕ)

def sentence (c : Claim) : Sentence Unit :=
  ground (RelationalLogic.pure () c.2.1) (fun i => 2 * c.2.2 i)

theorem sentence_spec {M : Type} (D : Unit → M → M → Prop) (a : ℕ → M) (c : Claim) :
    Holds D a (sentence c) ↔
      MembershipLanguage.Realize (D ()) c.2.1 ((fun i => a (2*i)) ∘ c.2.2) := by
  unfold Holds sentence ground
  rw [realize_substitute,pure_spec]
  rfl

private theorem avoids {n m : ℕ} (φ : MembershipLanguage.Formula n)
    (f : Fin n → Term m) (k : ℕ) (h : ∀ i, k ∉ termConstants (f i)) :
    k ∉ constants (substitute f (RelationalLogic.pure () φ)) := by
  induction φ generalizing m with
  | falsum => exact Finset.notMem_empty _
  | equal i j | member i j => exact fun hh => (Finset.mem_union.mp hh).elim (h i) (h j)
  | implies p q ihp ihq =>
    exact fun hh => (Finset.mem_union.mp hh).elim (ihp f h) (ihq f h)
  | all p ih =>
    apply ih (lift f)
    intro i
    refine Fin.cases (Finset.notMem_empty _) (fun j => ?_) i
    change k ∉ termConstants (raise (f j))
    have hj := h j
    cases hf : f j <;> rw [hf] at hj <;> exact hj

def Reserved (T : Theory Unit) : Prop := ∀ q ∈ T, ∀ k : ℕ, 2*k + 1 ∉ constants q

theorem reserved (P : Set Claim) : Reserved (sentence '' P) := by
  rintro _ ⟨c,_,rfl⟩ k
  apply avoids
  intro i
  simp only [termConstants,Finset.mem_singleton]
  omega

private theorem fresh_odd {T : Theory Unit} (hT : Reserved T)
    (Γ : List (Sentence Unit)) (p : Formula Unit 1) :
    ∃ i, i ∉ constants p ∧ Fresh i (addContext T Γ) := by
  let used := constants p ∪ contextConstants Γ
  let i := (insert 0 used).max' (Finset.insert_nonempty _ _)
  have hi : 2*i+1 ∉ used := by
    intro h
    have hh : 2*i+1 ≤ i := Finset.le_max' _ _ (Finset.mem_insert_of_mem h)
    omega
  refine ⟨2*i+1,fun h => hi (Finset.mem_union_left _ h),?_⟩
  rintro q (hq|hq)
  · exact hT q hq i
  · exact fun hc => hi (Finset.mem_union_right _ (mem_contextConstants hq hc))

theorem step {T : Theory Unit} (htFree : Reserved T)
    (Γ : List (Sentence Unit)) (hΓ : Consistent (addContext T Γ))
    (p : Sentence Unit) (b : Formula Unit 1) :
    ∃ Δ, Γ ⊆ Δ ∧ Consistent (addContext T Δ) ∧
      (p ∈ Δ ∨ p.neg ∈ Δ) ∧ (b.all ∈ Δ ∨ ∃ i, (inst b (.inl i)).neg ∈ Δ) := by
  obtain ⟨q,hq,hq'⟩ := decision_extension hΓ p
  rw [← addContext_cons] at hq'
  obtain ⟨i,hi,hfree⟩ := fresh_odd htFree (q :: Γ) b
  obtain ⟨w,hw,hw'⟩ := witness_extension hq' b i hi hfree
  rw [← addContext_cons] at hw'
  refine ⟨w :: q :: Γ,fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h),hw',?_,?_⟩
  · rcases hq with rfl|rfl <;> simp
  · rcases hw with rfl|⟨j,rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨j,by simp⟩

theorem extend_reserved {T : Theory Unit}
    (htFree : Reserved T) (htCon : Consistent T) :
    ∃ H : Theory Unit, T ⊆ H ∧ Consistent H ∧ Decides H ∧ Witnessed H := by
  classical
  letI : Nonempty (Sentence Unit) := ⟨.falsum⟩
  letI : Nonempty (Formula Unit 1) := ⟨.falsum⟩
  obtain ⟨p,hp⟩ := exists_surjective_nat (Sentence Unit)
  obtain ⟨b,hb⟩ := exists_surjective_nat (Formula Unit 1)
  let next (n : ℕ) (s : {Γ : List (Sentence Unit) // Consistent (addContext T Γ)}) :=
    step htFree s.1 s.2 (p n) (b n)
  let stage : ℕ → {Γ : List (Sentence Unit) // Consistent (addContext T Γ)} :=
    Nat.rec ⟨[],fun ⟨Γ,hΓ,hd⟩ => htCon ⟨Γ,fun q hq =>
      (hΓ q hq).resolve_right (List.not_mem_nil),hd⟩⟩
      (fun n s => ⟨Classical.choose (next n s),(Classical.choose_spec (next n s)).2.1⟩)
  let D : ℕ → Theory Unit := fun n => addContext T (stage n).1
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


private theorem finite_premises {P : Set Claim} (Γ : List (Sentence Unit))
    (h : ∀ q ∈ Γ, q ∈ sentence '' P) :
    ∃ t : Finset Claim, ↑t ⊆ P ∧ ∀ q ∈ Γ, ∃ c ∈ t, sentence c = q := by
  classical
  induction Γ with
  | nil => exact ⟨∅,by simp⟩
  | cons q Γ ih =>
    obtain ⟨c,hc,he⟩ := h q (List.mem_cons_self)
    obtain ⟨t,ht,hΓ⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨insert c t,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact hc
      · exact ht h
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact ⟨c,Finset.mem_insert_self _ _,he⟩
      · obtain ⟨a,ha,he⟩ := hΓ x h
        exact ⟨a,Finset.mem_insert_of_mem ha,he⟩

/-- Finite satisfiability implies syntactic consistency because derivations
use finite lists of premises. The constants are interpreted at even indices. -/
theorem consistent_claims (P : Set Claim)
    (h : ∀ t : Finset Claim, ↑t ⊆ P →
      ∃ (M : Type) (E : M → M → Prop) (a : ℕ → M),
        ∀ c ∈ t, MembershipLanguage.Realize E c.2.1 (a ∘ c.2.2)) :
    Consistent (sentence '' P) := by
  rintro ⟨Γ,hΓ,hfalse⟩
  obtain ⟨t,ht,hq⟩ := finite_premises Γ hΓ
  obtain ⟨M,E,a,ha⟩ := h t ht
  let b : ℕ → M := fun i => a (i/2)
  have he : (fun i => b (2*i)) = a := by
    funext i
    unfold b
    congr 1
    omega
  apply hfalse.sound (fun _ => E) b
  intro q hq'
  obtain ⟨c,hc,rfl⟩ := hq q hq'
  rw [sentence_spec,he]
  exact ha c hc

/-- Countable compactness in the membership language with countably many
constant symbols. The universe is closed terms modulo provable equality. -/
theorem compact_claims (P : Set Claim)
    (h : ∀ t : Finset Claim, ↑t ⊆ P →
      ∃ (M : Type) (E : M → M → Prop) (a : ℕ → M),
        ∀ c ∈ t, MembershipLanguage.Realize E c.2.1 (a ∘ c.2.2)) :
    ∃ (M : Type) (_ : Countable M) (E : M → M → Prop) (a : ℕ → M),
      ∀ c ∈ P, MembershipLanguage.Realize E c.2.1 (a ∘ c.2.2) := by
  obtain ⟨H,hsub,hs,hd,hw⟩ := extend_reserved (reserved P) (consistent_claims P h)
  refine ⟨Model H,inferInstance,modelRelation H (),fun i => denotation H (2*i),?_⟩
  intro c hc
  apply (sentence_spec (modelRelation H) (denotation H) c).mp
  have eq : (fun i : Fin 0 => denotation H (Fin.elim0 i)) = Fin.elim0 :=
    funext (fun i => Fin.elim0 i)
  have h := truth hs hd hw (sentence c) Fin.elim0
  rw [eq,ground_sentence] at h
  exact h.mpr (Provable.of_mem (hsub ⟨c,hc,rfl⟩))

end Berkeley.Henkin
