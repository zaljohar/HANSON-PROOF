import Boffa.BerkeleyDiagramUnion

/-! Lemma 1. The two rows enumerate the entire chain union. Agreement of
finite tuples makes the resulting correspondence an automorphism. -/
namespace Berkeley.Diagram
open Boffa MembershipLanguage MembershipUltraproduct BackAndForth
variable (S : Stage 0)

def row (b : Bool) (i : ℕ) : UnionModel S := elem S (.inr (b,i))

theorem row_onto (b : Bool) : Function.Surjective (row S b) := by
  intro x
  obtain ⟨u,rfl⟩ := Quotient.exists_rep x
  let n := start u
  obtain ⟨i,hi⟩ := (stages S n).onto ((stages S n).eval u)
  have hold : elem S (.inl (n,i)) = elem S u :=
    (equal_at S (k := n) (a := .inl (n,i)) le_rfl le_rfl).mpr hi
  let k := Nat.pair n i
  have hk : Nat.unpair k = (n,i) := Nat.unpair_pair n i
  have hnk : start (.inl (n,i)) ≤ k+1 := Nat.le_succ_of_le (Nat.left_le_pair n i)
  obtain ⟨h⟩ := link S k
  cases b
  · refine ⟨2*k+1,Eq.trans ?_ hold⟩
    apply (equal_at S (a := .inr (false,2*k+1)) (by simp only [start]; omega) hnk).mpr
    have he := h.forth
    rw [hk] at he
    exact he
  · refine ⟨2*k+2,Eq.trans ?_ hold⟩
    apply (equal_at S (a := .inr (true,2*k+2)) (by simp only [start]; omega) hnk).mpr
    have he := h.back
    rw [hk] at he
    exact he

theorem row_agree (i j : ℕ) :
    (row S false i = row S false j ↔ row S true i = row S true j) ∧
    (relation S (row S true i) (row S true j) ↔ relation S (row S false i) (row S false j)) := by
  let k := i+j
  have hi (b : Bool) : start (.inr (b,i)) ≤ k := by simp only [start,k]; omega
  have hj (b : Bool) : start (.inr (b,j)) ≤ k := by simp only [start,k]; omega
  let a := fun z : Fin 2 => if z.val = 0 then (⟨i,by unfold k; omega⟩ : Fin (2*k+1))
    else ⟨j,by unfold k; omega⟩
  have he (φ : Formula 2) :
      Realize (stages S k).E φ (fun z => (stages S k).left (a z).val) ↔
      Realize (stages S k).E φ (fun z => (stages S k).right (a z).val) := by
    have h := (stages S k).agree (φ.rename a)
    rw [realize_rename,realize_rename] at h
    exact h
  unfold row
  rw [equal_at S (hi false) (hj false),equal_at S (hi true) (hj true),
    relation_at S (hi false) (hj false),relation_at S (hi true) (hj true)]
  exact ⟨he (.equal 0 1),(he (.member 0 1)).symm⟩

theorem union_iso : ∃ j : MembershipIso (relation S) (relation S),
    ∀ i, j.toEquiv (row S false i) = row S true i := by
  classical
  choose pre hpre using row_onto S false
  let j := row S true ∘ pre
  have hj (i) : j (row S false i) = row S true i :=
    (row_agree S _ _).1.mp (hpre (row S false i))
  have bij : Function.Bijective j := by
    constructor
    · intro x y h
      exact (hpre x).symm.trans (((row_agree S _ _).1.mpr h).trans (hpre y))
    · intro y
      obtain ⟨i,rfl⟩ := row_onto S true y
      exact ⟨_,hj i⟩
  refine ⟨⟨Equiv.ofBijective j bij,?_⟩,hj⟩
  intro x y
  change relation S (j x) (j y) ↔ relation S x y
  have he := (row_agree S (pre x) (pre y)).2
  rw [hpre x,hpre y] at he
  exact he

theorem initial_embedding : ∃ f : S.M → UnionModel S, Embeds S.E (relation S) f ∧
    f (S.left 0) = row S false 0 ∧ f (S.right 0) = row S true 0 := by
  choose ix hix using S.onto
  let data := fun x => (Sum.inl (0,ix x) : Label)
  let f := elem S ∘ data
  have data0 (x : S.M) : start (data x) ≤ 0 := le_rfl
  have ev (x : S.M) : S.eval (data x) = x := hix x
  have he {n} (φ : Formula n) (a : Fin n → S.M) :
      Realize (relation S) φ (f ∘ a) ↔ Realize S.E φ a := by
    have h := union_spec S φ (data ∘ a) (fun i => data0 (a i))
    change Realize (relation S) φ (f ∘ a) ↔ Realize S.E φ (fun i => S.eval (data (a i))) at h
    simp only [ev] at h
    exact h
  refine ⟨f,⟨?_,fun φ a => he φ a⟩,?_,?_⟩
  · intro x y h
    exact (he (.equal (0 : Fin 2) 1) (fun i => if i.val = 0 then x else y)).mp h
  · exact (equal_at S (data0 _) (b := .inr (false,0)) le_rfl).mpr (ev _)
  · exact (equal_at S (data0 _) (b := .inr (true,0)) le_rfl).mpr (ev _)

theorem extension {M : Type} [Countable M] [Nonempty M] (E : M → M → Prop)
    (x y : Fin 1 → M) (ht : Same E x y) :
    ∃ (K : Type) (_ : Countable K) (F : K → K → Prop) (f : M → K)
      (j : MembershipIso F F), Embeds E F f ∧ ∀ i, j.toEquiv (f (x i)) = f (y i) := by
  obtain ⟨names,onto⟩ := exists_surjective_nat M
  have he : Same E (fun _ : Fin 1 => x 0) (fun _ => y 0) := by
    rw [show (fun _ : Fin 1 => x 0) = x from funext (fun i => congrArg x (Subsingleton.elim _ _)),
        show (fun _ : Fin 1 => y 0) = y from funext (fun i => congrArg y (Subsingleton.elim _ _))]
    exact ht
  let S : Stage 0 := ⟨M,inferInstance,E,fun p => names p.2,onto,fun _ => x 0,fun _ => y 0,he⟩
  obtain ⟨f,hf,hl,hr⟩ := initial_embedding S
  obtain ⟨j,hj⟩ := union_iso S
  refine ⟨UnionModel S,inferInstance,relation S,f,j,hf,?_⟩
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (congrArg j.toEquiv hl).trans ((hj 0).trans hr.symm)

end Berkeley.Diagram
