import Boffa.HenkinExtension

namespace Boffa.RelationalLogic

open MembershipLanguage (extend)
universe u
variable {R : Type u} {H : Theory R}

theorem imp_of_provable {p q : Sentence R} (h : Provable H q) : Provable H (.imp p q) :=
  Provable.deduction (h.mono (Set.subset_insert _ _))

theorem provable_of_false {p : Sentence R} (h : Provable H .falsum) : Provable H p :=
  Provable.raa (h.mono (Set.subset_insert _ _))

theorem provable_imp (hd : Decides H) (p q : Sentence R) :
    Provable H (.imp p q) ↔ (Provable H p → Provable H q) := by
  refine ⟨Provable.impE,fun h => ?_⟩
  rcases hd p with hp|hn
  · exact imp_of_provable (h (Provable.of_mem hp))
  · apply Provable.deduction
    exact provable_of_false ((Provable.of_mem (Set.mem_insert p H)).contradiction
      ((Provable.of_mem hn).mono (Set.subset_insert _ _)))

theorem provable_all (hs : Consistent H) (hw : Witnessed H) (p : Formula R 1) :
    Provable H p.all ↔ ∀ i, Provable H (inst p (.inl i)) := by
  refine ⟨fun h i => Provable.allE p i h,fun h => ?_⟩
  rcases hw p with hp|⟨i,hi⟩
  · exact Provable.of_mem hp
  · exact (hs ((h i).contradiction (Provable.of_mem hi))).elim

theorem eq_symm {i j : ℕ} (h : Provable H (constantEq i j)) :
    Provable H (constantEq j i) :=
  Provable.eqE (.eq (.inr 0) (.inl i)) h (Provable.eqI i)

theorem eq_trans {i j k : ℕ} (h : Provable H (constantEq i j)) (h' : Provable H (constantEq j k)) :
    Provable H (constantEq i k) :=
  Provable.eqE (.eq (.inl i) (.inr 0)) h' h

def parameterSetoid (H : Theory R) : Setoid ℕ where
  r i j := Provable H (constantEq i j)
  iseqv := ⟨Provable.eqI,eq_symm,eq_trans⟩

abbrev Model (H : Theory R) := Quotient (parameterSetoid H)

def denotation (H : Theory R) (i : ℕ) : Model H := Quotient.mk _ i

theorem denotation_surjective (H : Theory R) : Function.Surjective (denotation H) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ i => exact ⟨i,rfl⟩

def modelRelation (H : Theory R) (r : R) (x y : Model H) : Prop :=
  Quotient.liftOn₂ x y (fun i j => Provable H (.rel r (.inl i) (.inl j)))
    (by
      intro i j i' j' hi hj
      have move {i j i' j'} (hi : Provable H (constantEq i i'))
          (hj : Provable H (constantEq j j')) (hh : Provable H (.rel r (.inl i) (.inl j))) :
          Provable H (.rel r (.inl i') (.inl j')) :=
        Provable.eqE (.rel r (.inl i') (.inr 0)) hj
          (Provable.eqE (.rel r (.inr 0) (.inl j)) hi hh)
      exact propext ⟨move hi hj,move (eq_symm hi) (eq_symm hj)⟩)

def ground {n} (p : Formula R n) (a : Fin n → ℕ) : Sentence R :=
  substitute (fun i => .inl (a i)) p

theorem substTerm_comp {n m l} (f : Fin n → Term m) (g : Fin m → Term l) (t : Term n) :
    substTerm g (substTerm f t) = substTerm (fun i => substTerm g (f i)) t := by
  cases t <;> rfl

theorem lift_comp {n m l} (f : Fin n → Term m) (g : Fin m → Term l) :
    (fun i => substTerm (lift g) (lift f i)) = lift (fun i => substTerm g (f i)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  show substTerm (lift g) (raise (f j)) = raise (substTerm g (f j))
  cases f j <;> rfl

theorem substitute_comp {n m l} (f : Fin n → Term m) (g : Fin m → Term l) (p : Formula R n) :
    substitute g (substitute f p) = substitute (fun i => substTerm g (f i)) p := by
  induction p generalizing m l with
  | falsum => rfl
  | eq s t | rel r s t => simp only [substitute,substTerm_comp]
  | imp p q ihp ihq => simp only [substitute,ihp,ihq]
  | all p ih => simp only [substitute,ih,lift_comp]

theorem ground_all {n} (p : Formula R (n+1)) (a : Fin n → ℕ) (k : ℕ) :
    inst (substitute (lift (fun i => (.inl (a i) : Term 0))) p) (.inl k) =
      ground p (extend k a) := by
  rw [inst,substitute_comp,ground]
  have e :
      (fun i => substTerm (Fin.cases (.inl k) Sum.inr) (lift (fun j => (.inl (a j) : Term 0)) i))
        = (fun i => (.inl (extend k a i) : Term 0)) := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  rw [e]

theorem ground_sentence (p : Sentence R) : ground p Fin.elim0 = p := by
  have idSubst : ∀ {n} (p : Formula R n), substitute Sum.inr p = p := by
    intro n p
    induction p with
    | falsum => rfl
    | eq s t | rel r s t =>
      have h {l} (t : Term l) : substTerm Sum.inr t = t := by cases t <;> rfl
      simp only [substitute,h]
    | imp p q ihp ihq => simp only [substitute,ihp,ihq]
    | @all l p ih =>
      have h : lift (n := l) (m := l) Sum.inr = Sum.inr (α := ℕ) := by
        funext i
        exact Fin.cases rfl (fun j => rfl) i
      simp only [substitute,h,ih]
  unfold ground
  rw [show (fun i : Fin 0 => (.inl (Fin.elim0 i) : Term 0)) = Sum.inr from
      funext (fun i => Fin.elim0 i)]
  exact idSubst p

theorem truth (hs : Consistent H) (hd : Decides H) (hw : Witnessed H) {n}
    (p : Formula R n) (a : Fin n → ℕ) :
    Realize (modelRelation H) (denotation H) p (fun i => denotation H (a i)) ↔
      Provable H (ground p a) := by
  induction p with
  | falsum => exact iff_of_false id hs
  | eq s t =>
    have ht (b : Term _) : ∃ i, substTerm (fun j => (.inl (a j) : Term 0)) b = .inl i ∧
        termValue (denotation H) (fun j => denotation H (a j)) b = denotation H i := by
      cases b <;> exact ⟨_,rfl,rfl⟩
    obtain ⟨i,hi,hi'⟩ := ht s
    obtain ⟨j,hj,hj'⟩ := ht t
    simp only [Realize,ground,substitute,hi,hj,hi',hj']
    change denotation H i = denotation H j ↔ Provable H (constantEq i j)
    change Quotient.mk (parameterSetoid H) i = Quotient.mk (parameterSetoid H) j ↔
      (parameterSetoid H).r i j
    exact ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
  | rel r s t => cases s <;> cases t <;> rfl
  | imp p q ihp ihq =>
    exact (imp_congr (ihp a) (ihq a)).trans (provable_imp hd _ _).symm
  | all p ih =>
    have h (i : ℕ) : Realize (modelRelation H) (denotation H) p
        (extend (denotation H i) (fun j => denotation H (a j))) ↔
        Provable H (inst (substitute (lift (fun j => (.inl (a j) : Term 0))) p) (.inl i)) := by
      rw [ground_all,← MembershipLanguage.map_extend]
      exact ih (extend i a)
    change (∀ x, Realize (modelRelation H) (denotation H) p
      (extend x (fun j => denotation H (a j)))) ↔
        Provable H (.all (substitute (lift (fun j => (.inl (a j) : Term 0))) p))
    rw [provable_all hs hw]
    constructor
    · exact fun hall i => (h i).mp (hall _)
    · intro hp x
      obtain ⟨i,rfl⟩ := denotation_surjective H x
      exact (h i).mpr (hp i)

/-- Countable Henkin completeness for theories given in the relation language
without auxiliary constant symbols. -/
theorem countable_model [Countable R] {T : Theory R}
    (htFree : ∀ q ∈ T, constants q = ∅) (htCon : Consistent T) :
    ∃ (M : Type) (_ : Countable M) (D : R → M → M → Prop) (c : ℕ → M),
      ∀ p ∈ T, Holds D c p := by
  obtain ⟨H,hsub,hs,hd,hw⟩ := henkin_extension htFree htCon
  refine ⟨Model H,inferInstance,modelRelation H,denotation H,?_⟩
  intro p hp
  have eq : (fun i : Fin 0 => denotation H (Fin.elim0 i)) = Fin.elim0 :=
    funext (fun i => Fin.elim0 i)
  have h := truth hs hd hw p Fin.elim0
  rw [eq,ground_sentence] at h
  exact h.mpr (Provable.of_mem (hsub hp))

end Boffa.RelationalLogic
