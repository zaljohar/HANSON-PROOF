import Boffa.BerkeleyDiagramStages

/-! Build the elementary union. A name denotes the same element as another
if the names coincide at every sufficiently late stage. Satisfaction is
proved by formula induction, moving a potential witness and the parameters
to a common stage. -/
namespace Berkeley.Diagram
open Boffa MembershipLanguage BackAndForth Filter

variable (S : Stage 0)

theorem persist {n k m : ℕ} (φ : Formula n) (w : Fin n → Label)
    (hw : ∀ i, start (w i) ≤ k) (hkm : k ≤ m) :
    Realize (stages S m).E φ ((stages S m).eval ∘ w) ↔
    Realize (stages S k).E φ ((stages S k).eval ∘ w) := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    obtain ⟨e⟩ := link S m
    have he : (stages S (m+1)).eval ∘ w =
        fun i => e.f (((stages S m).eval ∘ w) i) :=
      funext fun i => e.keep _ (Nat.le_trans (hw i) h)
    rw [he]
    exact (e.emb.2 φ _).trans ih

def agreeAtEnd : Setoid Label where
  r a b := ∀ᶠ k in atTop, (stages S k).eval a = (stages S k).eval b
  iseqv := ⟨fun _ => Eventually.of_forall (fun _ => rfl),
    fun h => h.mono (fun _ e => e.symm),
    fun h h' => (h.and h').mono (fun _ e => e.1.trans e.2)⟩

abbrev UnionModel := Quotient (agreeAtEnd S)

def elem (a : Label) : UnionModel S := Quotient.mk _ a

def relation (x y : UnionModel S) : Prop :=
  Quotient.liftOn₂ x y (fun a b =>
    ∀ᶠ k in atTop, (stages S k).E ((stages S k).eval a) ((stages S k).eval b)) (by
    intro a b c d h h'
    change ∀ᶠ k in atTop, (stages S k).eval a = (stages S k).eval c at h
    change ∀ᶠ k in atTop, (stages S k).eval b = (stages S k).eval d at h'
    apply propext
    exact eventually_congr ((h.and h').mono (fun _ he => by rw [he.1,he.2])))

theorem stable {n k : ℕ} (φ : Formula n) (w : Fin n → Label)
    (hw : ∀ i, start (w i) ≤ k) :
    (∀ᶠ m in atTop, Realize (stages S m).E φ ((stages S m).eval ∘ w)) ↔
    Realize (stages S k).E φ ((stages S k).eval ∘ w) := by
  constructor
  · intro h
    obtain ⟨m,hm,ht⟩ := ((eventually_ge_atTop k).and h).exists
    exact (persist S φ w hw hm).mp ht
  · intro h
    exact (eventually_ge_atTop k).mono fun _ hm => (persist S φ w hw hm).mpr h

theorem union_spec {n k : ℕ} (φ : Formula n) (w : Fin n → Label)
    (hw : ∀ i, start (w i) ≤ k) :
    Realize (relation S) φ (elem S ∘ w) ↔ Realize (stages S k).E φ ((stages S k).eval ∘ w) := by
  induction φ generalizing k with
  | falsum => rfl
  | equal i j =>
    refine Iff.trans ?_ (stable S (.equal i j) w hw)
    exact ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
  | member i j => exact stable S (.member i j) w hw
  | implies p q ip iq => exact imp_congr (ip w hw) (iq w hw)
  | @all n p ih =>
    have add {m : ℕ} (u : Label) (hu : start u ≤ m) (h : k ≤ m) :
        Realize (relation S) p (extend (elem S u) (elem S ∘ w)) ↔
        Realize (stages S m).E p (extend ((stages S m).eval u) ((stages S m).eval ∘ w)) := by
      have h' := ih (extend u w) (k := m) (Fin.cases hu (fun i => Nat.le_trans (hw i) h))
      simp only [Function.comp_def,map_extend] at h'
      exact h'
    constructor
    · intro h x
      obtain ⟨i,hi⟩ := (stages S k).onto x
      have he : (stages S k).eval (.inl (k,i)) = x := hi
      rw [← he]
      exact (add (.inl (k,i)) le_rfl le_rfl).mp (h _)
    · intro h y
      obtain ⟨u,rfl⟩ := Quotient.exists_rep y
      have hkm := Nat.le_max_left k (start u)
      have h' := (persist S p.all w hw hkm).mpr h
      exact (add u (Nat.le_max_right k (start u)) hkm).mpr (h' _)

theorem equal_at {a b : Label} {k : ℕ} (ha : start a ≤ k) (hb : start b ≤ k) :
    elem S a = elem S b ↔ (stages S k).eval a = (stages S k).eval b := by
  let w := fun i : Fin 2 => if i.val = 0 then a else b
  have hw : ∀ i, start (w i) ≤ k := fun i => by
    unfold w
    split
    · exact ha
    · exact hb
  exact union_spec S (.equal 0 1) w hw

theorem relation_at {a b : Label} {k : ℕ} (ha : start a ≤ k) (hb : start b ≤ k) :
    relation S (elem S a) (elem S b) ↔
      (stages S k).E ((stages S k).eval a) ((stages S k).eval b) := by
  let w := fun i : Fin 2 => if i.val = 0 then a else b
  have hw : ∀ i, start (w i) ≤ k := fun i => by
    unfold w
    split
    · exact ha
    · exact hb
  exact union_spec S (.member 0 1) w hw

end Berkeley.Diagram
