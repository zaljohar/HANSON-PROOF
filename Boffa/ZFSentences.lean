import Boffa.UniqueEvaluation
import Boffa.InternalChoice
import Boffa.CountableAutomorphism

namespace Boffa.ZFSentences
open MembershipLanguage InternalChoice BackAndForth MembershipUltraproduct
universe u
variable {M N : Type u} {E : M → M → Prop} {F : N → N → Prop}

def close : {n : ℕ} → Formula n → Formula 0
  | 0, p => p
  | _+1, p => close (.all p)

theorem closed {n} (p : Formula n) :
    Realize E (close p) Fin.elim0 ↔ ∀ a, Realize E p a := by
  induction n with
  | zero =>
    exact ⟨fun h a => by rw [show a = Fin.elim0 from funext (fun i => Fin.elim0 i)]; exact h,
      fun h => h _⟩
  | succ n ih =>
    rw [close,ih]
    constructor
    · intro h a
      have eq : extend (a 0) (fun i => a i.succ) = a := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [← eq]
      exact h _ _
    · exact fun h a x => h (extend x a)

def sep {n} (p : Formula (n+1)) : Formula n :=
  .all (.exists_ (.all (.iff (.member 0 1) (.and (.member 0 2)
    (p.rename (extend 0 (fun i => i.succ.succ.succ)))))))

def rep {n} (p : Formula (n+2)) : Formula n :=
  .all (.implies
    (.all (.implies (.member 0 1) (.existsUnique
      (p.rename (extend 1 (extend 0 (fun i => i.succ.succ.succ)))))))
    (.exists_ (.all (.iff (.member 0 1) (.exists_ (.and (.member 0 3)
      (p.rename (extend 0 (extend 1 (fun i => i.succ.succ.succ.succ))))))))))

theorem sep_spec {n} (p : Formula (n+1)) (a : Fin n → M) :
    Realize E (sep p) a ↔ ∀ z, ∃ b, ∀ x, E x b ↔ E x z ∧ Realize E p (extend x a) := by
  simp only [sep,Realize,realize_exists,realize_iff,realize_and,realize_rename,map_extend]
  rfl

theorem rep_spec {n} (p : Formula (n+2)) (a : Fin n → M) :
    Realize E (rep p) a ↔ ∀ z, (∀ x, E x z → ∃! y, Realize E p (extend x (extend y a))) →
      ∃ b, ∀ y, E y b ↔ ∃ x, E x z ∧ Realize E p (extend x (extend y a)) := by
  simp only [rep,Realize,realize_exists,realize_existsUnique,realize_iff,realize_and,
    realize_rename,map_extend]
  rfl

def ext : Formula 0 := .all (.all (.implies (.all (.iff (.member 0 2) (.member 0 1))) (.equal 1 0)))
def empty : Formula 0 := .exists_ (.all (.neg (.member 0 1)))
def pair : Formula 0 := .all (.all (.exists_ (.all (.iff (.member 0 1) (.or (.equal 0 3) (.equal 0 2))))))
def union : Formula 0 := .all (.exists_ (.all (.iff (.member 0 1) (.exists_ (.and (.member 0 3) (.member 1 0))))))
def pow : Formula 0 := .all (.exists_ (.all (.iff (.member 0 1) (.all (.implies (.member 0 1) (.member 0 3))))))
def inf : Formula 0 := .exists_ (.exists_ (.and (.all (.neg (.member 0 1))) (.and (.member 0 1)
    (.all (.implies (.member 0 2) (.exists_ (.and
      (.all (.iff (.member 0 1) (.or (.member 0 2) (.equal 0 2)))) (.member 0 3))))))))
def reg : Formula 0 := .all (.implies (.exists_ (.member 0 1))
    (.exists_ (.and (.member 0 1) (.all (.implies (.member 0 1) (.neg (.member 0 2)))))))

def core : Formula 0 := ext.and (empty.and (pair.and (union.and (pow.and (inf.and reg)))))

theorem core_spec (E : M → M → Prop) :
    Realize E core Fin.elim0 ↔
    (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧ (∃ e, ∀ x, ¬ E x e) ∧
    (∀ a b, ∃ p, ∀ x, E x p ↔ x = a ∨ x = b) ∧
    (∀ a, ∃ b, ∀ x, E x b ↔ ∃ y, E y a ∧ E x y) ∧
    (∀ a, ∃ p, IsPowerset E a p) ∧
    (∃ i e, (∀ x, ¬ E x e) ∧ E e i ∧ ∀ x, E x i → ∃ s,
      (∀ y, E y s ↔ E y x ∨ y = x) ∧ E s i) ∧
    (∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a) := by
  simp only [core,ext,empty,pair,union,pow,inf,reg,realize_and,realize_or,realize_iff,
    realize_exists,realize_neg,Realize]
  rfl

def Theory (φ : Formula 0) : Prop :=
  φ = core ∨ (∃ (n : ℕ) (p : Formula (n+1)), φ = close (sep p)) ∨
    ∃ (n : ℕ) (p : Formula (n+2)), φ = close (rep p)

theorem models : ZFModel E ↔ ∀ φ, Theory φ → Realize E φ Fin.elim0 := by
  constructor
  · rintro h φ (rfl|⟨n,p,rfl⟩|⟨n,p,rfl⟩)
    · exact (core_spec E).mpr ⟨h.extensionality,h.empty_set,h.pairing,h.union,h.power_set,
        h.infinity,h.foundation⟩
    · exact (closed _).mpr fun a => (sep_spec p a).mpr (h.separation n p a)
    · exact (closed _).mpr fun a => (rep_spec p a).mpr (h.replacement n p a)
  · intro h
    obtain ⟨a,b,c,d,e,f,g⟩ := (core_spec E).mp (h core (Or.inl rfl))
    exact ⟨a,b,c,d,e,f,fun n p v => (sep_spec p v).mp ((closed _).mp
      (h _ (Or.inr (Or.inl ⟨n,p,rfl⟩))) v),fun n p v => (rep_spec p v).mp ((closed _).mp
      (h _ (Or.inr (Or.inr ⟨n,p,rfl⟩))) v),g⟩

theorem transfer {f : M → N} (h : Embeds E F f) (hz : ZFModel E) : ZFModel F := by
  apply models.mpr
  intro φ hφ
  have t := h.2 φ Fin.elim0
  rw [show (fun j => f (Fin.elim0 j)) = (Fin.elim0 : Fin 0 → N) from funext (fun i => Fin.elim0 i)] at t
  exact t.mpr (models.mp hz φ hφ)

end Boffa.ZFSentences
