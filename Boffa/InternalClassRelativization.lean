import Boffa.InternalConstructibleClass

namespace Boffa.InternalClassRelativization

open MembershipLanguage InternalFunctionFormulas
universe u
variable {M : Type u} {E : M → M → Prop}

/-- External satisfaction of standard syntax restricted to a definable class. -/
def RealizeIn (E : M → M → Prop) (C : M → Prop) :
    {n : ℕ} → Formula n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, a => a i = a j
  | _, .member i j, a => E (a i) (a j)
  | _, .implies p q, a => RealizeIn E C p a → RealizeIn E C q a
  | _, .all p, a => ∀ x, C x → RealizeIn E C p (extend x a)

def onClass (E : M → M → Prop) (C : M → Prop) (a b : Subtype C) : Prop := E a.val b.val

theorem realize_subtype (C : M → Prop) {n : ℕ}
    (p : Formula n) (a : Fin n → Subtype C) :
    Realize (onClass E C) p a ↔ RealizeIn E C p (fun i => (a i).val) := by
  induction p with
  | falsum => rfl
  | equal => exact ⟨congrArg Subtype.val,Subtype.ext⟩
  | member => rfl
  | implies p q ihp ihq => exact imp_congr (ihp _) (ihq _)
  | all p ih =>
    constructor
    · intro h x hx
      simpa only [map_extend] using (ih (extend ⟨x,hx⟩ a)).mp (h ⟨x,hx⟩)
    · intro h x
      apply (ih (extend x a)).mpr
      simpa only [map_extend] using h x.val x.property

def swapHead {n : ℕ} : Fin (n+2) → Fin (n+2) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

theorem swapHead_valuation {n : ℕ} (x A : M) (a : Fin n → M) :
    (fun i => extend x (extend A a) (swapHead i)) = extend A (extend x a) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun k => rfl) j

/-- Slot zero carries the class parameter. The guard has slots
`[class parameter, element]`. -/
def relativize (guard : Formula 2) : {n : ℕ} → Formula n → Formula (n+1)
  | _, .falsum => .falsum
  | _, .equal i j => .equal i.succ j.succ
  | _, .member i j => .member i.succ j.succ
  | _, .implies p q => .implies (relativize guard p) (relativize guard q)
  | _, .all p => .all (.implies (guard.rename (binaryVars 1 0))
    ((relativize guard p).rename swapHead))

theorem relativize_spec {C : M → M → Prop} (guard : Formula 2)
    (h : ∀ a, Realize E guard a ↔ C (a 0) (a 1)) {n : ℕ} (p : Formula n)
    (A : M) (a : Fin n → M) :
    Realize E (relativize guard p) (extend A a) ↔ RealizeIn E (C A) p a := by
  induction p with
  | falsum | equal | member => rfl
  | implies p q ihp ihq => exact imp_congr (ihp a) (ihq a)
  | all p ih =>
    change (∀ x, Realize E (guard.rename (binaryVars 1 0)) (extend x (extend A a)) →
      Realize E ((relativize guard p).rename swapHead) (extend x (extend A a))) ↔ _
    refine forall_congr' (fun x => ?_)
    rw [realize_rename,realize_rename,swapHead_valuation]
    exact imp_congr (h _) (ih (extend x a))

open InternalConstructibleClass

def hierarchyFormula {n} (p : Formula n) : Formula (n+1) :=
  relativize inHierarchyFormula p

theorem hierarchy_spec {n : ℕ} (p : Formula n) (A : M) (a : Fin n → M) :
    Realize E (hierarchyFormula p) (extend A a) ↔ RealizeIn E (InHierarchy E A) p a :=
  relativize_spec inHierarchyFormula (realize_inHierarchyFormula E) p A a

end Boffa.InternalClassRelativization
