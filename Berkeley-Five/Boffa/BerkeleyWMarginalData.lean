import Boffa.BerkeleyWForceData
import Boffa.BerkeleyTensor
import Boffa.InternalFiniteSets

/-! Ground diagrams represented by finite linear orders and vector restrictions. -/
namespace Berkeley.WMarginal

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalFreeUltrafilter InternalFunctionUpdates
  InternalFunctionRestrictions InternalRelationOperations InternalHistoryInvariant
  InternalFiniteSets InternalWellOrders InternalInfiniteCardinals Tensor

universe u
variable {M : Type u} {E : M → M → Prop}

structure Properties (hz : ZFModel E) (κ : M) (d : WForce.Diagram hz) : Prop where
  vector : ∀ a, E a d.O → ∀ x, E x (d.K a) ↔ IsFunction E x (d.Dom a) κ
  distinct : ∀ a, E a d.O → ∀ i j, E i (d.Dom a) → E j (d.Dom a) → i ≠ j →
    ∀ X, E X (d.U a) → ∃ x, E x X ∧ ∀ y, Rel E x i y → ¬ Rel E x j y
  proj : ∀ a b, E a d.O → E b d.O → d.sub a b → ∀ x y,
    Rel E (d.f a b) x y ↔ E x (d.K a) ∧ y = restrict hz x (d.Dom b)

def Extends (E : M → M → Prop) (a r b s : M) : Prop :=
  Subset E b a ∧ ∀ i j, E i b → E j b → (Rel E r i j ↔ Rel E s i j)

def Small (hz : ZFModel E) (J a : M) : Prop :=
  Enumerated E (omega hz) a ∧ Subset E a J

def Valid (hz : ZFModel E) (J a r : M) : Prop :=
  Small hz J a ∧ (∃ i, E i a) ∧ IsRelation E r a a ∧ IsWellOrder E r a

/-- An order embedding from (b,s) to (a,r). Only the indicated part of f is used. -/
def Embedding (E : M → M → Prop) (a r b s f : M) : Prop :=
  (∀ i, E i b → ∃ j, E j a ∧ Rel E f i j) ∧
  (∀ i j u v, E i b → E j b → E u a → E v a → Rel E f i u → Rel E f j v →
    ((i = j ↔ u = v) ∧ (Rel E s i j ↔ Rel E r u v)))

def Matches (E : M → M → Prop) (a b f x y : M) : Prop :=
  ∀ i j z, E i b → E j a → Rel E f i j → Rel E x j z → Rel E y i z

structure Orders (hz : ZFModel E) (J : M) (d : WForce.Diagram hz) : Prop where
  code : ∀ p, E p d.O ↔ ∃ a r, p = orderedPair hz a r ∧ Valid hz J a r
  dom : ∀ a r, Valid hz J a r → d.Dom (orderedPair hz a r) = a
  sub : ∀ a r b s, Valid hz J a r → Valid hz J b s →
    (d.sub (orderedPair hz a r) (orderedPair hz b s) ↔ Extends E a r b s)

  marginal : ∀ a r b s f, Valid hz J a r → Valid hz J b s → Embedding E a r b s f →
    ∀ X Y, Subset E X (d.K (orderedPair hz a r)) → Subset E Y (d.K (orderedPair hz b s)) →
    (∀ x y, E x (d.K (orderedPair hz a r)) → E y (d.K (orderedPair hz b s)) →
      Matches E a b f x y → (E x X ↔ E y Y)) →
    (E X (d.U (orderedPair hz a r)) ↔ E Y (d.U (orderedPair hz b s)))

end Berkeley.WMarginal
