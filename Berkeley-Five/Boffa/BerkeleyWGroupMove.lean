import Boffa.BerkeleyWGroupMerge
import Boffa.BerkeleyWForcePoset

/-! The internal action on conditions renames a coordinate everywhere
in the order, in all vectors of the stem, and in the entire tree. -/
namespace Berkeley.WGroup
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalRelationOperations WForce WMarginal WMarginal.Orders

universe u
variable {M : Type u} {E : M → M → Prop} {hz : ZFModel E}

def Renames (E : M → M → Prop) (C X r Y s : M) : Prop :=
  (∀ i j, Rel E C i j → (E i X ↔ E j Y)) ∧
    ∀ i j k l, Rel E C i j → Rel E C k l → (Rel E r i k ↔ Rel E s j l)

def Rename (hz : ZFModel E) (C a b : M) : Prop :=
  ∃ X r Y s, a = orderedPair hz X r ∧ b = orderedPair hz Y s ∧ Renames E C X r Y s

def Row (E : M → M → Prop) (C x y : M) : Prop :=
  ∀ i j z, Rel E C i j → (Rel E x i z ↔ Rel E y j z)

def Rows (E : M → M → Prop) (C f : M) : Prop :=
  ∀ x y, Rel E f x y → Row E C x y

def Move (hz : ZFModel E) (d : Diagram hz) (C p q : M) : Prop :=
  (p = empty hz ∧ q = empty hz) ∨
  ∃ a t T b s U f, p = code hz a t T ∧ q = code hz b s U ∧ E a d.O ∧ E b d.O ∧
    Rename hz C a b ∧ Rows E C f ∧ SeqMap E f t s ∧ ImageTree E f T U

end Berkeley.WGroup
