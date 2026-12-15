import Boffa.BerkeleyWGroup

/-! Internal predicates for the permitted permutations of coordinates and
the family of finite supports. -/
namespace Berkeley.WGroup
open Boffa MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalWellOrdering InternalFiniteSets InternalOmega
  InternalDisplacement

variable {M : Type} {E : M → M → Prop}

def overAt {k} (I J R B C g : Fin k) : Formula k :=
  let r := R.succ.succ.succ.succ
  let t := B.succ.succ.succ
  let f := g.succ.succ.succ.succ
  let edges : Formula k := .all (.all (.all (.all
    ((relAt f 3 1).implies ((relAt f 2 0).implies ((relAt r 1 0).iff (relAt r 3 2)))))))
  let colors : Formula k := .all (.all (.all
    ((relAt g.succ.succ.succ 2 1).implies ((relAt t 1 0).iff (relAt t 2 0)))))
  let lift : Formula k := .all (.all (.all (.all (.all (.all
    ((relAt C.succ.succ.succ.succ.succ.succ 5 4).implies ((orderedPairAt 5 3 2).implies
      ((orderedPairAt 4 1 0).implies (relAt f.succ.succ 3 1)))))))))
  ((bijectionAt g I I).and (edges.and colors)).and ((bijectionAt C J J).and lift)

theorem over_spec (hz : ZFModel E) {k} (I J R B C g : Fin k) (e : Fin k → M)
    (he : e J = product hz (e I) (omega hz)) :
    Realize E (overAt I J R B C g) e ↔ Over hz (e I) (e R) (e B) (e C) (e g) := by
  simp only [overAt,realize_and,realize_bijectionAt,Realize,realize_orderedPairAt,realize_relAt,
    realize_iff,he]
  rfl

def smallAt {k} (W J b : Fin k) : Formula k :=
  (Ranks.enumFormula.rename (binaryVars b W)).and (subsetFormula.rename (binaryVars b J))

theorem small_spec (hz : ZFModel E) {k} (W J b : Fin k) (e : Fin k → M) (I : M)
    (hw : e W = omega hz) (he : e J = product hz I (omega hz)) :
    Realize E (smallAt W J b) e ↔ Small hz I (e b) := by
  simp only [smallAt,realize_and,realize_rename,Ranks.enum_spec,realize_subsetFormula]
  change (Enumerated E (e W) (e b) ∧ Subset E (e b) (e J)) ↔ _
  rw [hw,he]
  rfl

end Berkeley.WGroup
