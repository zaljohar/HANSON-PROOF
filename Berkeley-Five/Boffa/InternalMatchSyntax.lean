import Boffa.InternalStageExtension

/-! Uniform internal formulas for partial matches and coverage. These are
used as the predicates in the ground-model recursion on omega. -/
namespace Boffa.InternalStageMatching

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalVertexStage

universe u
variable {M : Type u} {E : M → M → Prop}

def injectiveAt {n} (p : Fin n) : Formula n :=
  .all (.all (.all ((relAt p.succ.succ.succ 2 0).implies
    ((relAt p.succ.succ.succ 1 0).implies (Formula.equal 2 1)))))

theorem realize_injectiveAt {n} (p : Fin n) (a : Fin n → M) :
    Realize E (injectiveAt p) a ↔ ∀ x y z, Rel E (a p) x z → Rel E (a p) y z → x = y := by
  simp only [injectiveAt,Realize,realize_relAt]
  rfl

def preservesColorsAt {n} (p : Fin n) : Formula n :=
  .all (.all (.all ((relAt p.succ.succ.succ 2 1).implies ((colorAt 2 0).iff (colorAt 1 0)))))

theorem realize_preservesColorsAt {n} (p : Fin n) (a : Fin n → M) :
    Realize E (preservesColorsAt p) a ↔
      ∀ x y b, Rel E (a p) x y → (ColorOf E x b ↔ ColorOf E y b) := by
  simp only [preservesColorsAt,Realize,realize_relAt,realize_iff,realize_colorAt]
  rfl

def preservesEdgesAt {n} (p : Fin n) : Formula n :=
  let k := p.succ.succ.succ.succ
  .all (.all (.all (.all ((relAt k 3 2).implies ((relAt k 1 0).implies
    ((adjAt 3 1).iff (adjAt 2 0)))))))

theorem realize_preservesEdgesAt {n} (p : Fin n) (a : Fin n → M) :
    Realize E (preservesEdgesAt p) a ↔
      ∀ x y u v, Rel E (a p) x y → Rel E (a p) u v → (Adj E x u ↔ Adj E y v) := by
  simp only [preservesEdgesAt,Realize,realize_relAt,realize_iff,realize_adjAt]
  rfl

def partialIsoAt {n} (p I : Fin n) : Formula n :=
  (partialFunctionAt p I I).and
    ((injectiveAt p).and ((preservesColorsAt p).and (preservesEdgesAt p)))

theorem realize_partialIsoAt {n} (p I : Fin n) (a : Fin n → M) :
    Realize E (partialIsoAt p I) a ↔ PartialIso E (a I) (a p) := by
  simp only [partialIsoAt,realize_and,realize_partialFunctionAt,realize_injectiveAt,
    realize_preservesColorsAt,realize_preservesEdgesAt]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  · exact fun h => ⟨⟨h.typed,h.functional⟩,h.injective,h.colors,h.edges⟩

def matchBoundsAt {n} (p m : Fin n) : Formula n :=
  .all (.all ((relAt p.succ.succ 1 0).implies
    ((belowAt 1 m.succ.succ).and (belowAt 0 m.succ.succ))))

theorem realize_matchBoundsAt {n} (p m : Fin n) (a : Fin n → M) :
    Realize E (matchBoundsAt p m) a ↔
      ∀ x y, Rel E (a p) x y → Below E x (a m) ∧ Below E y (a m) := by
  simp only [matchBoundsAt,Realize,realize_relAt,realize_and,realize_belowAt]
  rfl

def domainContainsAt {n} (p A : Fin n) : Formula n :=
  .all ((Formula.member 0 A.succ).implies (domAt p.succ 0))

def rangeContainsAt {n} (p B : Fin n) : Formula n :=
  .all ((Formula.member 0 B.succ).implies (ranAt p.succ 0))

theorem realize_domainContainsAt {n} (p A : Fin n) (a : Fin n → M) :
    Realize E (domainContainsAt p A) a ↔ ∀ x, E x (a A) → Dom E (a p) x := by
  simp only [domainContainsAt,Realize,realize_domAt]
  rfl

theorem realize_rangeContainsAt {n} (p B : Fin n) (a : Fin n → M) :
    Realize E (rangeContainsAt p B) a ↔ ∀ x, E x (a B) → Ran E (a p) x := by
  simp only [rangeContainsAt,Realize,realize_ranAt]
  rfl

def sourceClosedAt {n} (p A : Fin n) : Formula n :=
  .all (.all ((relAt p.succ.succ 1 0).implies
    ((Formula.member 1 A.succ.succ).neg.implies (.all
      ((parentAt 0 2).implies (domAt p.succ.succ.succ 0))))))

def targetClosedAt {n} (p B : Fin n) : Formula n :=
  .all (.all ((relAt p.succ.succ 1 0).implies
    ((Formula.member 0 B.succ.succ).neg.implies (.all
      ((parentAt 0 1).implies (ranAt p.succ.succ.succ 0))))))

theorem realize_sourceClosedAt {n} (p A : Fin n) (a : Fin n → M) :
    Realize E (sourceClosedAt p A) a ↔
      ∀ x y, Rel E (a p) x y → ¬ E x (a A) → ∀ z, ParentOf E z x → Dom E (a p) z := by
  simp only [sourceClosedAt,Realize,realize_relAt,realize_neg,realize_parentAt,realize_domAt]
  rfl

theorem realize_targetClosedAt {n} (p B : Fin n) (a : Fin n → M) :
    Realize E (targetClosedAt p B) a ↔
      ∀ x y, Rel E (a p) x y → ¬ E y (a B) → ∀ z, ParentOf E z y → Ran E (a p) z := by
  simp only [targetClosedAt,Realize,realize_relAt,realize_neg,realize_parentAt,realize_ranAt]
  rfl

def matchAt {n} (p I A B m : Fin n) : Formula n :=
  (partialIsoAt p I).and ((matchBoundsAt p m).and
    ((domainContainsAt p A).and ((rangeContainsAt p B).and
      ((sourceClosedAt p A).and (targetClosedAt p B)))))

theorem realize_matchAt {n} (p I A B m : Fin n) (a : Fin n → M) :
    Realize E (matchAt p I A B m) a ↔ BoundedMatch E (a I) (a A) (a B) (a p) (a m) := by
  simp only [matchAt,realize_and,realize_partialIsoAt,realize_matchBoundsAt,
    realize_domainContainsAt,realize_rangeContainsAt,realize_sourceClosedAt,realize_targetClosedAt]
  exact ⟨fun ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ => ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,
    fun h => ⟨h.toPartialIso,h.bounds,h.source_initial,h.target_initial,h.source_closed,h.target_closed⟩⟩

def sourceCoverAt {n} (p I i : Fin n) : Formula n :=
  .all ((Formula.member 0 I.succ).implies ((belowAt 0 i.succ).implies (domAt p.succ 0)))

def targetCoverAt {n} (p I i : Fin n) : Formula n :=
  .all ((Formula.member 0 I.succ).implies ((belowAt 0 i.succ).implies (ranAt p.succ 0)))

theorem realize_sourceCoverAt {n} (p I i : Fin n) (a : Fin n → M) :
    Realize E (sourceCoverAt p I i) a ↔ SourceCover E (a I) (a p) (a i) := by
  simp only [sourceCoverAt,Realize,realize_domAt,realize_belowAt,SourceCover]
  rfl

theorem realize_targetCoverAt {n} (p I i : Fin n) (a : Fin n → M) :
    Realize E (targetCoverAt p I i) a ↔ TargetCover E (a I) (a p) (a i) := by
  simp only [targetCoverAt,Realize,realize_ranAt,realize_belowAt,TargetCover]
  rfl

end Boffa.InternalStageMatching
