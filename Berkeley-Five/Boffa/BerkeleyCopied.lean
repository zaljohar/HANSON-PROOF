import Boffa.BerkeleyRecovery

/-! Convert copied incidence relations into set functions in the symmetric
model. Neither the external correspondence with the ground vertices nor
the action of their permutations needs to belong to the model. -/
namespace Berkeley
open Boffa MembershipLanguage InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalSets
variable {M : Type} {E : M → M → Prop}

def sectionFormula : Formula 4 :=
  .all (.iff (.member 0 2) (.and (.member 0 3) (relAt 4 1 0)))

theorem section_spec (x Z A r : M) :
    Realize E sectionFormula (extend x (extend Z (params2 A r))) ↔
      ∀ y, E y Z ↔ E y A ∧ Rel E r x y := by
  simp only [sectionFormula,Realize,realize_iff,realize_and,realize_relAt]
  rfl

/-- Separation of each fiber and a second Separation on the product give
the whole section function. Nothing requires choice of representatives. -/
theorem sections (hz : ZFModel E) (A B r : M) :
    ∃ f, IsFunction E f B (power hz A) ∧
      ∀ x Z, Rel E f x Z → ∀ y, E y Z ↔ E y A ∧ Rel E r x y := by
  refine ⟨graph hz sectionFormula (params2 A r) B (power hz A),
    graph_function hz _ _ _ _ ?_ ?_,?_⟩
  · intro x Y Z _ _ _ hY hZ
    exact hz.extensionality Y Z fun y =>
      ((section_spec x Y A r).mp hY y).trans ((section_spec x Z A r).mp hZ y).symm
  · intro x _
    obtain ⟨Z,hZ⟩ := hz.separation 2 (relAt 2 1 0) (params2 x r) A
    refine ⟨Z,(mem_power hz Z A).mpr (fun y hy => ((hZ y).mp hy).1),
      (section_spec x Z A r).mpr ?_⟩
    intro y
    rw [hZ,realize_relAt]
    rfl
  · intro x Z h
    exact (section_spec x Z A r).mp ((rel_graph hz _ _ _ _ x Z).mp h).2.2

/-- It suffices to separate columns of one copied relation and represent
every subset by a column of the other. -/
theorem codes_of_relations (hz : ZFModel E) {A B r q : M}
    (sep : ∀ x y, E x B → E y B →
      (∀ a, E a A → (Rel E r x a ↔ Rel E r y a)) → x = y)
    (rep : ∀ Z, Subset E Z A → ∃ x, E x B ∧ ∀ a, E a A → (Rel E q x a ↔ E a Z)) :
    Codes E hz A B := by
  obtain ⟨u,hu,hu'⟩ := sections hz A B r
  obtain ⟨v,hv,hv'⟩ := sections hz A B q
  refine ⟨u,v,⟨hu,?_⟩,hv,?_⟩
  · intro x y Z hx hy
    refine sep x y (rel_typed hz hu.1.1 hx).1 (rel_typed hz hu.1.1 hy).1 ?_
    intro a ha
    exact ⟨fun h => ((hu' y Z hy a).mp ((hu' x Z hx a).mpr ⟨ha,h⟩)).2,
      fun h => ((hu' x Z hx a).mp ((hu' y Z hy a).mpr ⟨ha,h⟩)).2⟩
  · intro Z hZ
    have hs := (mem_power hz _ _).mp hZ
    obtain ⟨x,hx,h⟩ := rep Z hs
    obtain ⟨Y,hY⟩ := hv.2 x hx
    have e : Y = Z := by
      apply hz.extensionality
      intro a
      rw [hv' x Y hY a]
      exact ⟨fun ha => (h a ha.1).mp ha.2,fun ha => ⟨hs a ha,(h a (hs a ha)).mpr ha⟩⟩
    exact ⟨x,e ▸ hY⟩

end Berkeley
