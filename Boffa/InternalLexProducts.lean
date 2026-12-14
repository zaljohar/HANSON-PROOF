import Boffa.InternalOmegaSquared

/-! Lexicographic products of actual internal well-orders, in ZF. -/
namespace Boffa.InternalLexProducts

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas InternalWellOrders InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

def Lex (E : M → M → Prop) (r s x y : M) : Prop :=
  ∃ a b c d, IsOrderedPair E x a b ∧ IsOrderedPair E y c d ∧
    (Rel E r a c ∨ (a = c ∧ Rel E s b d))

def lexFormula : Formula 4 :=
  ((orderedPairAt 4 3 2).and ((orderedPairAt 5 1 0).and
    ((relAt 6 3 1).or ((Formula.equal 3 1).and (relAt 7 2 0))))).exists_.exists_.exists_.exists_

theorem realize_lexFormula (v : Fin 4 → M) :
    Realize E lexFormula v ↔ Lex E (v 2) (v 3) (v 0) (v 1) := by
  simp only [lexFormula,realize_exists,realize_and,realize_or,realize_orderedPairAt,realize_relAt,Realize]
  rfl

noncomputable def order (r s A B : M) : M :=
  graph hz lexFormula (params2 r s) (product hz A B) (product hz A B)

theorem order_spec (r s A B x y : M) :
    Rel E (order hz r s A B) x y ↔ E x (product hz A B) ∧ E y (product hz A B) ∧ Lex E r s x y := by
  rw [order,rel_graph hz,realize_lexFormula]
  rfl

theorem lex_pair {r s a b c d : M} :
    Lex E r s (orderedPair hz a b) (orderedPair hz c d) ↔
      Rel E r a c ∨ (a = c ∧ Rel E s b d) := by
  constructor
  · rintro ⟨a',b',c',d',hx,hy,h⟩
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp ((isOrderedPair_iff hz _ _ _).mp hx).symm
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp ((isOrderedPair_iff hz _ _ _).mp hy).symm
    exact h
  · exact fun h => ⟨a,b,c,d,(isOrderedPair_iff hz _ _ _).mpr rfl,
      (isOrderedPair_iff hz _ _ _).mpr rfl,h⟩

theorem wellOrder {r s A B : M} (hr : IsWellOrder E r A) (hs : IsWellOrder E s B) :
    IsWellOrder E (order hz r s A B) (product hz A B) := by
  let R := order hz r s A B
  have atPair {a b c d : M} (ha : E a A) (hb : E b B) (hc : E c A) (hd : E d B) :
      Rel E R (orderedPair hz a b) (orderedPair hz c d) ↔
        Rel E r a c ∨ (a = c ∧ Rel E s b d) :=
    (order_spec hz r s A B _ _).trans ⟨fun h => (lex_pair hz).mp h.2.2,fun h =>
      ⟨(mem_product hz _ _ _).mpr ⟨a,ha,b,hb,rfl⟩,
       (mem_product hz _ _ _).mpr ⟨c,hc,d,hd,rfl⟩,(lex_pair hz).mpr h⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx h
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_product hz x A B).mp hx
    exact ((atPair ha hb ha hb).mp h).elim (hr.1 a ha) (fun h => hs.1 b hb h.2)
  · intro x y z hx hy hz' hxy hyz
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_product hz x A B).mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := (mem_product hz y A B).mp hy
    obtain ⟨e,he,f,hf,rfl⟩ := (mem_product hz z A B).mp hz'
    apply (atPair ha hb he hf).mpr
    rcases (atPair ha hb hc hd).mp hxy with h | ⟨rfl,h⟩
    · rcases (atPair hc hd he hf).mp hyz with k | ⟨rfl,_⟩
      · exact Or.inl (hr.2.1 _ _ _ ha hc he h k)
      · exact Or.inl h
    · rcases (atPair ha hd he hf).mp hyz with k | ⟨rfl,k⟩
      · exact Or.inl k
      · exact Or.inr ⟨rfl,hs.2.1 _ _ _ hb hd hf h k⟩
  · intro x y hx hy
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_product hz x A B).mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := (mem_product hz y A B).mp hy
    rcases hr.2.2.1 a c ha hc with h | rfl | h
    · exact Or.inl ((atPair ha hb hc hd).mpr (Or.inl h))
    · rcases hs.2.2.1 b d hb hd with h | rfl | h
      · exact Or.inl ((atPair ha hb ha hd).mpr (Or.inr ⟨rfl,h⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((atPair ha hd ha hb).mpr (Or.inr ⟨rfl,h⟩)))
    · exact Or.inr (Or.inr ((atPair hc hd ha hb).mpr (Or.inl h)))
  · intro X hX ⟨x,hx⟩
    let first : Formula 2 := (relAt 2 1 0).exists_
    obtain ⟨C,hC⟩ := hz.separation 1 first (fun _ => X) A
    have hfirst a : E a C ↔ E a A ∧ ∃ b, Rel E X a b := by
      rw [hC,show first = (relAt 2 1 0).exists_ from rfl,realize_exists]
      simp only [realize_relAt]
      rfl
    obtain ⟨a₀,ha₀,b₀,hb₀,rfl⟩ := (mem_product hz x A B).mp (hX x hx)
    obtain ⟨a,ha,hmin⟩ := hr.2.2.2 C (fun c hc => ((hfirst c).mp hc).1)
      ⟨a₀,(hfirst _).mpr ⟨ha₀,b₀,(rel_iff_mem_orderedPair hz _ _ _).mpr hx⟩⟩
    obtain ⟨haA,b,hb⟩ := (hfirst _).mp ha
    let fiber : Formula 3 := relAt 1 2 0
    obtain ⟨D,hD⟩ := hz.separation 2 fiber (params2 X a) B
    have hfiber d : E d D ↔ E d B ∧ Rel E X a d := by
      rw [hD,show fiber = relAt 1 2 0 from rfl,realize_relAt]
      rfl
    have hXrel : IsRelation E X A B := by
      intro x hx
      obtain ⟨p,hp,q,hq,e⟩ := (mem_product hz x A B).mp (hX x hx)
      exact ⟨p,hp,q,hq,(isOrderedPair_iff hz _ _ _).mpr e⟩
    have inB d (hd : Rel E X a d) : E d B := (rel_typed hz hXrel hd).2
    obtain ⟨d,hd,hdmin⟩ := hs.2.2.2 D (fun d h => ((hfiber d).mp h).1)
      ⟨b,(hfiber _).mpr ⟨inB b hb,hb⟩⟩
    obtain ⟨hdB,hdX⟩ := (hfiber _).mp hd
    refine ⟨orderedPair hz a d,(rel_iff_mem_orderedPair hz _ _ _).mp hdX,?_⟩
    intro y hy hlt
    obtain ⟨c,hc,e,he,rfl⟩ := (mem_product hz y A B).mp (hX y hy)
    have hce := (rel_iff_mem_orderedPair hz _ _ _).mpr hy
    rcases (atPair hc he haA hdB).mp hlt with h | ⟨rfl,h⟩
    · exact hmin c ((hfirst _).mpr ⟨hc,e,hce⟩) h
    · exact hdmin e ((hfiber _).mpr ⟨he,hce⟩) h

end Boffa.InternalLexProducts
