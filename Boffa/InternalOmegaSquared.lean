import Boffa.InternalOrderTypes
import Boffa.InternalOmega
import Boffa.InternalInfiniteCardinals
import Boffa.InternalCardinalProducts

/-!
# The actual internal ordinal omega squared

The ordinal is the unique order type of the actual lexicographic wellorder
on omega times omega, with the first coordinate selecting the block. Least
elements are obtained by actual definable ordinal minima. This is the usual
ordinal-product presentation, including in omega-nonstandard ground models.
-/

namespace Boffa.InternalOmegaSquared

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations InternalOrdinals InternalWellOrders InternalOrderTypes
  InternalOmega InternalUnboundedFunctions InternalCardinalProducts

universe u
variable {M : Type u} {E : M → M → Prop}

def Lex (E : M → M → Prop) (x y : M) : Prop :=
  ∃ a b c d : M, IsOrderedPair E x a b ∧ IsOrderedPair E y c d ∧
    (E a c ∨ (a = c ∧ E b d))

/-- Slots `[x,y]`; blocks are ordered by the first coordinate. -/
def lexFormula : Formula 2 :=
  ((orderedPairAt 4 3 2).and ((orderedPairAt 5 1 0).and
    ((Formula.member 3 1).or ((Formula.equal 3 1).and
      (Formula.member 2 0))))).exists_.exists_.exists_.exists_

@[simp] theorem realize_lexFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E lexFormula env ↔ Lex E (env 0) (env 1) := by
  simp only [lexFormula, realize_exists, realize_and, realize_orderedPairAt,
    realize_or, Realize, Lex]
  rfl

theorem lex_pair (hZF : ZFModel E) (a b c d : M) :
    Lex E (orderedPair hZF a b) (orderedPair hZF c d) ↔
      E a c ∨ (a = c ∧ E b d) := by
  constructor
  · rintro ⟨a', b', c', d', hx, hy, h⟩
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hZF a b a' b').mp
      ((isOrderedPair_iff hZF _ _ _).mp hx)
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hZF c d c' d').mp
      ((isOrderedPair_iff hZF _ _ _).mp hy)
    exact h
  · intro h
    exact ⟨a, b, c, d, (isOrderedPair_iff hZF _ _ _).mpr rfl,
      (isOrderedPair_iff hZF _ _ _).mpr rfl, h⟩

noncomputable def lexOrder (hZF : ZFModel E) (A : M) : M :=
  graph hZF lexFormula Fin.elim0 (product hZF A A) (product hZF A A)

theorem rel_lexOrder (hZF : ZFModel E) (A x y : M) :
    Rel E (lexOrder hZF A) x y ↔
      E x (product hZF A A) ∧ E y (product hZF A A) ∧ Lex E x y := by
  rw [lexOrder, rel_graph, realize_lexFormula]
  rfl

theorem pair_mem_product (hZF : ZFModel E) {A a b : M}
    (ha : E a A) (hb : E b A) : E (orderedPair hZF a b) (product hZF A A) :=
  (mem_product hZF _ _ _).mpr ⟨a, ha, b, hb, rfl⟩

theorem rel_lexOrder_pair (hZF : ZFModel E) {A a b c d : M}
    (ha : E a A) (hb : E b A) (hc : E c A) (hd : E d A) :
    Rel E (lexOrder hZF A) (orderedPair hZF a b) (orderedPair hZF c d) ↔
      E a c ∨ (a = c ∧ E b d) := by
  rw [rel_lexOrder, lex_pair]
  exact ⟨fun h => h.2.2,
    fun h => ⟨pair_mem_product hZF ha hb, pair_mem_product hZF hc hd, h⟩⟩

/-- Slots `[a,A,S]`: block a contains a member of the actual set S. -/
def blockOccupiedFormula : Formula 3 :=
  ((Formula.member 1 3).and ((orderedPairAt 0 2 1).and
    (Formula.member 0 4))).exists_.exists_

@[simp] theorem realize_blockOccupiedFormula (E : M → M → Prop)
    (env : Fin 3 → M) :
    Realize E blockOccupiedFormula env ↔
      ∃ b z : M, E b (env 1) ∧ IsOrderedPair E z (env 0) b ∧ E z (env 2) := by
  simp only [blockOccupiedFormula, realize_exists, realize_and,
    realize_orderedPairAt, Realize]
  rfl

/-- Slots `[b,a,S]`: the bth point in block a belongs to S. -/
def pointOccupiedFormula : Formula 3 :=
  ((orderedPairAt 0 2 1).and (Formula.member 0 3)).exists_

@[simp] theorem realize_pointOccupiedFormula (E : M → M → Prop)
    (env : Fin 3 → M) :
    Realize E pointOccupiedFormula env ↔
      ∃ z : M, IsOrderedPair E z (env 1) (env 0) ∧ E z (env 2) := by
  simp only [pointOccupiedFormula, realize_exists, realize_and,
    realize_orderedPairAt, Realize]
  rfl

theorem lexOrder_wellOrder (hZF : ZFModel E) {A : M} (hA : IsOrdinal E A) :
    IsWellOrder E (lexOrder hZF A) (product hZF A A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hxx
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_product hZF x A A).mp hx
    rcases (rel_lexOrder_pair hZF ha hb ha hb).mp hxx with haa | ⟨_, hbb⟩
    · exact not_mem_self hZF a haa
    · exact not_mem_self hZF b hbb
  · intro x y z hx hy hz hxy hyz
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_product hZF x A A).mp hx
    obtain ⟨c, hc, d, hd, rfl⟩ := (mem_product hZF y A A).mp hy
    obtain ⟨e, he, f, hf, rfl⟩ := (mem_product hZF z A A).mp hz
    apply (rel_lexOrder_pair hZF ha hb he hf).mpr
    rcases (rel_lexOrder_pair hZF ha hb hc hd).mp hxy with hac | ⟨hac, hbd⟩
    · rcases (rel_lexOrder_pair hZF hc hd he hf).mp hyz with hce | ⟨hce, _⟩
      · exact Or.inl (hA.2.1 e he c hce a hac)
      · exact Or.inl (hce ▸ hac)
    · subst c
      rcases (rel_lexOrder_pair hZF ha hd he hf).mp hyz with hae | ⟨hae, hdf⟩
      · exact Or.inl hae
      · exact Or.inr ⟨hae, hA.2.1 f hf d hdf b hbd⟩
  · intro x y hx hy
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_product hZF x A A).mp hx
    obtain ⟨c, hc, d, hd, rfl⟩ := (mem_product hZF y A A).mp hy
    rcases hA.2.2 a ha c hc with hac | hac | hca
    · exact Or.inl ((rel_lexOrder_pair hZF ha hb hc hd).mpr (Or.inl hac))
    · subst c
      rcases hA.2.2 b hb d hd with hbd | hbd | hdb
      · exact Or.inl ((rel_lexOrder_pair hZF ha hb ha hd).mpr (Or.inr ⟨rfl, hbd⟩))
      · subst d
        exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr
          ((rel_lexOrder_pair hZF ha hd ha hb).mpr (Or.inr ⟨rfl, hdb⟩)))
    · exact Or.inr (Or.inr ((rel_lexOrder_pair hZF hc hd ha hb).mpr (Or.inl hca)))
  · intro S hS hne
    have hex : ∃ a : M, E a A ∧
        Realize E blockOccupiedFormula (extend a (params2 A S)) := by
      obtain ⟨z, hz⟩ := hne
      obtain ⟨a, ha, b, hb, rfl⟩ := (mem_product hZF z A A).mp (hS z hz)
      exact ⟨a, ha, (realize_blockOccupiedFormula E _).mpr
        ⟨b, orderedPair hZF a b, hb, (isOrderedPair_iff hZF _ _ _).mpr rfl, hz⟩⟩
    obtain ⟨a, ha, _⟩ := definable_min hZF A hA blockOccupiedFormula (params2 A S) hex
    obtain ⟨b, z, hb, hzpair, hzS⟩ := (realize_blockOccupiedFormula E _).mp ha.2.1
    have hexb : ∃ b : M, E b A ∧
        Realize E pointOccupiedFormula (extend b (params2 a S)) :=
      ⟨b, hb, (realize_pointOccupiedFormula E _).mpr ⟨z, hzpair, hzS⟩⟩
    obtain ⟨b, hb, _⟩ := definable_min hZF A hA pointOccupiedFormula (params2 a S) hexb
    obtain ⟨z, hzpair, hzS⟩ := (realize_pointOccupiedFormula E _).mp hb.2.1
    have hzeq := (isOrderedPair_iff hZF z a b).mp hzpair
    subst z
    refine ⟨orderedPair hZF a b, hzS, ?_⟩
    intro y hy hyz
    obtain ⟨c, hc, d, hd, rfl⟩ := (mem_product hZF y A A).mp (hS y hy)
    rcases (rel_lexOrder_pair hZF hc hd ha.1 hb.1).mp hyz with hca | ⟨hca, hdb⟩
    · exact ha.2.2 c hc ((realize_blockOccupiedFormula E _).mpr
        ⟨d, orderedPair hZF c d, hd, (isOrderedPair_iff hZF _ _ _).mpr rfl, hy⟩) hca
    · subst c
      exact hb.2.2 d hd ((realize_pointOccupiedFormula E _).mpr
        ⟨orderedPair hZF a d, (isOrderedPair_iff hZF _ _ _).mpr rfl, hy⟩) hdb

def IsOmegaSquared (hZF : ZFModel E) (δ : M) : Prop :=
  IsOrderType E (lexOrder hZF (omega hZF))
    (product hZF (omega hZF) (omega hZF)) δ

theorem exists_unique_omegaSquared (hZF : ZFModel E) :
    ∃! δ : M, IsOmegaSquared hZF δ :=
  exists_unique_orderType hZF (lexOrder_wellOrder hZF (omega_isOrdinal hZF))

noncomputable def omegaSquared (hZF : ZFModel E) : M :=
  Classical.choose (exists_unique_omegaSquared hZF)

theorem isOmegaSquared_omegaSquared (hZF : ZFModel E) :
    IsOmegaSquared hZF (omegaSquared hZF) :=
  (Classical.choose_spec (exists_unique_omegaSquared hZF)).1

theorem omegaSquared_isOrdinal (hZF : ZFModel E) :
    IsOrdinal E (omegaSquared hZF) := (isOmegaSquared_omegaSquared hZF).1

/-- Two successive membership steps leave room for the first ordinal's
successor. This uses only actual ordinal comparison. -/
theorem successor_mem_of_two_steps (hZF : ZFModel E) {β γ δ : M}
    (hδ : IsOrdinal E δ) (hβγ : E β γ) (hγδ : E γ δ) :
    E (succ hZF β) δ := by
  have hγ := isOrdinal_of_mem hδ hγδ
  have hsub : Subset E (succ hZF β) γ := by
    intro x hx
    rcases (mem_succ hZF x β).mp hx with hx | hx
    · exact hγ.1 β hβγ x hx
    · exact hx.symm ▸ hβγ
  rcases ordinal_subset_initial hZF (isOrdinal_succ hZF (isOrdinal_of_mem hγ hβγ))
      hγ hsub with heq | hmem
  · exact heq.symm ▸ hγδ
  · exact hδ.1 γ hγδ _ hmem

theorem empty_mem_of_nonempty_ordinal (hZF : ZFModel E) {δ : M}
    (hδ : IsOrdinal E δ) (hne : ∃ β : M, E β δ) : E (empty hZF) δ := by
  rcases ordinal_trichotomy hZF (isOrdinal_empty hZF) hδ with h | h | h
  · exact h
  · obtain ⟨β, hβ⟩ := hne
    exact False.elim (mem_empty hZF β (h.symm ▸ hβ))
  · exact False.elim (mem_empty hZF δ h)

theorem omegaSquared_successorClosed (hZF : ZFModel E) :
    ∀ β : M, E β (omegaSquared hZF) → E (succ hZF β) (omegaSquared hZF) := by
  obtain ⟨hδ, f, hf⟩ := isOmegaSquared_omegaSquared hZF
  intro β hβ
  obtain ⟨x, hxf⟩ := hf.2.1 β hβ
  have hx := (rel_typed hZF hf.1.1.1.1 hxf).1
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_product hZF x _ _).mp hx
  have hsb := succ_mem_omega hZF hb
  obtain ⟨γ, hyf⟩ := hf.1.1.2 (orderedPair hZF a (succ hZF b))
    (pair_mem_product hZF ha hsb)
  have hβγ : E β γ := (hf.2.2 _ _ β γ hxf hyf).mp
    ((rel_lexOrder_pair hZF ha hb ha hsb).mpr
      (Or.inr ⟨rfl, (mem_succ hZF b b).mpr (Or.inr rfl)⟩))
  exact successor_mem_of_two_steps hZF hδ hβγ (rel_typed hZF hf.1.1.1.1 hyf).2

theorem empty_mem_omegaSquared (hZF : ZFModel E) :
    E (empty hZF) (omegaSquared hZF) := by
  obtain ⟨hδ, f, hf⟩ := isOmegaSquared_omegaSquared hZF
  obtain ⟨β, hβ⟩ := hf.1.1.2 (orderedPair hZF (empty hZF) (empty hZF))
    (pair_mem_product hZF (empty_mem_omega hZF) (empty_mem_omega hZF))
  exact empty_mem_of_nonempty_ordinal hZF hδ ⟨β, (rel_typed hZF hf.1.1.1.1 hβ).2⟩

theorem omega_subset_omegaSquared (hZF : ZFModel E) :
    Subset E (omega hZF) (omegaSquared hZF) :=
  omega_subset_inductive hZF ((isInductive_iff hZF _).mpr
    ⟨empty_mem_omegaSquared hZF, omegaSquared_successorClosed hZF⟩)

/-- The point at the start of the second block has an inductive set of
predecessor ranks. Hence the ordinal product strictly contains omega. -/
theorem omega_mem_omegaSquared (hZF : ZFModel E) :
    E (omega hZF) (omegaSquared hZF) := by
  obtain ⟨hδ, f, hf⟩ := isOmegaSquared_omegaSquared hZF
  let z := empty hZF
  let one := succ hZF z
  have hzω : E z (omega hZF) := empty_mem_omega hZF
  have honeω : E one (omega hZF) := succ_mem_omega hZF hzω
  have hzOne : E z one := (mem_succ hZF z z).mpr (Or.inr rfl)
  obtain ⟨α, hpα⟩ := hf.1.1.2 (orderedPair hZF one z)
    (pair_mem_product hZF honeω hzω)
  have hαδ := (rel_typed hZF hf.1.1.1.1 hpα).2
  have hα := isOrdinal_of_mem hδ hαδ
  have hαne : ∃ β : M, E β α := by
    obtain ⟨β, hxβ⟩ := hf.1.1.2 (orderedPair hZF z z)
      (pair_mem_product hZF hzω hzω)
    exact ⟨β, (hf.2.2 _ _ β α hxβ hpα).mp
      ((rel_lexOrder_pair hZF hzω hzω honeω hzω).mpr (Or.inl hzOne))⟩
  have hαsucc : ∀ β : M, E β α → E (succ hZF β) α := by
    intro β hβα
    obtain ⟨x, hxβ⟩ := hf.2.1 β (hδ.1 α hαδ β hβα)
    have hxP := (rel_typed hZF hf.1.1.1.1 hxβ).1
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_product hZF x _ _).mp hxP
    have hxlt := (hf.2.2 _ _ β α hxβ hpα).mpr hβα
    have haz : a = z := by
      rcases (rel_lexOrder_pair hZF ha hb honeω hzω).mp hxlt with haOne | ⟨_, hbz⟩
      · rcases (mem_succ hZF a z).mp haOne with haz | haz
        · exact False.elim (mem_empty hZF a haz)
        · exact haz
      · exact False.elim (mem_empty hZF b hbz)
    subst a
    have hsb := succ_mem_omega hZF hb
    obtain ⟨γ, hyγ⟩ := hf.1.1.2 (orderedPair hZF z (succ hZF b))
      (pair_mem_product hZF hzω hsb)
    have hβγ : E β γ := (hf.2.2 _ _ β γ hxβ hyγ).mp
      ((rel_lexOrder_pair hZF hzω hb hzω hsb).mpr
        (Or.inr ⟨rfl, (mem_succ hZF b b).mpr (Or.inr rfl)⟩))
    have hγα : E γ α := (hf.2.2 _ _ γ α hyγ hpα).mp
      ((rel_lexOrder_pair hZF hzω hsb honeω hzω).mpr (Or.inl hzOne))
    exact successor_mem_of_two_steps hZF hα hβγ hγα
  have hωα : Subset E (omega hZF) α := omega_subset_inductive hZF
    ((isInductive_iff hZF α).mpr ⟨empty_mem_of_nonempty_ordinal hZF hα hαne, hαsucc⟩)
  rcases ordinal_subset_initial hZF (omega_isOrdinal hZF) hα hωα with heq | hmem
  · exact heq.symm ▸ hαδ
  · exact hδ.1 α hαδ _ hmem

def IsOmegaSet (E : M → M → Prop) (N : M) : Prop :=
  ∀ x : M, E x N ↔ IsNatural E x

def omegaSetFormula : Formula 1 :=
  .all ((Formula.member 0 1).iff (naturalFormula.rename (unaryVars 0)))

@[simp] theorem realize_omegaSetFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E omegaSetFormula env ↔ IsOmegaSet E (env 0) := by
  simp only [omegaSetFormula, Realize, realize_iff, realize_rename,
    realize_naturalFormula, IsOmegaSet]
  rfl

theorem omegaSet_iff_eq (hZF : ZFModel E) (N : M) :
    IsOmegaSet E N ↔ N = omega hZF := by
  constructor
  · intro h
    exact hZF.extensionality N (omega hZF) (fun x => (h x).trans (mem_omega hZF x).symm)
  · rintro rfl
    exact mem_omega hZF

def IsLexOrder (E : M → M → Prop) (r P : M) : Prop :=
  IsRelation E r P P ∧ ∀ x y : M,
    Rel E r x y ↔ E x P ∧ E y P ∧ Lex E x y

def lexOrderFormula : Formula 2 :=
  (relationFormula.rename (ternaryVars 0 1 1)).and
    (.all (.all ((relAt 2 1 0).iff
      ((Formula.member 1 3).and ((Formula.member 0 3).and
        (lexFormula.rename (binaryVars 1 0)))))))

@[simp] theorem realize_lexOrderFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E lexOrderFormula env ↔ IsLexOrder E (env 0) (env 1) := by
  simp only [lexOrderFormula, realize_and, realize_rename, realize_relationFormula,
    Realize, realize_iff, realize_relAt, realize_lexFormula, IsLexOrder]
  rfl

theorem isLexOrder_lexOrder (hZF : ZFModel E) (A : M) :
    IsLexOrder E (lexOrder hZF A) (product hZF A A) :=
  ⟨graph_relation hZF lexFormula Fin.elim0 _ _, rel_lexOrder hZF A⟩

theorem lexOrder_unique (hZF : ZFModel E) {r s P : M}
    (hr : IsLexOrder E r P) (hs : IsLexOrder E s P) : r = s :=
  graph_ext hZF hr.1 hs.1 (fun x y => (hr.2 x y).trans (hs.2 x y).symm)

/-- The pure membership definition quantifies the actual omega set,
its product and its lexicographic relation before taking the order type. -/
def IsOmegaSquaredRaw (E : M → M → Prop) (δ : M) : Prop :=
  ∃ N P r : M, IsOmegaSet E N ∧ IsProduct E P N N ∧
    IsLexOrder E r P ∧ IsOrderType E r P δ

def omegaSquaredFormula : Formula 1 :=
  ((omegaSetFormula.rename (unaryVars 2)).and
    ((productAt 1 2 2).and
      ((lexOrderFormula.rename (binaryVars 0 1)).and
        (orderTypeAt 0 1 3)))).exists_.exists_.exists_

@[simp] theorem realize_omegaSquaredFormula (E : M → M → Prop) (env : Fin 1 → M) :
    Realize E omegaSquaredFormula env ↔ IsOmegaSquaredRaw E (env 0) := by
  simp only [omegaSquaredFormula, realize_exists, realize_and, realize_rename,
    realize_omegaSetFormula, realize_productAt, realize_lexOrderFormula,
    realize_orderTypeAt, IsOmegaSquaredRaw]
  rfl

theorem omegaSquaredRaw_iff (hZF : ZFModel E) (δ : M) :
    IsOmegaSquaredRaw E δ ↔ IsOmegaSquared hZF δ := by
  constructor
  · rintro ⟨N, P, r, hN, hP, hr, hδ⟩
    have hNeq := (omegaSet_iff_eq hZF N).mp hN
    subst N
    have hPeq := (isProduct_iff_eq hZF P _ _).mp hP
    subst P
    have hreq := lexOrder_unique hZF hr (isLexOrder_lexOrder hZF (omega hZF))
    subst r
    exact hδ
  · intro hδ
    exact ⟨omega hZF, product hZF (omega hZF) (omega hZF),
      lexOrder hZF (omega hZF), mem_omega hZF,
      isProduct_product hZF _ _, isLexOrder_lexOrder hZF _, hδ⟩

theorem isOmegaSquared_iff_eq (hZF : ZFModel E) (δ : M) :
    IsOmegaSquared hZF δ ↔ δ = omegaSquared hZF := by
  constructor
  · intro hδ
    exact (Classical.choose_spec (exists_unique_omegaSquared hZF)).2 δ hδ
  · rintro rfl
    exact isOmegaSquared_omegaSquared hZF

theorem omegaSquaredFormula_iff (hZF : ZFModel E) (env : Fin 1 → M) :
    Realize E omegaSquaredFormula env ↔ env 0 = omegaSquared hZF :=
  (realize_omegaSquaredFormula E env).trans
    ((omegaSquaredRaw_iff hZF _).trans (isOmegaSquared_iff_eq hZF _))

def omegaSquaredAt {n : ℕ} (δ : Fin n) : Formula n :=
  omegaSquaredFormula.rename (unaryVars δ)

@[simp] theorem realize_omegaSquaredAt (E : M → M → Prop) {n : ℕ}
    (δ : Fin n) (env : Fin n → M) :
    Realize E (omegaSquaredAt δ) env ↔ IsOmegaSquaredRaw E (env δ) := by
  simp only [omegaSquaredAt, realize_rename, realize_omegaSquaredFormula]
  rfl

end Boffa.InternalOmegaSquared
