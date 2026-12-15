import Boffa.BerkeleyInternalDecision

/-!
# Section 5, Lemma 6. The full three-way decision coloring

Every color is a ground function from D to 3. Its values are 1 for a positive
direct decision, 2 for a negative direct decision, and 0 when neither exists.
The tree is thinned once for this entire coloring. Witnessing subtrees are
quantified over separately at each node and each member of D.
-/
namespace Berkeley
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalFunctionUpdates InternalHistoryInvariant InternalFiniteSequences InternalOmega
  InternalOrdinals InternalFreeUltrafilter InternalRelationOperations InternalUltrafilterTrees
  InternalTreeGrafting InternalTreePureDecision InternalFormulaCodes
universe u
variable {M : Type u} {E : M → M → Prop}
variable {w U S t T D f B C r d x y n : M} (hz : ZFModel E)

namespace Three

/-- The two nonzero fibers determine a color. -/
private theorem cases_three (hv : E x (numeral hz 3)) :
    x = numeral hz 1 ∨ x = numeral hz 2 ∨ x = numeral hz 0 := by
  rcases (mem_succ hz _ (numeral hz 2)).mp hv with h|h
  · rcases (mem_succ hz _ (numeral hz 1)).mp h with h|h
    · rcases (mem_succ hz _ (numeral hz 0)).mp h with h|h
      · exact (mem_empty hz _ h).elim
      · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · exact Or.inr (Or.inl h)

private theorem color_space (D : M) :
    ∃ C, ∀ g, E g C ↔ IsFunction E g D (numeral hz 3) := by
  obtain ⟨C,hC⟩ := hz.separation 2 functionFormula (params2 D (numeral hz 3))
    (power hz (product hz D (numeral hz 3)))
  refine ⟨C,?_⟩
  intro g
  rw [hC g,realize_functionFormula]
  exact ⟨And.right,fun h => ⟨(mem_power hz _ _).mpr
    ((relation_iff_subset_product hz _ _ _).mp h.1.1),h⟩⟩

private def fiberAt {k} (f i d z : Fin k) : Formula k :=
  .exists_ (.and (relAt f.succ i.succ 0) (relAt 0 d.succ z.succ))

private theorem fiber_spec {k} (f i d z : Fin k) (a : Fin k → M) :
    Realize E (fiberAt f i d z) a ↔ ∃ c, Rel E (a f) (a i) c ∧ Rel E c (a d) (a z) := by
  simp only [fiberAt,realize_exists,realize_and,realize_relAt]
  rfl

private theorem fiber_homogeneous
    (hm : ∀ g, IsFunction E g w (power hz D) →
      ∃ c a, E c (power hz D) ∧ E a U ∧ ∀ x, E x a → Rel E g x c)
    (hf : IsFunction E f w C) (z : M) :
    ∃ A, E A U ∧ ∀ i j g h, E i A → E j A → Rel E f i g → Rel E f j h →
      ∀ d, E d D → (Rel E g d z ↔ Rel E h d z) := by
  let φ : Formula 5 := .all (.iff (.member 0 2) (.and (.member 0 3) (fiberAt 4 1 0 5)))
  let a := extend D (params2 f z)
  have spec (i X : M) : Realize E φ (extend i (extend X a)) ↔
      ∀ d, E d X ↔ E d D ∧ ∃ c, Rel E f i c ∧ Rel E c d z := by
    simp only [φ,Realize,realize_iff,realize_and,fiber_spec]
    rfl
  have hg : IsFunction E (graph hz φ a w (power hz D)) w (power hz D) := by
    apply graph_function
    · intro i X Y _ _ _ hx hy
      exact hz.extensionality _ _ (fun d =>
        ((spec i X).mp hx d).trans ((spec i Y).mp hy d).symm)
    · intro i _
      obtain ⟨X,hX⟩ := hz.separation 3 (fiberAt 1 2 0 3) (extend f (params2 i z)) D
      refine ⟨X,(mem_power hz _ _).mpr (fun d hd => ((hX d).mp hd).1),(spec i X).mpr ?_⟩
      intro d
      rw [hX d,fiber_spec]
      rfl
  obtain ⟨X,A,_,hA,ha⟩ := hm _ hg
  have read (i g : M) (hi : E i A) (hg' : Rel E f i g) (d : M) (hd : E d D) :
      E d X ↔ Rel E g d z := by
    rw [(spec i X).mp ((rel_graph hz _ _ _ _ _ _).mp (ha i hi)).2.2 d]
    exact ⟨fun ⟨_,c,hc,h⟩ => hf.1.2 i c g hc hg' ▸ h,fun h => ⟨hd,g,hg',h⟩⟩
  exact ⟨A,hA,fun i j g h hi hj hg' hh d hd =>
    (read i g hi hg' d hd).symm.trans (read j h hj hh d hd)⟩

/-- The internal color bound for power sets implies the one for 3^D by
taking a common refinement of the large classes of the two nonzero fibers. -/
theorem homogeneous (hU : Proper E w (fun a => E a U))
    (hm : ∀ g, IsFunction E g w (power hz D) →
      ∃ c a, E c (power hz D) ∧ E a U ∧ ∀ x, E x a → Rel E g x c)
    (hC : ∀ g, E g C ↔ IsFunction E g D (numeral hz 3)) (f : M) (hf : IsFunction E f w C) :
    ∃ c a, E c C ∧ E a U ∧ ∀ x, E x a → Rel E f x c := by
  obtain ⟨A,hA,h₁⟩ := fiber_homogeneous hz hm hf (numeral hz 1)
  obtain ⟨B,hB,h₂⟩ := fiber_homogeneous hz hm hf (numeral hz 2)
  obtain ⟨R,hR,ra,rb⟩ := hU.refineBoth _ _ hA hB
  obtain ⟨i,hi⟩ := hU.nonempty _ hR
  obtain ⟨c,hc⟩ := hf.2 _ (hU.typed _ hR _ hi)
  have hc' := (rel_typed hz hf.1.1 hc).2
  have fc := (hC c).mp hc'
  refine ⟨c,R,hc',hR,?_⟩
  intro j hj
  obtain ⟨g,hg⟩ := hf.2 _ (hU.typed _ hR _ hj)
  have fg := (hC g).mp (rel_typed hz hf.1.1 hg).2
  have same (d x y : M) (hx : Rel E c d x) (hy : Rel E g d y) : x = y := by
    have hd := (rel_typed hz fc.1.1 hx).1
    have h1 := h₁ i j c g (ra _ hi) (ra _ hj) hc hg d hd
    have h2 := h₂ i j c g (rb _ hi) (rb _ hj) hc hg d hd
    rcases cases_three hz (rel_typed hz fc.1.1 hx).2 with rfl|rfl|rfl
    · exact fg.1.2 _ _ _ (h1.mp hx) hy
    · exact fg.1.2 _ _ _ (h2.mp hx) hy
    rcases cases_three hz (rel_typed hz fg.1.1 hy).2 with rfl|rfl|rfl
    · exact fc.1.2 _ _ _ hx (h1.mpr hy)
    · exact fc.1.2 _ _ _ hx (h2.mpr hy)
    · rfl
  have eq : c = g := by
    apply graph_ext hz fc.1.1 fg.1.1
    intro d x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := fg.2 _ (rel_typed hz fc.1.1 hx).1
      exact (same d x y hx hy).symm ▸ hy
    · intro hx
      obtain ⟨y,hy⟩ := fc.2 _ (rel_typed hz fg.1.1 hx).1
      exact same d y x hy hx ▸ hy
  exact eq.symm ▸ hg

def Pos (hz : ZFModel E) (r x A : M) : Prop := E (orderedPair hz x A) r

def Neg (hz : ZFModel E) (w U S r x A : M) : Prop :=
  ∀ y B, IsTree E w U S y B → Stronger E y B x A → ¬ Pos hz r y B

/-- A direct witness at x uses a subtree of the original tree. All nodes
in such a subtree are comparable with x by the definition of IsTree. -/
def Direct (E : M → M → Prop) (w U S T x : M) (P : M → M → Prop) : Prop :=
  ∃ A, IsTree E w U S x A ∧ Subset E A T ∧ P x A

theorem incompatible (hU : Proper E w (fun a => E a U))
    (hnode : ∀ x, E x S → IsFiniteSequence E x w) (hr : RegularCode hz w U S r)
    (hp : Direct E w U S T x (Pos hz r)) (hn : Direct E w U S T x (Neg hz w U S r)) :
    False := by
  obtain ⟨A,hA,_,hpos⟩ := hp
  obtain ⟨B,hB,_,hneg⟩ := hn
  obtain ⟨R,hR⟩ := exists_meet hz A B
  have h := tree_intersection hz hU hA hB hR hnode
  exact hneg x R h ⟨fun _ h => h,fun i hi => ((hR i).mp hi).2⟩
    (hr.downward x A x R hA h ⟨fun _ h => h,fun i hi => ((hR i).mp hi).1⟩ hpos)

def Tag (hz : ZFModel E) (p q : Prop) (v : M) : Prop :=
  (p ∧ v = numeral hz 1) ∨ (q ∧ v = numeral hz 2) ∨ (¬ p ∧ ¬ q ∧ v = numeral hz 0)

def Label (hz : ZFModel E) (w U S T f d x v : M) : Prop :=
  ∃ r, Rel E f d r ∧ Tag hz (Direct E w U S T x (Pos hz r))
    (Direct E w U S T x (Neg hz w U S r)) v

private def negAt {k} (w U S r x A : Fin k) : Formula k :=
  .all (.all (.implies (treeAt w.succ.succ U.succ.succ S.succ.succ 1 0)
    (.implies (subsetAt x.succ.succ 1) (.implies (subsetAt 0 A.succ.succ)
      (.neg (relAt r.succ.succ 1 0))))))

private theorem neg_spec {k} (w U S r x A : Fin k) (a : Fin k → M) :
    Realize E (negAt w U S r x A) a ↔ Neg hz (a w) (a U) (a S) (a r) (a x) (a A) := by
  simp only [negAt,Neg,Pos,Stronger,Realize,realize_treeAt,realize_subsetAt,realize_neg,
    realize_relAt,rel_iff_mem_orderedPair hz,and_imp]
  rfl

private def plusAt {k} (w U S T r x : Fin k) : Formula k :=
  .exists_ (pureAt w.succ U.succ S.succ T.succ r.succ x.succ 0)

private def minusAt {k} (w U S T r x : Fin k) : Formula k :=
  .exists_ (.and (treeAt w.succ U.succ S.succ x.succ 0) (.and (subsetAt 0 T.succ)
    (negAt w.succ U.succ S.succ r.succ x.succ 0)))

private theorem plus_spec {k} (w U S T r x : Fin k) (a : Fin k → M) :
    Realize E (plusAt w U S T r x) a ↔
      Direct E (a w) (a U) (a S) (a T) (a x) (Pos hz (a r)) := by
  simp only [plusAt,realize_exists,realize_pureAt hz]
  rfl

private theorem minus_spec {k} (w U S T r x : Fin k) (a : Fin k → M) :
    Realize E (minusAt w U S T r x) a ↔
      Direct E (a w) (a U) (a S) (a T) (a x) (Neg hz (a w) (a U) (a S) (a r)) := by
  simp only [minusAt,realize_exists,realize_treeAt,realize_and,realize_subsetAt,neg_spec hz]
  rfl

private def labelAt {k} (w U S T f d x v : Fin k) : Formula k :=
  let p := plusAt w.succ U.succ S.succ T.succ 0 x.succ
  let q := minusAt w.succ U.succ S.succ T.succ 0 x.succ
  .exists_ (.and (relAt f.succ d.succ 0) (.or (.and p (numeralAt 1 v.succ))
    (.or (.and q (numeralAt 2 v.succ)) (.and (.neg p) (.and (.neg q) (numeralAt 0 v.succ))))))

private theorem label_spec {k} (w U S T f d x v : Fin k) (a : Fin k → M) :
    Realize E (labelAt w U S T f d x v) a ↔
      Label hz (a w) (a U) (a S) (a T) (a f) (a d) (a x) (a v) := by
  simp only [labelAt,Label,Tag,realize_exists,realize_and,realize_or,realize_neg,realize_relAt,
    plus_spec hz,minus_spec hz,realize_numeralAt,numeral_iff_eq hz]
  rfl


private theorem tag_mem {p q : Prop} {v : M} (h : Tag hz p q v) : E v (numeral hz 3) := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩
  · exact (mem_succ hz _ _).mpr (Or.inl ((mem_succ hz _ _).mpr (Or.inr rfl)))
  · exact (mem_succ hz _ _).mpr (Or.inr rfl)
  · exact (mem_succ hz _ _).mpr (Or.inl ((mem_succ hz _ _).mpr
      (Or.inl ((mem_succ hz _ _).mpr (Or.inr rfl)))))

private theorem tag_unique {p q : Prop} {v u : M} (h : p → q → False)
    (hv : Tag hz p q v) (hu : Tag hz p q u) : v = u := by
  rcases hv with ⟨hp,rfl⟩|⟨hq,rfl⟩|⟨hp,hq,rfl⟩ <;>
    rcases hu with ⟨hp',rfl⟩|⟨hq',rfl⟩|⟨hp',hq',rfl⟩ <;>
    first | rfl | contradiction | exact (h hp hq').elim | exact (h hp' hq).elim

private theorem tag_exists (p q : Prop) : ∃ v, Tag hz p q v := by
  by_cases hp : p
  · exact ⟨_,Or.inl ⟨hp,rfl⟩⟩
  by_cases hq : q
  · exact ⟨_,Or.inr (Or.inl ⟨hq,rfl⟩)⟩
  exact ⟨_,Or.inr (Or.inr ⟨hp,hq,rfl⟩)⟩

theorem colors (hU : Proper E w (fun a => E a U))
    (hnode : ∀ x, E x S → IsFiniteSequence E x w)
    (hC : ∀ g, E g C ↔ IsFunction E g D (numeral hz 3)) (T : M) (hf : IsFunction E f D B)
    (hreg : ∀ d r, E d D → Rel E f d r → RegularCode hz w U S r) :
    ∃ F, IsFunction E F S C ∧
      ∀ x g, Rel E F x g → ∀ d v, Rel E g d v ↔ E d D ∧ Label hz w U S T f d x v := by
  let φ : Formula 8 := .all (.all (.iff (relAt 3 1 0) (.and (.member 1 9)
    (labelAt 4 5 6 7 8 1 2 0))))
  let a := extend w (extend U (extend S (extend T (params2 f D))))
  have spec (x g : M) : Realize E φ (extend x (extend g a)) ↔
      ∀ d v, Rel E g d v ↔ E d D ∧ Label hz w U S T f d x v := by
    simp only [φ,Realize,realize_iff,realize_and,realize_relAt,label_spec hz]
    rfl
  refine ⟨graph hz φ a S C,?_,fun x g h =>
    (spec x g).mp ((rel_graph hz _ _ _ _ _ _).mp h).2.2⟩
  apply graph_function
  · intro x g h _ hg hh hg' hh'
    exact graph_ext hz ((hC g).mp hg).1.1 ((hC h).mp hh).1.1
      (fun d v => ((spec x g).mp hg' d v).trans ((spec x h).mp hh' d v).symm)
  intro x _
  let ψ : Formula 8 := labelAt 2 3 4 5 6 0 7 1
  let b := extend w (extend U (extend S (extend T (params2 f x))))
  have sp (d v : M) : Realize E ψ (extend d (extend v b)) ↔ Label hz w U S T f d x v :=
    label_spec hz 2 3 4 5 6 0 7 1 _
  refine ⟨graph hz ψ b D (numeral hz 3),(hC _).mpr ?_,(spec x _).mpr ?_⟩
  · apply graph_function
    · intro d v u hd _ _ hv hu
      obtain ⟨r,hr,ht⟩ := (sp _ _).mp hv
      obtain ⟨s,hs,ht'⟩ := (sp _ _).mp hu
      obtain rfl := hf.1.2 d r s hr hs
      exact tag_unique hz (incompatible hz hU hnode (hreg d r hd hr)) ht ht'
    · intro d hd
      obtain ⟨r,hr⟩ := hf.2 d hd
      obtain ⟨v,hv⟩ := tag_exists hz (Direct E w U S T x (Pos hz r))
        (Direct E w U S T x (Neg hz w U S r))
      exact ⟨v,tag_mem hz hv,(sp _ _).mpr ⟨r,hr,hv⟩⟩
  · intro d v
    rw [rel_graph hz,sp]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨hd,h⟩ => ⟨hd,tag_mem hz h.choose_spec.2,h⟩⟩

private theorem read_one {p q : Prop} : Tag hz p q (numeral hz 1) ↔ p := by
  have h₁₂ : numeral hz 1 ≠ numeral hz 2 := fun h => absurd (numeral_injective hz h) (by decide)
  have h₁₀ : numeral hz 1 ≠ numeral hz 0 := fun h => absurd (numeral_injective hz h) (by decide)
  simp only [Tag,h₁₂,h₁₀,and_false,and_true,or_false]

private theorem read_two {p q : Prop} : Tag hz p q (numeral hz 2) ↔ q := by
  have h₂₁ : numeral hz 2 ≠ numeral hz 1 := fun h => absurd (numeral_injective hz h) (by decide)
  have h₂₀ : numeral hz 2 ≠ numeral hz 0 := fun h => absurd (numeral_injective hz h) (by decide)
  simp only [Tag,h₂₁,h₂₀,and_false,and_true,or_false,false_or]

def ConstantLevels (E : M → M → Prop) (w U S t T Q : M) (P : M → M → Prop) : Prop :=
  ∀ x y n, E x Q → E y Q → Subset E t x → Subset E t y → IsDomain E n x →
    IsDomain E n y → Direct E w U S T x P → Direct E w U S T y P

theorem thin_colors (hU : Proper E w (fun a => E a U))
    (hc : ∀ g, IsFunction E g (omega hz) U → ∃ a, E a U ∧ ∀ n b, Rel E g n b → Subset E a b)
    (hm : ∀ g, IsFunction E g w (power hz D) →
      ∃ c a, E c (power hz D) ∧ E a U ∧ ∀ x, E x a → Rel E g x c)
    (hT : IsTree E w U (finiteSequences hz w) t T) (hf : IsFunction E f D B)
    (hreg : ∀ d r, E d D → Rel E f d r → RegularCode hz w U (finiteSequences hz w) r) :
    ∃ Q, IsTree E w U (finiteSequences hz w) t Q ∧ Subset E Q T ∧
      ∀ d r, E d D → Rel E f d r →
        ConstantLevels E w U (finiteSequences hz w) t T Q (Pos hz r) ∧
        ConstantLevels E w U (finiteSequences hz w) t T Q (Neg hz w U (finiteSequences hz w) r) := by
  let S := finiteSequences hz w
  obtain ⟨C,hC⟩ := color_space hz D
  obtain ⟨F,hF,hcol⟩ := colors hz hU (fun i hi => (mem_finiteSequences hz w i).mp hi) hC T hf hreg
  obtain ⟨Q,hQ,hQT,hhom⟩ := thin hz hU hc (homogeneous hz hU hm hC) hT F hF
  refine ⟨Q,hQ,hQT,?_⟩
  intro d r hd hr
  have same (v : M) (x y n : M) (hx : E x Q) (hy : E y Q) (htx : Subset E t x)
      (hty : Subset E t y) (dx : IsDomain E n x) (dy : IsDomain E n y)
      (h : Tag hz (Direct E w U S T x (Pos hz r))
        (Direct E w U S T x (Neg hz w U S r)) v) :
      Tag hz (Direct E w U S T y (Pos hz r)) (Direct E w U S T y (Neg hz w U S r)) v := by
    obtain ⟨g,hg⟩ := hF.2 x (hQ.typed _ hx)
    obtain ⟨k,hk⟩ := hF.2 y (hQ.typed _ hy)
    have eq := hhom x y n g k hx hy htx hty dx dy hg hk
    have hv := (hcol x g hg d v).mpr ⟨hd,r,hr,h⟩
    obtain ⟨_,r',hr',h'⟩ := (hcol y k hk d v).mp (eq ▸ hv)
    exact hf.1.2 d r' r hr' hr ▸ h'
  constructor
  · intro x y n hx hy htx hty dx dy h
    exact (read_one hz (q := Direct E w U S T y (Neg hz w U S r))).mp
      (same _ x y n hx hy htx hty dx dy ((read_one hz).mpr h))
  · intro x y n hx hy htx hty dx dy h
    exact (read_two hz (p := Direct E w U S T y (Pos hz r))).mp
      (same _ x y n hx hy htx hty dx dy ((read_two hz).mpr h))


def Downward (E : M → M → Prop) (w U S : M) (P : M → M → Prop) : Prop :=
  ∀ x A y B, IsTree E w U S x A → IsTree E w U S y B → Stronger E y B x A →
    P x A → P y B

variable {Q m : M} {P : M → M → Prop}

/-- A witness for either sign persists at every node at any later level.
The witness must first be intersected with the cone of the thinned tree. -/
theorem persists (hU : Proper E w (fun a => E a U))
    (hnode : ∀ x, E x S → IsFiniteSequence E x w)
    (hQ : IsTree E w U S t Q) (hQT : Subset E Q T)
    (hdown : Downward E w U S P) (hlevels : ConstantLevels E w U S t T Q P)
    (hx : E x Q) (htx : Subset E t x) (hm : IsDomain E m x) (hmω : E m (omega hz))
    (hy : E y Q) (hty : Subset E t y) (hn : IsDomain E n y) (hnω : E n (omega hz))
    (hle : Subset E m n) (h : Direct E w U S T x P) : Direct E w U S T y P := by
  obtain ⟨A,hA,_,hp⟩ := h
  obtain ⟨C,hC,hCQ⟩ := exists_cone hz hQ hx htx hnode
  obtain ⟨R,hR⟩ := exists_meet hz A C
  have htree := tree_intersection hz hU hA hC hR hnode
  obtain ⟨z,Z,hZ,hzr,hzdom⟩ := lengthen_tree hz hU htree hnode hm hmω hnω hle
  have hZQ : Subset E Z Q :=
    fun i hi => ((hCQ i).mp ((hR i).mp (hzr.2 i hi)).2).1
  have hza : Stronger E z Z x A :=
    ⟨hzr.1,fun i hi => ((hR i).mp (hzr.2 i hi)).1⟩
  exact hlevels z y n (hZQ _ hZ.stem) hy (fun i hi => hzr.1 i (htx i hi)) hty hzdom hn
    ⟨Z,hZ,fun i hi => hQT i (hZQ i hi),hdown x A z Z hA hZ hza hp⟩

include hz in
/-- Each extension can be lengthened to at least the deciding level.
At its new stem the direct witness intersects the given extension. -/
theorem dense_answer (hU : Proper E w (fun a => E a U))
    (hnode : ∀ x, E x S → IsFiniteSequence E x w)
    (hQ : IsTree E w U S t Q) (hQT : Subset E Q T)
    (hdown : Downward E w U S P) (hlevels : ConstantLevels E w U S t T Q P)
    {x A : M} (hA : IsTree E w U S x A) (ha : Stronger E x A t Q) (hp : P x A) :
    ∀ b B, IsTree E w U S b B → Stronger E b B t Q →
      ∃ z Z, IsTree E w U S z Z ∧ Stronger E z Z b B ∧ P z Z := by
  intro b B hB hb
  obtain ⟨m,hm,hx⟩ := (finiteSequence_iff hz _ _).mp (hnode _ (hA.typed _ hA.stem))
  obtain ⟨n,hn,hy⟩ := (finiteSequence_iff hz _ _).mp (hnode _ (hB.typed _ hB.stem))
  have hreach : ∃ y Y k, IsTree E w U S y Y ∧ Stronger E y Y b B ∧ IsDomain E k y ∧
      E k (omega hz) ∧ Subset E m k := by
    by_cases h : Subset E m n
    · exact ⟨b,B,n,hB,⟨fun _ hi => hi,fun _ hi => hi⟩,function_domain hz hy,hn,h⟩
    have hnm : Subset E n m := by
      rcases ordinal_trichotomy hz (natural_isOrdinal hz hm) (natural_isOrdinal hz hn) with e|rfl|e
      · exact (h ((natural_isOrdinal hz hn).1 m e)).elim
      · exact fun _ hi => hi
      · exact (natural_isOrdinal hz hm).1 n e
    obtain ⟨y,Y,hY,hbY,hdom⟩ := lengthen_tree hz hU hB hnode (function_domain hz hy) hn hm hnm
    exact ⟨y,Y,m,hY,hbY,hdom,hm,fun _ hi => hi⟩
  obtain ⟨y,Y,k,hY,hbY,hdom,hk,hle⟩ := hreach
  have hyq := stronger_trans hbY hb
  obtain ⟨R,hR,_,hr⟩ := persists hz hU hnode hQ hQT hdown hlevels
    (ha.2 x hA.stem) ha.1 (function_domain hz hx) hm (hyq.2 y hY.stem) hyq.1 hdom hk hle
    ⟨A,hA,fun i hi => hQT _ (ha.2 i hi),hp⟩
  obtain ⟨Z,hZ⟩ := exists_meet hz Y R
  have hzt := tree_intersection hz hU hY hR hZ hnode
  exact ⟨y,Z,hzt,⟨hbY.1,fun i hi => hbY.2 i ((hZ i).mp hi).1⟩,
    hdown y R y Z hR hzt ⟨fun _ hi => hi,fun i hi => ((hZ i).mp hi).2⟩ hr⟩

theorem deciding_extension (hz : ZFModel E) (hQ : IsTree E w U S t Q) (r : M) :
    ∃ x A, IsTree E w U S x A ∧ Stronger E x A t Q ∧
      (Pos hz r x A ∨ Neg hz w U S r x A) := by
  by_cases h : ∃ x A, IsTree E w U S x A ∧ Stronger E x A t Q ∧ Pos hz r x A
  · obtain ⟨x,A,hA,ha,hp⟩ := h
    exact ⟨x,A,hA,ha,Or.inl hp⟩
  · exact ⟨t,Q,hQ,⟨fun _ hi => hi,fun _ hi => hi⟩,
      Or.inr (fun x A hA ha hp => h ⟨x,A,hA,ha,hp⟩)⟩

theorem decide (hU : Proper E w (fun a => E a U))
    (hnode : ∀ x, E x S → IsFiniteSequence E x w)
    (hQ : IsTree E w U S t Q) (hQT : Subset E Q T) (hr : RegularCode hz w U S r)
    (hpos : ConstantLevels E w U S t T Q (Pos hz r))
    (hneg : ConstantLevels E w U S t T Q (Neg hz w U S r)) :
    Pos hz r t Q ∨ Neg hz w U S r t Q := by
  obtain ⟨x,A,hA,ha,hp|hn⟩ := deciding_extension hz hQ r
  · exact Or.inl (hr.regular t Q hQ
      (dense_answer hz hU hnode hQ hQT hr.downward hpos hA ha hp))
  · have down : Downward E w U S (Neg hz w U S r) :=
      fun _ _ _ _ _ _ h hn y Y hY hy => hn _ _ hY (stronger_trans hy h)
    right
    intro b B hB hb hpos'
    obtain ⟨z,Z,hZ,hbz,hn'⟩ := dense_answer hz hU hnode hQ hQT down hneg hA ha hn b B hB hb
    exact hn' z Z hZ ⟨fun _ hi => hi,fun _ hi => hi⟩
      (hr.downward b B z Z hB hZ hbz hpos')

end Three

/-- Lemma 6 with the actual ground functions D → 3 as colors. One thinned
tree decides all entries. Separation collects the positive answers. -/
theorem uniform_three {f B : M} (hU : Proper E w (fun a => E a U))
    (hc : ∀ g, IsFunction E g (omega hz) U → ∃ a, E a U ∧ ∀ n b, Rel E g n b → Subset E a b)
    (hm : ∀ g, IsFunction E g w (power hz D) →
      ∃ c a, E c (power hz D) ∧ E a U ∧ ∀ x, E x a → Rel E g x c)
    (hT : IsTree E w U (finiteSequences hz w) t T) (hf : IsFunction E f D B)
    (hreg : ∀ d r, E d D → Rel E f d r → RegularCode hz w U (finiteSequences hz w) r) :
    ∃ Q Y, IsTree E w U (finiteSequences hz w) t Q ∧ Subset E Q T ∧
      Decides hz w U (finiteSequences hz w) D f t Q Y := by
  obtain ⟨Q,hQ,hQT,hlevels⟩ := Three.thin_colors hz hU hc hm hT hf hreg
  obtain ⟨Y,hYD,hY⟩ := decision_set hz D f t Q
  refine ⟨Q,Y,hQ,hQT,hYD,?_⟩
  intro d r hd hr
  have eq : E d Y ↔ E (orderedPair hz t Q) r := by
    constructor
    · intro h
      obtain ⟨_,r',hr',hpos⟩ := (hY d).mp h
      exact hf.1.2 d r' r hr' hr ▸ hpos
    · exact fun h => (hY d).mpr ⟨hd,r,hr,h⟩
  obtain ⟨hp,hn⟩ := hlevels d r hd hr
  have h := Three.decide hz hU (fun x hx => (mem_finiteSequences hz w x).mp hx)
    hQ hQT (hreg d r hd hr) hp hn
  exact ⟨eq,fun hy => h.resolve_left (fun h => hy (eq.mpr h))⟩

end Berkeley
