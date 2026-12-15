import Boffa.BerkeleyMeasure
import Boffa.BerkeleyThinning
import Boffa.InternalTreePureDecision

/-!
# Lemma 6. Uniform direct decision in an arbitrary ZF structure

We use the actual finite sequences, tree conditions and regular-open codes
of the model. It suffices to track the positive bit of the three-way color
in the paper. If a positive answer occurs anywhere below the thinned tree,
it is dense there by extending to a common level. Regularity then forces it.
The proof uses no internal choice of a family of deciding conditions.
-/
namespace Berkeley
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalFunctionUpdates InternalHistoryInvariant InternalFiniteSequences InternalOmega
  InternalOrdinals InternalFreeUltrafilter InternalRelationOperations InternalUltrafilterTrees
  InternalTreeGrafting InternalTreePureDecision
universe u
variable {M : Type u} {E : M → M → Prop}
variable {w U S t T D m n : M} (hz : ZFModel E)

private def reachAt : Formula 4 :=
  .implies (subsetAt 1 0) (.exists_ (.and (.member 0 4) (.and (subsetAt 3 0) (domainAt 1 0))))

private theorem reachAt_spec (n m t T : M) :
    Realize E reachAt (extend n (extend m (params2 t T))) ↔
      (Subset E m n → ∃ x, E x T ∧ Subset E t x ∧ IsDomain E n x) := by
  simp only [reachAt,Realize,realize_subsetAt,realize_exists,realize_and,realize_domainAt]
  rfl

/-- Arbitrary internal lengths above the stem are reachable. This induction
is first order and covers nonstandard finite lengths as well. -/
theorem reach_length (hU : Proper E w (fun x => E x U)) (hT : IsTree E w U S t T)
    (hm : IsDomain E m t) (hmω : E m (omega hz)) (hn : E n (omega hz)) (hle : Subset E m n) :
    ∃ x, E x T ∧ Subset E t x ∧ IsDomain E n x := by
  have aux : ∀ k, E k (omega hz) → Realize E reachAt (extend k (extend m (params2 t T))) := by
    apply omega_induction hz reachAt (extend m (params2 t T))
    · apply (reachAt_spec _ _ _ _).mpr
      intro h
      have eq : m = empty hz := empty_unique hz (fun x hx => mem_empty hz x (h x hx))
      exact ⟨t,hT.stem,fun _ z => z,eq ▸ hm⟩
    · intro k _ ih
      apply (reachAt_spec _ _ _ _).mpr
      intro h
      by_cases hkm : E k m
      · have hmO := natural_isOrdinal hz hmω
        have eq : m = succ hz k := by
          apply hz.extensionality
          intro x
          refine ⟨h x,?_⟩
          intro hx
          rcases (mem_succ hz x k).mp hx with hx|rfl
          · exact hmO.1 k hkm x hx
          · exact hkm
        exact ⟨t,hT.stem,fun _ z => z,eq ▸ hm⟩
      have hmk : Subset E m k := by
        intro x hx
        rcases (mem_succ hz x k).mp (h x hx) with hx'|rfl
        · exact hx'
        · exact (hkm hx).elim
      obtain ⟨x,hx,htx,hdom⟩ := (reachAt_spec k m t T).mp ih hmk
      obtain ⟨A,hAU,hA⟩ := hT.splits x hx htx
      obtain ⟨a,ha⟩ := hU.nonempty A hAU
      obtain ⟨_,y,hy,hxy⟩ := (hA a).mp ha
      refine ⟨y,hy,fun z hz' => append_subset hxy z (htx z hz'),?_⟩
      rw [(append_iff_update hz hdom).mp hxy]
      intro i
      constructor
      · intro hi
        rcases (mem_succ hz i k).mp hi with hi | rfl
        · obtain ⟨b,hb⟩ := (hdom i).mp hi
          exact ⟨b,(rel_update hz _ _ _ _ _).mpr (Or.inl hb)⟩
        · exact ⟨a,rel_update_at hz _ _ _⟩
      · rintro ⟨b,hb⟩
        apply (mem_succ hz i k).mpr
        rcases (rel_update hz _ _ _ _ _).mp hb with hb|hb
        · exact Or.inl ((hdom i).mpr ⟨b,hb⟩)
        · exact Or.inr hb.1
  exact (reachAt_spec n m t T).mp (aux n hn) hle

theorem lengthen_tree (hU : Proper E w (fun x => E x U)) (hT : IsTree E w U S t T)
    (hnode : ∀ x, E x S → IsFiniteSequence E x w) (hm : IsDomain E m t)
    (hmω : E m (omega hz)) (hn : E n (omega hz)) (hle : Subset E m n) :
    ∃ x P, IsTree E w U S x P ∧ Stronger E x P t T ∧ IsDomain E n x := by
  obtain ⟨x,hx,htx,hdom⟩ := reach_length hz hU hT hm hmω hn hle
  obtain ⟨P,hP,hP'⟩ := exists_cone hz hT hx htx hnode
  exact ⟨x,P,hP,⟨htx,fun z h => ((hP' z).mp h).1⟩,hdom⟩

include hz in
theorem common_length {s P : M} (hU : Proper E w (fun x => E x U))
    (hnode : ∀ x, E x S → IsFiniteSequence E x w)
    (hT : IsTree E w U S t T) (hP : IsTree E w U S s P) :
    ∃ x X y Y n, IsTree E w U S x X ∧ IsTree E w U S y Y ∧
      Stronger E x X t T ∧ Stronger E y Y s P ∧ IsDomain E n x ∧ IsDomain E n y := by
  obtain ⟨m,hm,hmt⟩ := (finiteSequence_iff hz t w).mp (hnode t (hT.typed t hT.stem))
  obtain ⟨n,hn,hns⟩ := (finiteSequence_iff hz s w).mp (hnode s (hP.typed s hP.stem))
  have dt := function_domain hz hmt
  have ds := function_domain hz hns
  have rt : Stronger E t T t T := ⟨fun _ h => h,fun _ h => h⟩
  have rs : Stronger E s P s P := ⟨fun _ h => h,fun _ h => h⟩
  rcases ordinal_trichotomy hz (natural_isOrdinal hz hm) (natural_isOrdinal hz hn) with h|rfl|h
  · obtain ⟨x,X,hX,hx,dx⟩ := lengthen_tree hz hU hT hnode dt hm hn
      ((natural_isOrdinal hz hn).1 m h)
    exact ⟨x,X,s,P,n,hX,hP,hx,rs,dx,ds⟩
  · exact ⟨t,T,s,P,m,hT,hP,rt,rs,dt,ds⟩
  · obtain ⟨y,Y,hY,hy,dy⟩ := lengthen_tree hz hU hP hnode ds hn hm
      ((natural_isOrdinal hz hm).1 n h)
    exact ⟨t,T,y,Y,m,hT,hY,rt,hy,dt,dy⟩

/-- One bit of the level coloring. -/
def Possible (hz : ZFModel E) (w U S d x : M) : Prop :=
  ∃ P, IsTree E w U S x P ∧ E (orderedPair hz x P) d

/-- A positive value somewhere below a homogeneous tree is dense below
that tree. A common length and one intersection suffice. -/
theorem decision_of_homogeneous {d : M} (hU : Proper E w (fun x => E x U))
    (hnode : ∀ x, E x S → IsFiniteSequence E x w)
    (hT : IsTree E w U S t T) (hd : RegularCode hz w U S d)
    (hom : ∀ x y n, E x T → E y T → Subset E t x → Subset E t y →
      IsDomain E n x → IsDomain E n y → Possible hz w U S d x → Possible hz w U S d y)
    {a A : M} (hA : IsTree E w U S a A) (ha : Stronger E a A t T)
    (hpos : E (orderedPair hz a A) d) : E (orderedPair hz t T) d := by
  apply hd.regular t T hT
  intro b B hB hb
  obtain ⟨x,X,y,Y,n,hX,hY,hx,hy,dx,dy⟩ := common_length hz hU hnode hA hB
  have hx' := stronger_trans hx ha
  have hy' := stronger_trans hy hb
  obtain ⟨Z,hZ,hpos'⟩ := hom x y n (hx'.2 x hX.stem) (hy'.2 y hY.stem) hx'.1 hy'.1
    dx dy ⟨X,hX,hd.downward _ _ _ _ hA hX hx hpos⟩
  obtain ⟨R,hR⟩ := exists_meet hz Y Z
  have hr := tree_intersection hz hU hY hZ hR hnode
  exact ⟨y,R,hr,⟨hy.1,fun z hz' => hy.2 z ((hR z).mp hz').1⟩,
    hd.downward _ _ _ _ hZ hr ⟨fun _ h => h,fun z hz' => ((hR z).mp hz').2⟩ hpos'⟩

private def bitAt {k} (w U S f d x : Fin k) : Formula k :=
  .exists_ (.and (relAt f.succ d.succ 0) (.exists_ (.and
    (treeAt w.succ.succ U.succ.succ S.succ.succ x.succ.succ 0)
    (relAt 1 x.succ.succ 0))))

private theorem bitAt_spec {k} (w U S f d x : Fin k) (a : Fin k → M) :
    Realize E (bitAt w U S f d x) a ↔
      ∃ r, Rel E (a f) (a d) r ∧ Possible hz (a w) (a U) (a S) r (a x) := by
  simp only [bitAt,realize_exists,realize_and,realize_relAt,realize_treeAt,Possible,
    rel_iff_mem_orderedPair hz]
  rfl

/-- Separated sets of positive bits, collected into a function by a
bounded graph construction. The color space is the ground power set of D. -/
theorem decision_colors (w U S D f : M) :
    ∃ F, IsFunction E F S (power hz D) ∧
      ∀ x Y, Rel E F x Y → ∀ d, E d Y ↔ E d D ∧ ∃ r, Rel E f d r ∧ Possible hz w U S r x := by
  let φ : Formula 7 :=
    .all (.iff (.member 0 2) (.and (.member 0 6) (bitAt 3 4 5 7 0 1)))
  let a := extend w (extend U (extend S (params2 D f)))
  have spec (x Y : M) : Realize E φ (extend x (extend Y a)) ↔
      ∀ d, E d Y ↔ E d D ∧ ∃ r, Rel E f d r ∧ Possible hz w U S r x := by
    simp only [φ,Realize,realize_iff,realize_and,bitAt_spec hz]
    rfl
  refine ⟨graph hz φ a S (power hz D),?_,fun x Y h => (spec x Y).mp
    ((rel_graph hz φ a S (power hz D) x Y).mp h).2.2⟩
  apply graph_function hz φ a S (power hz D)
  · intro x Y Z _ _ _ hy hz'
    exact hz.extensionality Y Z (fun d => ((spec x Y).mp hy d).trans ((spec x Z).mp hz' d).symm)
  · intro x _
    obtain ⟨Y,hY⟩ := hz.separation 5 (bitAt 1 2 3 4 0 5) (extend w (extend U
      (extend S (params2 f x)))) D
    refine ⟨Y,(mem_power hz Y D).mpr (fun d h => ((hY d).mp h).1),(spec x Y).mpr ?_⟩
    intro d
    rw [hY d,bitAt_spec hz]
    rfl

def Thin (hz : ZFModel E) (w U S t T D : M) : Prop :=
  ∀ F, IsFunction E F S (power hz D) →
    ∃ Q, IsTree E w U S t Q ∧ Subset E Q T ∧
      ∀ x y n X Y, E x Q → E y Q → Subset E t x → Subset E t y →
        IsDomain E n x → IsDomain E n y → Rel E F x X → Rel E F y Y → X = Y

/-- Assemble a single ground subset from the positive decisions. -/
theorem decision_set (D f t Q : M) :
    ∃ Y, Subset E Y D ∧ ∀ d, E d Y ↔ E d D ∧
      ∃ r, Rel E f d r ∧ E (orderedPair hz t Q) r := by
  let φ : Formula 4 := .exists_ (.and (relAt 2 1 0) (relAt 0 3 4))
  obtain ⟨Y,hY⟩ := hz.separation 3 φ (extend f (params2 t Q)) D
  refine ⟨Y,fun x hx => ((hY x).mp hx).1,?_⟩
  intro d
  rw [hY d]
  simp only [φ,realize_exists,realize_and,realize_relAt,rel_iff_mem_orderedPair hz]
  rfl

/-- Each internal d-indexed regular code is either forced at the one
refinement Q or remains false at every stronger condition. -/
def Decides (hz : ZFModel E) (w U S D f t Q Y : M) : Prop :=
  Subset E Y D ∧ ∀ d r, E d D → Rel E f d r →
    (E d Y ↔ E (orderedPair hz t Q) r) ∧
    (¬ E d Y → ∀ x X, IsTree E w U S x X → Stronger E x X t Q → ¬ E (orderedPair hz x X) r)

theorem direct_of_thin (hU : Proper E w (fun x => E x U))
    (hnode : ∀ x, E x S → IsFiniteSequence E x w)
    (hthin : Thin hz w U S t T D)
    {f : M} (hf : IsFunctional E f)
    (hreg : ∀ d r, E d D → Rel E f d r → RegularCode hz w U S r) :
    ∃ Q Y, IsTree E w U S t Q ∧ Subset E Q T ∧ Decides hz w U S D f t Q Y := by
  obtain ⟨F,hF,hbit⟩ := decision_colors hz w U S D f
  obtain ⟨Q,hQ,hQT,hhom⟩ := hthin F hF
  obtain ⟨Y,hYD,hY⟩ := decision_set hz D f t Q
  refine ⟨Q,Y,hQ,hQT,hYD,?_⟩
  intro d r hd hr
  have eq : E d Y ↔ E (orderedPair hz t Q) r := by
    constructor
    · intro h
      obtain ⟨_,r',hr',hpos⟩ := (hY d).mp h
      exact hf d r' r hr' hr ▸ hpos
    · exact fun h => (hY d).mpr ⟨hd,r,hr,h⟩
  refine ⟨eq,?_⟩
  intro hn a A hA ha hpos
  apply hn
  apply eq.mpr
  refine decision_of_homogeneous hz hU hnode hQ (hreg d r hd hr) ?_ hA ha hpos
  intro x y n hx hy htx hty dx dy h
  obtain ⟨X,hX⟩ := hF.2 x (hQ.typed x hx)
  obtain ⟨Z,hZ⟩ := hF.2 y (hQ.typed y hy)
  have eq' := hhom x y n X Z hx hy htx hty dx dy hX hZ
  have hdX := (hbit x X hX d).mpr ⟨hd,r,hr,h⟩
  obtain ⟨_,r',hr',h'⟩ := (hbit y Z hZ d).mp (eq' ▸ hdX)
  exact hf d r' r hr' hr ▸ h'

open InternalFormulaCodes

private def indicatorAt {n} (d v X one zero : Fin n) : Formula n :=
  .or (.and (.member d X) (.equal v one)) (.and (.neg (.member d X)) (.equal v zero))

private theorem indicatorAt_spec {n} (d v X one zero : Fin n) (a : Fin n → M) :
    Realize E (indicatorAt d v X one zero) a ↔
    ((E (a d) (a X) ∧ a v = a one) ∨ (¬ E (a d) (a X) ∧ a v = a zero)) := by
  simp only [indicatorAt,realize_or,realize_and,realize_neg,Realize]

/-- Internally code a subset of D by a function into three. -/
theorem indicator_injection {C : M} (hC : ∀ f, E f C ↔ IsFunction E f D (numeral hz 3)) :
    ∃ g, IsInjection E g (power hz D) C := by
  let one := numeral hz 1
  let zero := numeral hz 0
  have h1 : E one (numeral hz 3) := (mem_succ hz _ _).mpr
    (Or.inl ((mem_succ hz _ _).mpr (Or.inr rfl)))
  have h0 : E zero (numeral hz 3) := (mem_succ hz _ _).mpr (Or.inl
    ((mem_succ hz _ _).mpr (Or.inl ((mem_succ hz _ _).mpr (Or.inr rfl)))))
  have h10 : one ≠ zero := fun h => absurd (numeral_injective hz h) (by decide)
  let φ : Formula 5 := .all (.all (.iff (relAt 3 1 0)
    (.and (.member 1 4) (indicatorAt 1 0 2 5 6))))
  let env := extend D (params2 one zero)
  have hs (X g : M) : Realize E φ (extend X (extend g env)) ↔
      ∀ d v, Rel E g d v ↔ E d D ∧
        ((E d X ∧ v = one) ∨ (¬ E d X ∧ v = zero)) := by
    simp only [φ,Realize,realize_iff,realize_and,realize_relAt,indicatorAt_spec]
    rfl
  refine ⟨graph hz φ env (power hz D) C,?_⟩
  apply graph_injection hz φ env
  · intro x y z _ hy hz' hxy hxz
    apply graph_ext hz ((hC y).mp hy).1.1 ((hC z).mp hz').1.1
    exact fun d v => ((hs x y).mp hxy d v).trans ((hs x z).mp hxz d v).symm
  · intro X _
    let p : Formula 5 := indicatorAt 0 1 2 3 4
    let a := extend X (params2 one zero)
    have hp (d v : M) : Realize E p (extend d (extend v a)) ↔
        ((E d X ∧ v = one) ∨ (¬ E d X ∧ v = zero)) :=
      indicatorAt_spec 0 1 2 3 4 _
    refine ⟨graph hz p a D (numeral hz 3), (hC _).mpr ?_,(hs _ _).mpr ?_⟩
    · apply graph_function hz p a
      · intro d y z _ _ _ hy hz'
        rcases (hp _ _).mp hy with ⟨h,rfl⟩|⟨h,rfl⟩ <;>
          rcases (hp _ _).mp hz' with ⟨k,rfl⟩|⟨k,rfl⟩ <;> first | rfl | contradiction
      · intro d _
        by_cases h : E d X
        · exact ⟨one,h1,(hp _ _).mpr (Or.inl ⟨h,rfl⟩)⟩
        · exact ⟨zero,h0,(hp _ _).mpr (Or.inr ⟨h,rfl⟩)⟩
    · intro d v
      rw [rel_graph hz, hp]
      refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2⟩⟩
      rcases h.2 with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact h1
      · exact h0
  · intro X Y g hx hy _ hX hY
    apply hz.extensionality
    intro d
    have eq := ((hs X g).mp hX d one).symm.trans ((hs Y g).mp hY d one)
    simp only [h10, and_false, or_false, and_true] at eq
    exact ⟨fun h => (eq.mp ⟨(mem_power hz _ _).mp hx d h,h⟩).2,
      fun h => (eq.mpr ⟨(mem_power hz _ _).mp hy d h,h⟩).2⟩

/-- The larger cardinal's color bound includes the positive-bit vectors. -/
theorem power_homogeneous {C : M}
    (hC : ∀ f, E f C ↔ IsFunction E f D (numeral hz 3))
    (hU : Derived E hz w C U) (f : M) (hf : IsFunction E f w (power hz D)) :
    ∃ c a, E c (power hz D) ∧ E a U ∧ ∀ x, E x a → Rel E f x c := by
  obtain ⟨g,hg⟩ := indicator_injection hz hC
  obtain ⟨z,a,_,ha,h⟩ := hU.homogeneous _ (function_compose hz hf hg.1)
  obtain ⟨x,hx⟩ := hU.free.proper.nonempty a ha
  obtain ⟨c,hc,hcz⟩ := (rel_compose hz hf.1.1 hg.1.1.1 x z).mp (h x hx)
  refine ⟨c,a,(rel_typed hz hf.1.1 hc).2,ha,?_⟩
  intro y hy
  obtain ⟨d,hd,hdz⟩ := (rel_compose hz hf.1.1 hg.1.1.1 y z).mp (h y hy)
  exact hg.2 d c z hdz hcz ▸ hd

/-- Internal simultaneous direct decision for any measure satisfying the
three closure hypotheses, in particular for measures on vectors. -/
theorem uniform_internal {f B : M} (hU : Proper E w (fun a => E a U))
    (hc : ∀ g, IsFunction E g (omega hz) U → ∃ a, E a U ∧ ∀ n b, Rel E g n b → Subset E a b)
    (hm : ∀ g, IsFunction E g w (power hz D) →
      ∃ c a, E c (power hz D) ∧ E a U ∧ ∀ x, E x a → Rel E g x c)
    (hT : IsTree E w U (finiteSequences hz w) t T) (hf : IsFunction E f D B)
    (hreg : ∀ d r, E d D → Rel E f d r → RegularCode hz w U (finiteSequences hz w) r) :
    ∃ Q Y, IsTree E w U (finiteSequences hz w) t Q ∧ Subset E Q T ∧
      Decides hz w U (finiteSequences hz w) D f t Q Y :=
  direct_of_thin hz hU (fun x hx => (mem_finiteSequences hz w x).mp hx)
    (thin hz hU hc hm hT) hf.1.2 hreg

/-- The single-coordinate instance, discharged by the internal seed measure
of Lemma 3. Neither ambient countable completeness nor ground Choice enters. -/
theorem internal_direct {C f B : M}
    (hC : ∀ g, E g C ↔ IsFunction E g D (numeral hz 3)) (hU : Derived E hz w C U)
    (hT : IsTree E w U (finiteSequences hz w) t T) (hf : IsFunction E f D B)
    (hreg : ∀ d r, E d D → Rel E f d r → RegularCode hz w U (finiteSequences hz w) r) :
    ∃ Q Y, IsTree E w U (finiteSequences hz w) t Q ∧ Subset E Q T ∧
      Decides hz w U (finiteSequences hz w) D f t Q Y :=
  uniform_internal hz hU.free.proper hU.complete (power_homogeneous hz hC hU) hT hf hreg

end Berkeley
