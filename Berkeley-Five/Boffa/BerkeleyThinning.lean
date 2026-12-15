import Boffa.BerkeleyEmbeddings
import Boffa.InternalTreePruning

/-!
# Internal level thinning (Section 5, Lemma 6)

Iterate the backwards coloring operation on the full sequence space.
The color propagated n+1 times at x agrees with the color propagated n
times at almost every child. Intersect the countably many canonical
agreement sets at x before pruning the tree. This implements the backward
marking for every depth at once. All sequences and intersections are coded
in the ground structure, even when its natural numbers are nonstandard.
-/
namespace Berkeley
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalFunctionUpdates InternalHistoryInvariant InternalFreeUltrafilter
  InternalUltrafilterTrees InternalTreePruning InternalFunctionRestrictions

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hz : ZFModel E) {w U t T C H F S : M}

namespace Thinning

include hz in
theorem append_unique {x a y z : M} (hy : Append E x a y) (hz' : Append E x a z) : y = z := by
  have h := hy
  obtain ⟨n,hn,_⟩ := h
  exact ((append_iff_update hz hn).mp hy).trans ((append_iff_update hz hn).mp hz').symm

include hz in
theorem can_append {x a : M} (hx : IsFiniteSequence E x w) (ha : E a w) :
    ∃ y, IsFiniteSequence E y w ∧ Append E x a y := by
  obtain ⟨n,hn,hf⟩ := (finiteSequence_iff hz _ _).mp hx
  have hd := function_domain hz hf
  have hsub : Subset E n (succ hz n) := fun i hi => (mem_succ hz i n).mpr (.inl hi)
  refine ⟨update hz x n a,(finiteSequence_iff hz _ _).mpr
    ⟨succ hz n,succ_mem_omega hz hn,?_,?_⟩,(append_iff_update hz hd).mpr rfl⟩
  · exact partialFunction_update hz (partialFunction_mono hf.1 hsub (fun _ h => h))
      ((mem_succ hz n n).mpr (.inr rfl)) ha (fun h => not_mem_self hz n ((hd n).mpr h))
  · intro i hi
    exact (isDomain_update hz hd n a i).mp hi

def childAt {n} (x a f c : Fin n) : Formula n :=
  .exists_ (.and (appendAt x.succ a.succ 0) (relAt f.succ 0 c.succ))

theorem child_spec {n} (x a f c : Fin n) (b : Fin n → M) :
    Realize E (childAt x a f c) b ↔
      ∃ y, Append E (b x) (b a) y ∧ Rel E (b f) y (b c) := by
  simp only [childAt,realize_exists,realize_and,realize_appendAt,realize_relAt]
  rfl

def Major (E : M → M → Prop) (U f x c : M) : Prop :=
  ∃ A, E A U ∧ ∀ a, E a A → ∃ y, Append E x a y ∧ Rel E f y c

def majorAt {n} (U f x c : Fin n) : Formula n :=
  .exists_ (.and (.member 0 U.succ) (.all (.implies (.member 0 1)
    (childAt x.succ.succ 0 f.succ.succ c.succ.succ))))

theorem major_spec {n} (U f x c : Fin n) (b : Fin n → M) :
    Realize E (majorAt U f x c) b ↔ Major E (b U) (b f) (b x) (b c) := by
  simp only [majorAt,Major,realize_exists,realize_and,Realize,child_spec]
  rfl

include hz in
theorem major_unique (hU : Proper E w (fun a => E a U)) {f x c d : M}
    (hf : IsFunctional E f) (hc : Major E U f x c) (hd : Major E U f x d) : c = d := by
  obtain ⟨A,hA,hac⟩ := hc
  obtain ⟨B,hB,hbd⟩ := hd
  obtain ⟨D,hD,hDA,hDB⟩ := hU.refineBoth A B hA hB
  obtain ⟨a,ha⟩ := hU.nonempty D hD
  obtain ⟨y,hy,hyc⟩ := hac a (hDA _ ha)
  obtain ⟨z,hz',hzd⟩ := hbd a (hDB _ ha)
  obtain rfl := append_unique hz hy hz'
  exact hf _ _ _ hyc hzd

theorem major_exists
    (hmon : ∀ f, IsFunction E f w C → ∃ c a, E c C ∧ E a U ∧ ∀ x, E x a → Rel E f x c)
    {f x : M} (hf : IsFunction E f (finiteSequences hz w) C) (hx : IsFiniteSequence E x w) :
    ∃ c, E c C ∧ Major E U f x c := by
  let p : Formula 4 := childAt 2 0 3 1
  have hd (a c : M) : Realize E p (extend a (extend c (params2 x f))) ↔
      ∃ y, Append E x a y ∧ Rel E f y c := child_spec 2 0 3 1 _
  have hg : IsFunction E (graph hz p (params2 x f) w C) w C := by
    apply graph_function hz
    · intro a c d _ _ _ hc hd'
      obtain ⟨y,hy,hyc⟩ := (hd _ _).mp hc
      obtain ⟨z,hz',hzd⟩ := (hd _ _).mp hd'
      obtain rfl := append_unique hz hy hz'
      exact hf.1.2 _ _ _ hyc hzd
    · intro a ha
      obtain ⟨y,hy,happ⟩ := can_append hz hx ha
      obtain ⟨c,hc⟩ := hf.2 _ ((mem_finiteSequences hz w y).mpr hy)
      exact ⟨c,(rel_typed hz hf.1.1 hc).2,(hd a c).mpr ⟨y,happ,hc⟩⟩
  obtain ⟨c,A,hc,hA,hcA⟩ := hmon _ hg
  exact ⟨c,hc,A,hA,fun a ha => (hd a c).mp
    (((rel_graph hz p _ _ _ _ _).mp (hcA a ha)).2.2)⟩

def propagate : Formula 3 :=
  .all (.all (.implies (relAt 3 1 0) (majorAt 4 2 1 0)))

theorem propagate_spec (f g U : M) :
    Realize E propagate (extend f (params2 g U)) ↔
      ∀ x c, Rel E g x c → Major E U f x c := by
  simp only [propagate,Realize,realize_relAt,major_spec]
  rfl

theorem propagation (hU : Proper E w (fun a => E a U))
    (hmon : ∀ f, IsFunction E f w C → ∃ c a, E c C ∧ E a U ∧ ∀ x, E x a → Rel E f x c)
    (hF : IsFunction E F (finiteSequences hz w) C) :
    ∃ H, IsFunctional E H ∧ Rel E H (empty hz) F ∧
      (∀ i, E i (omega hz) → ∃ f, Rel E H i f ∧ IsFunction E f (finiteSequences hz w) C) ∧
      ∀ i f g, E i (omega hz) → Rel E H i f → Rel E H (succ hz i) g →
        ∀ x c, Rel E g x c → Major E U f x c := by
  let S := finiteSequences hz w
  obtain ⟨P,hP⟩ := hz.separation 2 functionFormula (params2 S C) (power hz (product hz S C))
  have hmem (f : M) : E f P ↔ IsFunction E f S C := by
    rw [hP f,realize_functionFormula,mem_power hz,← relation_iff_subset_product hz]
    exact ⟨fun h => h.2,fun h => ⟨h.1.1,h⟩⟩
  let p : Formula 4 := majorAt 2 3 0 1
  have hs (x c f : M) : Realize E p (extend x (extend c (params2 U f))) ↔ Major E U f x c :=
    major_spec 2 3 0 1 _
  let u := extend U Fin.elim0
  let L := graph hz propagate u P P
  have spec (f g : M) : Rel E L f g ↔ E f P ∧ E g P ∧
      ∀ x c, Rel E g x c → Major E U f x c :=
    (rel_graph hz propagate u P P f g).trans (and_congr_right fun _ =>
      and_congr_right fun _ => propagate_spec f g U)
  have hL : IsFunction E L P P := by
    apply graph_function_of_unique hz
    intro f hf
    have hff := (hmem f).mp hf
    let g := graph hz p (params2 U f) S C
    have hg : IsFunction E g S C := by
      apply graph_function hz
      · intro x c d _ _ _ hc hd
        exact major_unique hz hU hff.1.2 ((hs _ _ _).mp hc) ((hs _ _ _).mp hd)
      · intro x hx
        obtain ⟨c,hc,hm⟩ := major_exists hz hmon hff ((mem_finiteSequences hz _ _).mp hx)
        exact ⟨c,hc,(hs x c f).mpr hm⟩
    refine ⟨g,⟨(hmem g).mpr hg,(propagate_spec f g U).mpr ?_⟩,?_⟩
    · intro x c hc
      exact (hs x c f).mp ((rel_graph hz p _ _ _ _ _).mp hc).2.2
    · rintro k ⟨hk,hprop⟩
      have hkk := (hmem k).mp hk
      apply graph_ext hz hkk.1.1 hg.1.1
      intro x c
      have hk' := (propagate_spec f k U).mp hprop
      constructor
      · intro hc
        obtain ⟨hx,hcC⟩ := rel_typed hz hkk.1.1 hc
        exact (rel_graph hz p _ _ _ _ _).mpr ⟨hx,hcC,(hs x c f).mpr (hk' _ _ hc)⟩
      · intro hc
        obtain ⟨d,hd⟩ := hkk.2 x (rel_typed hz hg.1.1 hc).1
        have hmc := (hs x c f).mp ((rel_graph hz p _ _ _ _ _).mp hc).2.2
        exact major_unique hz hU hff.1.2 (hk' _ _ hd) hmc ▸ hd
  obtain ⟨H,hH,h0,hnext⟩ := orbit_of_total hz hL.1.2
    (fun f hf => by
      obtain ⟨g,hg⟩ := hL.2 f hf
      exact ⟨g,(rel_typed hz hL.1.1 hg).2,hg⟩) ((hmem F).mpr hF)
  refine ⟨H,hH.1.2,h0,?_,fun i f g hi hf hg => ((spec f g).mp (hnext i f g hi hf hg)).2.2⟩
  intro i hi
  obtain ⟨f,hf⟩ := hH.2 i hi
  exact ⟨f,hf,(hmem f).mp (rel_typed hz hH.1.1 hf).2⟩

def Agree (E : M → M → Prop) (H i x a : M) : Prop :=
  ∃ k f g c, IsSuccessor E k i ∧ Rel E H i f ∧ Rel E H k g ∧ Rel E g x c ∧
    ∃ y, Append E x a y ∧ Rel E f y c

def agreeFormula : Formula 4 :=
  .exists_ <| .exists_ <| .exists_ <| .exists_ <|
    .and (successorAt 3 5) <| .and (relAt 4 5 2) <| .and (relAt 4 3 1) <|
    .and (relAt 1 6 0) (childAt 6 7 2 0)

theorem agree_spec (b : Fin 4 → M) :
    Realize E agreeFormula b ↔ Agree E (b 0) (b 1) (b 2) (b 3) := by
  simp only [Agree,agreeFormula,realize_exists,realize_and,realize_successorAt,realize_relAt,child_spec]
  rfl

def agreeAt {n} (H i x a : Fin n) : Formula n :=
  agreeFormula.rename (Fin.cases H (Fin.cases i (Fin.cases x (fun _ => a))))

theorem agreeAt_spec {n} (H i x a : Fin n) (b : Fin n → M) :
    Realize E (agreeAt H i x a) b ↔ Agree E (b H) (b i) (b x) (b a) := by
  rw [agreeAt,realize_rename,agree_spec]
  rfl

/-- The countable family of agreement sets at x is a single internal graph.
There is no appeal to countable choice. -/
theorem simultaneously (hU : Proper E w (fun a => E a U))
    (hcomplete : ∀ f, IsFunction E f (omega hz) U →
      ∃ a, E a U ∧ ∀ n b, Rel E f n b → Subset E a b)
    (htot : ∀ i, E i (omega hz) → ∃ f, Rel E H i f ∧ IsFunction E f S C)
    (hnext : ∀ i f g, E i (omega hz) → Rel E H i f → Rel E H (succ hz i) g →
      ∀ x c, Rel E g x c → Major E U f x c) {x : M} (hx : E x S) :
    ∃ A, E A U ∧ ∀ a, E a A → ∀ i, E i (omega hz) → Agree E H i x a := by
  let p : Formula 5 := .all <| .iff (.member 0 2) <|
    .and (.member 0 3) (agreeAt 4 1 5 0)
  let b := extend w (params2 H x)
  have spec (i B : M) : Realize E p (extend i (extend B b)) ↔
      ∀ a, E a B ↔ E a w ∧ Agree E H i x a := by
    simp only [p,Realize,realize_iff,realize_and,agreeAt_spec]
    rfl
  let L := graph hz p b (omega hz) U
  have hL : IsFunction E L (omega hz) U := by
    apply graph_function_of_unique hz
    intro i hi
    obtain ⟨f,hf,_⟩ := htot i hi
    obtain ⟨g,hg,hgg⟩ := htot _ (succ_mem_omega hz hi)
    obtain ⟨c,hc⟩ := hgg.2 x hx
    obtain ⟨A,hA,ha⟩ := hnext i f g hi hf hg x c hc
    obtain ⟨B,hB⟩ := hz.separation 3 (agreeAt 1 2 3 0) (extend H (params2 i x)) w
    have hB' : ∀ a, E a B ↔ E a w ∧ Agree E H i x a := fun a =>
      (hB a).trans (and_congr_right fun _ => agreeAt_spec 1 2 3 0 _)
    refine ⟨B,⟨hU.upward A B hA ?_ (fun a h => ((hB' a).mp h).1),(spec i B).mpr hB'⟩,?_⟩
    · intro a haa
      exact (hB' a).mpr ⟨hU.typed _ hA _ haa,_,f,g,c,
        (isSuccessor_iff hz _ _).mpr rfl,hf,hg,hc,ha a haa⟩
    · intro D hD
      exact hz.extensionality D B (fun a => ((spec i D).mp hD.2 a).trans (hB' a).symm)
  obtain ⟨A,hA,hsub⟩ := hcomplete L hL
  refine ⟨A,hA,?_⟩
  intro a ha i hi
  obtain ⟨B,hB⟩ := hL.2 i hi
  exact (((spec i B).mp ((rel_graph hz p _ _ _ _ _).mp hB).2.2 a).mp (hsub i B hB a ha)).2

def Path (E : M → M → Prop) (T t H N z : M) : Prop :=
  ∀ x y a, E x T → E y T → Subset E t x → Subset E y z → Append E x a y →
    ∀ i, E i N → Agree E H i x a

def pathFormula : Formula 5 :=
  .all <| .all <| .all <| .implies (.member 2 4) <| .implies (.member 1 4) <|
    .implies (subsetAt 5 2) <| .implies (subsetAt 1 3) <| .implies (appendAt 2 0 1) <|
    .all <| .implies (.member 0 8) (agreeAt 7 0 3 1)

theorem path_spec (b : Fin 5 → M) :
    Realize E pathFormula b ↔ Path E (b 1) (b 2) (b 3) (b 4) (b 0) := by
  simp only [pathFormula,Path,Realize,realize_subsetAt,realize_appendAt,agreeAt_spec]
  rfl

include hz in
theorem proper_append {x a y : M} (h : Append E x a y) : ¬ Subset E y x := by
  intro hy
  obtain ⟨n,hn,happ⟩ := h
  exact not_mem_self hz n ((hn n).mpr
    ⟨a,(rel_iff_mem_orderedPair hz _ _ _).mpr
      (hy _ ((happ _).mpr (.inr ((isOrderedPair_iff hz _ _ _).mpr rfl))))⟩)

theorem incl_append {x a y : M} (h : Append E x a y) : Subset E x y := by
  obtain ⟨_,_,h⟩ := h
  exact fun p hp => (h p).mpr (.inl hp)

include hz in
theorem same_edge {x a y z b : M} (hx : IsFiniteSequence E x w)
    (hz' : IsFiniteSequence E z w) (hy : IsFiniteSequence E y w)
    (hxy : Append E x a y) (hzy : Append E z b y) : x = z ∧ a = b := by
  have hxe := incl_append hxy
  have hze := incl_append hzy
  have eq : x = z := by
    rcases prefixes_comparable hz hx hz' hy hxe hze with hxz|hzx
    · rcases no_intermediate hz hxy hxz hze with h|h
      · exact h.symm
      · exact (proper_append hz hzy (by rw [h]; exact fun _ h => h)).elim
    · rcases no_intermediate hz hzy hzx hxe with h|h
      · exact h
      · exact (proper_append hz hxy (by rw [h]; exact fun _ h => h)).elim
  subst z
  obtain ⟨n,_,hf⟩ := hx
  obtain ⟨_,_,hg⟩ := hy
  have hd := function_domain hz hf
  refine ⟨rfl,hg.1.2 n a b ?_ ?_⟩
  · rw [(append_iff_update hz hd).mp hxy]
    exact rel_update_at hz _ _ _
  · rw [(append_iff_update hz hd).mp hzy]
    exact rel_update_at hz _ _ _

theorem prune (hU : Proper E w (fun a => E a U))
    (hT : IsTree E w U (finiteSequences hz w) t T)
    (hgood : ∀ x, E x (finiteSequences hz w) →
      ∃ A, E A U ∧ ∀ a, E a A → ∀ i, E i (omega hz) → Agree E H i x a) :
    ∃ Q, IsTree E w U (finiteSequences hz w) t Q ∧ Subset E Q T ∧
      ∀ x y a, E x Q → E y Q → Subset E t x → Append E x a y →
        ∀ i, E i (omega hz) → Agree E H i x a := by
  obtain ⟨Q,hQ⟩ := hz.separation 4 pathFormula (extend T (extend t (params2 H (omega hz)))) T
  have spec (z : M) : E z Q ↔ E z T ∧ Path E T t H (omega hz) z :=
    (hQ z).trans (and_congr_right fun _ => path_spec _)
  have sub : Subset E Q T := fun z hz' => ((spec z).mp hz').1
  have seq := fun z (hz' : E z T) => (mem_finiteSequences hz _ _).mp (hT.typed z hz')
  refine ⟨Q,⟨fun z h => hT.typed z (sub _ h),?_,?_,fun z h => hT.comparable z (sub _ h),?_⟩,
    sub,fun x y a hx hy htx happ =>
      ((spec y).mp hy).2 x y a (sub _ hx) (sub _ hy) htx (fun _ h => h) happ⟩
  · apply (spec t).mpr
    refine ⟨hT.stem,?_⟩
    intro x y a _ _ htx hyt happ
    exact (proper_append hz happ (fun p h => htx _ (hyt p h))).elim
  · intro u v hu hv huv
    refine (spec u).mpr ⟨hT.initialSegments u v hu (sub _ hv) huv,?_⟩
    intro x y a hx hy htx hyu
    exact ((spec v).mp hv).2 x y a hx hy htx (fun p h => huv _ (hyu p h))
  · intro z hz' htz
    have hzT := sub z hz'
    obtain ⟨A,hA,hagree⟩ := hgood z (hT.typed z hzT)
    obtain ⟨B,hB,hspl⟩ := hT.splits z hzT htz
    obtain ⟨D,hD,hDA,hDB⟩ := hU.refineBoth A B hA hB
    obtain ⟨P,hP⟩ := exists_successor_set hz w Q z
    refine ⟨P,hU.upward D P hD ?_ (fun a h => ((hP a).mp h).1),hP⟩
    intro b hb
    obtain ⟨hbw,v,hv,happ⟩ := (hspl b).mp (hDB _ hb)
    refine (hP b).mpr ⟨hbw,v,(spec v).mpr ⟨hv,?_⟩,happ⟩
    intro x y a hx hy htx hyv hxy
    have old := ((spec z).mp hz').2 x y a hx hy htx
    rcases prefixes_comparable hz (seq y hy) (seq z hzT) (seq v hv) hyv (incl_append happ)
        with hyz|hzy
    · exact old hyz hxy
    · rcases no_intermediate hz happ hzy hyv with rfl|rfl
      · exact old (fun _ h => h) hxy
      · obtain ⟨rfl,rfl⟩ := same_edge hz (seq x hx) (seq z hzT) (seq y hy) hxy happ
        exact hagree _ (hDA _ hb)

def SameLevel (E : M → M → Prop) (n Q t H : M) : Prop :=
  ∀ x y i f c d, E x Q → E y Q → Subset E t x → Subset E t y →
    IsDomain E n x → IsDomain E n y → IsNatural E i → Rel E H i f →
    Rel E f x c → Rel E f y d → c = d

private def sameFormula : Formula 4 :=
  .all <| .all <| .all <| .all <| .all <| .all <|
    .implies (.member 5 7) <| .implies (.member 4 7) <|
    .implies (subsetAt 8 5) <| .implies (subsetAt 8 4) <|
    .implies (domainAt 6 5) <| .implies (domainAt 6 4) <|
    .implies (naturalFormula.rename (unaryVars 3)) <| .implies (relAt 9 3 2) <|
    .implies (relAt 2 5 1) <| .implies (relAt 2 4 0) (.equal 1 0)

private theorem same_spec (n Q t H : M) :
    Realize E sameFormula (extend n (extend Q (params2 t H))) ↔ SameLevel E n Q t H := by
  simp only [sameFormula,SameLevel,Realize,realize_subsetAt,realize_domainAt,realize_rename,
    realize_naturalFormula,realize_relAt]
  rfl

include hz in
theorem on_domain {x n : M} (hx : IsFiniteSequence E x w) (hd : IsDomain E n x) :
    IsFunction E x n w := by
  obtain ⟨k,_,hf⟩ := hx
  rw [domain_unique hz hd (function_domain hz hf)]
  exact hf

theorem parent {Q n x : M} (hQ : IsTree E w U (finiteSequences hz w) t Q)
    (hn : E n (omega hz)) (hx : E x Q) (hf : IsFunction E x (succ hz n) w)
    (htx : Subset E t x) (hne : t ≠ x) :
    ∃ u a, E u Q ∧ Subset E t u ∧ IsDomain E n u ∧ Append E u a x := by
  obtain ⟨a,ha⟩ := hf.2 n ((mem_succ hz n n).mpr (.inr rfl))
  let u := restrict hz x n
  have hu : IsFunction E u n w := restrict_function hz hf
    (fun i hi => (mem_succ hz i n).mpr (.inl hi))
  have hux := restrict_subset hz x n
  have huS : IsFiniteSequence E u w := (finiteSequence_iff hz _ _).mpr ⟨n,hn,hu⟩
  have hd := function_domain hz hu
  have happ := (append_iff_update hz hd).mpr (function_eq_update_restrict hz hf ha)
  refine ⟨u,a,hQ.initialSegments _ _ ((mem_finiteSequences hz _ _).mpr huS) hx hux,?_,hd,happ⟩
  have seq := fun z (hz' : E z Q) => (mem_finiteSequences hz _ _).mp (hQ.typed z hz')
  rcases prefixes_comparable hz (seq t hQ.stem) huS (seq x hx) htx hux with htu|hut
  · exact htu
  · rcases no_intermediate hz happ hut htx with h|h
    · exact h ▸ (fun _ hy => hy)
    · exact (hne h).elim

theorem move_up {x y i f g a c : M} (h : Agree E H i x a) (hH : IsFunctional E H)
    (hf : Rel E H i f) (hg : Rel E H (succ hz i) g) (hfun : IsFunctional E f)
    (hxy : Append E x a y) (hc : Rel E f y c) : Rel E g x c := by
  obtain ⟨k,f',g',d,hk,hf',hg',hd,z,hz',hzd⟩ := h
  rw [(isSuccessor_iff hz _ _).mp hk] at hg'
  rw [hH _ _ _ hg' hg] at hd
  rw [hH _ _ _ hf' hf,append_unique hz hz' hxy] at hzd
  exact hfun _ _ _ hzd hc ▸ hd

theorem same_levels {Q : M}
    (hQ : IsTree E w U (finiteSequences hz w) t Q)
    (hH : IsFunctional E H)
    (htot : ∀ i, E i (omega hz) → ∃ f, Rel E H i f ∧ IsFunction E f (finiteSequences hz w) C)
    (hgood : ∀ x y a, E x Q → E y Q → Subset E t x → Append E x a y →
        ∀ i, E i (omega hz) → Agree E H i x a) :
    ∀ n, E n (omega hz) → SameLevel E n Q t H := by
  have seq := fun z (hz' : E z Q) => (mem_finiteSequences hz _ _).mp (hQ.typed z hz')
  have funH {i f : M} (hi : IsNatural E i) (hf : Rel E H i f) : IsFunctional E f := by
    obtain ⟨g,hg,hg'⟩ := htot i ((mem_omega hz i).mpr hi)
    rw [hH _ _ _ hf hg]
    exact hg'.1.2
  have aux : ∀ n, E n (omega hz) →
      Realize E sameFormula (extend n (extend Q (params2 t H))) := by
    apply omega_induction hz sameFormula (extend Q (params2 t H))
    · rw [same_spec]
      intro x y i f c d hx hy _ _ hdx hdy hi hf hc hd
      have ex := (restrict_to_empty hz x).symm.trans
        (restrict_eq_self hz (on_domain hz (seq x hx) hdx).1.1)
      have ey := (restrict_to_empty hz y).symm.trans
        (restrict_eq_self hz (on_domain hz (seq y hy) hdy).1.1)
      rw [ex.symm.trans ey] at hc
      exact funH hi hf _ _ _ hc hd
    · intro n hn ih
      rw [same_spec] at ih ⊢
      intro x y i f c d hx hy htx hty hdx hdy hi hf hc hd
      have fx := on_domain hz (seq x hx) hdx
      have fy := on_domain hz (seq y hy) hdy
      have hfun := funH hi hf
      by_cases heq : x = y
      · subst x
        exact hfun _ _ _ hc hd
      have htx' : t ≠ x := by
        intro h
        subst t
        exact heq ((restrict_eq_of_extension hz fx fy.1 hty).symm.trans (restrict_eq_self hz fy.1.1))
      have hty' : t ≠ y := by
        intro h
        subst t
        exact heq ((restrict_eq_self hz fx.1.1).symm.trans (restrict_eq_of_extension hz fy fx.1 htx))
      obtain ⟨u,a,hu,htu,hdu,hux⟩ := parent hz hQ hn hx fx htx htx'
      obtain ⟨v,b,hv,htv,hdv,hvy⟩ := parent hz hQ hn hy fy hty hty'
      have hi' := (mem_omega hz i).mpr hi
      have hs := succ_mem_omega hz hi'
      obtain ⟨g,hg,_⟩ := htot _ hs
      exact ih u v _ g c d hu hv htu htv hdu hdv ((mem_omega hz _).mp hs) hg
        (move_up hz (hgood _ _ _ hu hx htu hux i hi') hH hf hg hfun hux hc)
        (move_up hz (hgood _ _ _ hv hy htv hvy i hi') hH hf hg hfun hvy hd)
  exact fun n hn => (same_spec n Q t H).mp (aux n hn)

end Thinning
open Thinning

/-- A direct extension on which the given internal coloring is constant at
each level above the stem. The base w may be a finite coordinate space. -/
theorem thin (hU : Proper E w (fun a => E a U))
    (hcomplete : ∀ f, IsFunction E f (omega hz) U →
      ∃ a, E a U ∧ ∀ n b, Rel E f n b → Subset E a b)
    (hmon : ∀ f, IsFunction E f w C → ∃ c a, E c C ∧ E a U ∧ ∀ x, E x a → Rel E f x c)
    (hT : IsTree E w U (finiteSequences hz w) t T)
    (F : M) (hF : IsFunction E F (finiteSequences hz w) C) :
    ∃ Q, IsTree E w U (finiteSequences hz w) t Q ∧ Subset E Q T ∧
      ∀ x y n X Y, E x Q → E y Q → Subset E t x → Subset E t y →
        IsDomain E n x → IsDomain E n y → Rel E F x X → Rel E F y Y → X = Y := by
  obtain ⟨H,hH,h0,htot,hnext⟩ := propagation hz hU hmon hF
  obtain ⟨Q,hQ,hQT,hgood⟩ := prune hz hU hT (fun _ hx =>
    simultaneously hz hU hcomplete htot hnext hx)
  refine ⟨Q,hQ,hQT,?_⟩
  intro x y n X Y hx hy htx hty hdx hdy
  obtain ⟨m,hm,hf⟩ := (finiteSequence_iff hz _ _).mp
    ((mem_finiteSequences hz _ _).mp (hQ.typed x hx))
  have hn : E n (omega hz) := (domain_unique hz (function_domain hz hf) hdx) ▸ hm
  exact same_levels hz hQ hH htot hgood n hn x y _ F X Y hx hy htx hty hdx hdy
    ((mem_omega hz _).mp (empty_mem_omega hz)) h0

end Berkeley
