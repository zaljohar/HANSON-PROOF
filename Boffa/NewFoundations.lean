import Boffa.BoffaForward

/-!
# New Foundations from the Boffa automorphism

A Scott-cardinal shift supplies an internal bijection from the image of a set
to its internal power set. Transporting that bijection and the set by each
standard iterate of the automorphism gives a pure first-order interpretation
of every stratified formula. Internal Separation then realizes comprehension
for the collapsed membership relation.
-/

namespace Boffa.NewFoundations

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalWellOrdering ScottCardinals

universe u
variable {M : Type u} {E : M → M → Prop}

/-- A stratification gives equal types to equality arguments and consecutive
types to membership arguments. The type of each bound variable is local to
its quantifier. -/
def Stratifies {L : Type} (level : L → ℕ) : {n : ℕ} → Formula n → (Fin n → L) → Prop
  | _, .falsum, _ => True
  | _, .equal i j, a => level (a i) = level (a j)
  | _, .member i j, a => level (a i) + 1 = level (a j)
  | _, .implies p q, a => Stratifies level p a ∧ Stratifies level q a
  | _, .all p, a => ∃ k : L, Stratifies level p (extend k a)

def Stratified {n : ℕ} (p : Formula n) : Prop :=
  ∃ a : Fin n → ℕ, Stratifies id p a

private theorem stratification_bound {n : ℕ} (p : Formula n)
    (a : Fin n → ℕ) (h : Stratifies id p a) :
    ∃ b : ℕ, ∀ k ≥ b, ∀ t : Fin n → Fin k,
      (∀ i, (t i).val = a i) → Stratifies Fin.val p t := by
  induction p with
  | falsum => exact ⟨0, fun _ _ _ _ => trivial⟩
  | equal i j =>
    exact ⟨0, fun _ _ _ ht => (ht i).trans (h.trans (ht j).symm)⟩
  | member i j =>
    exact ⟨0, fun _ _ _ ht => (congrArg (· + 1) (ht i)).trans (h.trans (ht j).symm)⟩
  | implies p q ihp ihq =>
    obtain ⟨b, hb⟩ := ihp a h.1
    obtain ⟨c, hc⟩ := ihq a h.2
    exact ⟨max b c, fun k hk t ht =>
      ⟨hb k ((le_max_left b c).trans hk) t ht, hc k ((le_max_right b c).trans hk) t ht⟩⟩
  | all p ih =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨b, hb⟩ := ih (extend s a) hs
    refine ⟨max b (s + 1), fun k hk t ht => ?_⟩
    let i : Fin k := ⟨s, lt_of_lt_of_le (Nat.lt_succ_self s) ((le_max_right b (s + 1)).trans hk)⟩
    refine ⟨i, hb k ((le_max_left b (s + 1)).trans hk) (extend i t) ?_⟩
    intro j
    exact Fin.cases rfl ht j

private theorem finite_stratification {n : ℕ} {p : Formula n} (h : Stratified p) :
    ∃ k, ∃ t : Fin n → Fin k, Stratifies Fin.val p t := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := stratification_bound p a ha
  let s := Finset.univ.sup a
  let k := max b (s + 1)
  let t (i : Fin n) : Fin k :=
    ⟨a i, lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := a) (Finset.mem_univ i)))
      (le_max_right b (s + 1))⟩
  exact ⟨k, t, hb k (le_max_left b (s + 1)) t (fun _ => rfl)⟩

/-- Comprehension with free parameters, before universally closing them. -/
def comprehension {n : ℕ} (p : Formula (n + 1)) : Formula n :=
  (Formula.all ((Formula.member 0 1).iff (p.rename (extend 0 fun i => i.succ.succ)))).exists_

theorem comprehension_spec {n : ℕ} (p : Formula (n + 1)) (a : Fin n → M) :
    Realize E (comprehension p) a ↔
      ∃ y : M, ∀ x : M, E x y ↔ Realize E p (extend x a) := by
  simp only [comprehension, realize_exists, Realize, realize_iff, realize_rename]
  apply exists_congr
  intro y
  apply forall_congr'
  intro x
  have he : (fun i => extend x (extend y a) (extend 0 (fun i => i.succ.succ) i)) =
      extend x a := funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [he]
  rfl

def extensionality : Formula 0 :=
  .all (.all (.implies (.all ((Formula.member 0 2).iff (.member 0 1))) (.equal 1 0)))

theorem extensionality_spec :
    Realize E extensionality Fin.elim0 ↔
      ∀ a b : M, (∀ x, E x a ↔ E x b) → a = b := by
  simp only [extensionality, Realize, realize_iff]
  rfl

/-- Quine's NF in the repository's first-order calculus, with full
extensionality and the universal closures of all stratified comprehension
instances. -/
def theory : RelationalLogic.Theory Unit :=
  {q | q = RelationalLogic.pure () extensionality ∨
    ∃ (n : ℕ) (p : Formula (n + 1)), Stratified p ∧
      q = RelationalLogic.pure () (ZFSentences.close (comprehension p))}

def ConNF : Prop := RelationalLogic.Consistent theory

/-- The sentence theory expresses full extensionality and exactly the
stratified comprehension scheme, with arbitrary model parameters. -/
theorem models (c : ℕ → M) :
    (∀ p ∈ theory, RelationalLogic.Holds (fun _ : Unit => E) c p) ↔
      (∀ a b : M, (∀ x, E x a ↔ E x b) → a = b) ∧
      ∀ (n : ℕ) (p : Formula (n + 1)), Stratified p → ∀ a : Fin n → M,
        ∃ y : M, ∀ x : M, E x y ↔ Realize E p (extend x a) := by
  constructor
  · intro h
    have he := h _ (Or.inl rfl)
    rw [RelationalLogic.Holds, RelationalLogic.pure_spec, extensionality_spec] at he
    refine ⟨he, fun n p hp a => ?_⟩
    have hc := h _ (Or.inr ⟨n, p, hp, rfl⟩)
    rw [RelationalLogic.Holds, RelationalLogic.pure_spec, ZFSentences.closed] at hc
    exact (comprehension_spec p a).mp (hc a)
  · rintro ⟨he, hc⟩ q (rfl | ⟨n, p, hp, rfl⟩)
    · rw [RelationalLogic.Holds, RelationalLogic.pure_spec, extensionality_spec]
      exact he
    · rw [RelationalLogic.Holds, RelationalLogic.pure_spec, ZFSentences.closed]
      intro a
      exact (comprehension_spec p a).mpr (hc n p hp a)

private def iterate (j : MembershipIso E E) : ℕ → MembershipIso E E
  | 0 => ⟨Equiv.refl M, fun _ _ => Iff.rfl⟩
  | n + 1 =>
    let i := iterate j n
    ⟨j.toEquiv.trans i.toEquiv, fun a b =>
      (i.map_mem (j.toEquiv a) (j.toEquiv b)).trans (j.map_mem a b)⟩

private def graphMembership (E : M → M → Prop) (f a b : M) : Prop :=
  ∃ z, Rel E f b z ∧ E a z

private def graphMembershipAt {n : ℕ} (f a b : Fin n) : Formula n :=
  ((relAt f.succ b.succ 0).and (.member a.succ 0)).exists_

private theorem realize_graphMembershipAt {n : ℕ} (f a b : Fin n) (v : Fin n → M) :
    Realize E (graphMembershipAt f a b) v ↔ graphMembership E (v f) (v a) (v b) := by
  simp only [graphMembershipAt, graphMembership, realize_exists, realize_and,
    realize_relAt, Realize]
  rfl

private theorem graphMembership_iso (i : MembershipIso E E) (f a b : M) :
    graphMembership E (i.toEquiv f) (i.toEquiv a) (i.toEquiv b) ↔
      graphMembership E f a b := by
  let v := extend f (extend a (extend b Fin.elim0))
  have h := realize_iso i (graphMembershipAt 0 1 2) v
  simp only [realize_graphMembershipAt] at h
  exact h

private abbrev Elements (E : M → M → Prop) (X : M) := {a : M // E a X}

private def collapse (j : MembershipIso E E) (X f : M) :
    Elements E X → Elements E X → Prop :=
  fun a b => graphMembership E f a.val (j.toEquiv b.val)

/-- Compile a stratified formula in a finite context containing the ground
domains and shifted internal bijections. Quantifiers are relativized to
the set at their assigned type. -/
private theorem translate (j : MembershipIso E E) (X f : M) {k n : ℕ} (p : Formula n)
    (types : Fin n → Fin k) (h : Stratifies Fin.val p types)
    {m : ℕ} (vars : Fin n → Fin m) (domains links : Fin k → Fin m) :
    ∃ q : Formula m, ∀ (v : Fin m → M) (a : Fin n → Elements E X),
      (∀ i, v (vars i) = (iterate j (types i).val).toEquiv (a i).val) →
      (∀ i, v (domains i) = (iterate j i.val).toEquiv X) →
      (∀ i, v (links i) = (iterate j i.val).toEquiv f) →
      (Realize E q v ↔ Realize (collapse j X f) p a) := by
  induction p generalizing m with
  | falsum =>
    exact ⟨.falsum, fun _ _ _ _ _ => Iff.rfl⟩
  | equal i l =>
    refine ⟨.equal (vars i) (vars l), fun v a hv _ _ => ?_⟩
    change v (vars i) = v (vars l) ↔ a i = a l
    have he : (types i).val = (types l).val := h
    rw [hv i, hv l, ← he]
    exact ⟨fun ha => Subtype.ext ((iterate j (types i).val).toEquiv.injective ha),
      fun ha => congrArg (fun x : Elements E X => (iterate j (types i).val).toEquiv x.val) ha⟩
  | member i l =>
    refine ⟨graphMembershipAt (links (types i)) (vars i) (vars l),
      fun v a hv _ hl => ?_⟩
    rw [realize_graphMembershipAt, hl, hv i, hv l]
    change (types i).val + 1 = (types l).val at h
    rw [← h]
    exact graphMembership_iso (iterate j (types i).val) f (a i).val (j.toEquiv (a l).val)
  | implies p q ihp ihq =>
    obtain ⟨p', hp⟩ := ihp types h.1 vars domains links
    obtain ⟨q', hq⟩ := ihq types h.2 vars domains links
    exact ⟨p'.implies q', fun v a hv hd hl => imp_congr (hp v a hv hd hl) (hq v a hv hd hl)⟩
  | all p ih =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨q, hq⟩ := ih (extend s types) hs (liftRename vars)
      (fun i => (domains i).succ) (fun i => (links i).succ)
    refine ⟨.all ((Formula.member 0 (domains s).succ).implies q), fun v a hv hd hl => ?_⟩
    change (∀ z : M, E z (v (domains s)) → Realize E q (extend z v)) ↔ _
    have interpretation (x : Elements E X) :
        Realize E q (extend ((iterate j s.val).toEquiv x.val) v) ↔
          Realize (collapse j X f) p (extend x a) := by
      apply hq _ _ _ hd hl
      intro i
      exact Fin.cases rfl hv i
    constructor
    · intro h x
      exact (interpretation x).mp (h _ ((hd s).symm ▸
        ((iterate j s.val).map_mem x.val X).mpr x.property))
    · intro h z hz
      obtain ⟨x, rfl⟩ := (iterate j s.val).toEquiv.surjective z
      let a₀ : Elements E X := ⟨x, ((iterate j s.val).map_mem x X).mp (hd s ▸ hz)⟩
      exact (interpretation a₀).mpr (h a₀)

private theorem graphMembership_value {f a b z : M}
    (functional : IsFunctional E f) (value : Rel E f b z) :
    graphMembership E f a b ↔ E a z :=
  ⟨fun ⟨w, hw, ham⟩ => (functional b w z hw value) ▸ ham, fun ha => ⟨z,value,ha⟩⟩

private theorem collapse_preimage (hz : ZFModel E) (j : MembershipIso E E)
    {X P f : M} (hf : IsBijection E f (j.toEquiv X) P) {s : M} (hs : E s P) :
    ∃ y : Elements E X, Rel E f (j.toEquiv y.val) s := by
  obtain ⟨b, hb⟩ := hf.2 s hs
  have hx : E (j.toEquiv.symm b) X := (j.map_mem _ X).mp
    ((j.toEquiv.apply_symm_apply b).symm ▸ (rel_typed hz hf.1.1.1.1 hb).1)
  exact ⟨⟨j.toEquiv.symm b, hx⟩, (j.toEquiv.apply_symm_apply b).symm ▸ hb⟩

private theorem collapse_extensional (hz : ZFModel E) (j : MembershipIso E E)
    {X P f : M} (hp : IsPowerset E X P) (hf : IsBijection E f (j.toEquiv X) P)
    (a b : Elements E X) (h : ∀ x, collapse j X f x a ↔ collapse j X f x b) : a = b := by
  obtain ⟨s, hs⟩ := hf.1.1.2 _ ((j.map_mem a.val X).mpr a.property)
  obtain ⟨t, ht⟩ := hf.1.1.2 _ ((j.map_mem b.val X).mpr b.property)
  have hsX := (hp s).mp (rel_typed hz hf.1.1.1.1 hs).2
  have htX := (hp t).mp (rel_typed hz hf.1.1.1.1 ht).2
  have hst : s = t := by
    apply hz.extensionality
    intro x
    by_cases hx : E x X
    · exact (graphMembership_value hf.1.1.1.2 hs).symm.trans
        ((h ⟨x,hx⟩).trans (graphMembership_value hf.1.1.1.2 ht))
    · exact ⟨fun hm => (hx (hsX x hm)).elim, fun hm => (hx (htX x hm)).elim⟩
  exact Subtype.ext (j.toEquiv.injective (hf.1.2 _ _ _ hs (hst.symm ▸ ht)))

private theorem collapse_comprehension (hz : ZFModel E) (j : MembershipIso E E)
    {X P f : M} (hp : IsPowerset E X P) (hf : IsBijection E f (j.toEquiv X) P)
    {n : ℕ} (p : Formula (n + 1)) (h : Stratified p) (a : Fin n → Elements E X) :
    ∃ y : Elements E X, ∀ x : Elements E X,
      collapse j X f x y ↔ Realize (collapse j X f) p (extend x a) := by
  obtain ⟨k, types, htypes⟩ := finite_stratification h
  let it := iterate j (types 0).val
  let vars : Fin (n + 1) → Fin ((n + (k + k)) + 1) :=
    extend 0 (fun i => (Fin.castAdd (k + k) i).succ)
  let domains (i : Fin k) : Fin ((n + (k + k)) + 1) :=
    (Fin.natAdd n (Fin.castAdd k i)).succ
  let links (i : Fin k) : Fin ((n + (k + k)) + 1) :=
    (Fin.natAdd n (Fin.natAdd k i)).succ
  let params : Fin (n + (k + k)) → M :=
    Fin.append (fun i => (iterate j (types i.succ).val).toEquiv (a i).val)
      (Fin.append (fun i : Fin k => (iterate j i.val).toEquiv X)
        (fun i : Fin k => (iterate j i.val).toEquiv f))
  obtain ⟨q, hq⟩ := translate j X f p types htypes vars domains links
  have truth (x : Elements E X) :
      Realize E q (extend (it.toEquiv x.val) params) ↔
        Realize (collapse j X f) p (extend x a) := by
    apply hq
    · intro i
      refine Fin.cases rfl (fun l => ?_) i
      simp [vars, params, extend]
    · intro i
      simp [domains, params, extend]
    · intro i
      simp only [links, extend, Fin.cases_succ, params, Fin.append_right]
  obtain ⟨S, hS⟩ := hz.separation (n + (k + k)) q params (it.toEquiv X)
  let s := it.toEquiv.symm S
  have hmap : it.toEquiv s = S := it.toEquiv.apply_symm_apply S
  have hsp : E s P := (hp s).mpr fun x hx => (it.map_mem x X).mp
    ((hS _).mp (hmap ▸ (it.map_mem x s).mpr hx)).1
  obtain ⟨y, hy⟩ := collapse_preimage hz j hf hsp
  refine ⟨y, fun x => (graphMembership_value hf.1.1.1.2 hy).trans ?_⟩
  rw [← it.map_mem x.val s, hmap, hS]
  exact ⟨fun h => (truth x).mp h.2, fun h =>
    ⟨(it.map_mem x.val X).mpr x.property, (truth x).mpr h⟩⟩

private theorem bijection_of_shift (hz : ZFModel E) (j : MembershipIso E E)
    (h : ShiftModel E j) :
    ∃ X P f, IsPowerset E X P ∧ IsBijection E f (j.toEquiv X) P := by
  obtain ⟨X,c,P,hc,hp,hjc⟩ := h
  have hi := (realize_iso j scottFormula (params2 X c)).mpr ((scott_spec _).mpr hc)
  rw [params2, map_extend, map_extend] at hi
  obtain ⟨f,hf⟩ := equip_of_same_scott hz ((scott_spec _).mp hi) hjc
  exact ⟨X,P,f,hp,hf⟩

/-- The Boffa shift gives a countable model of Quine's NF. -/
theorem countable_model_of_shift (h : BoffaTheory.CountableShift) :
    ∃ (N : Type) (_ : Countable N) (F : N → N → Prop) (c : ℕ → N),
      ∀ p ∈ theory, RelationalLogic.Holds (fun _ : Unit => F) c p := by
  obtain ⟨M, _, E, j, hz, hj⟩ := h
  obtain ⟨X,P,f,hp,hf⟩ := bijection_of_shift hz j hj
  have hempty : E (empty hz) P := (hp _).mpr fun a ha => (mem_empty hz a ha).elim
  obtain ⟨x, _⟩ := collapse_preimage hz j hf hempty
  exact ⟨Elements E X, inferInstance, collapse j X f, fun _ => x, (models (fun _ => x)).mpr
    ⟨collapse_extensional hz j hp hf,
      fun _ p hs a => collapse_comprehension hz j hp hf p hs a⟩⟩

/-- The second implication in the relative consistency argument. -/
theorem conNF_of_conBoffa (h : BoffaTheory.ConBoffa) : ConNF := by
  obtain ⟨N,_,F,c,hm⟩ := countable_model_of_shift (BoffaTheory.conBoffa_iff.mp h)
  exact RelationalLogic.consistent_of_model (fun _ : Unit => F) c hm

/-- Ordinary ZF consistency implies NF consistency via the Boffa shift. -/
theorem conNF_of_conZF (h : BoffaTheory.ConZF) : ConNF :=
  conNF_of_conBoffa (BoffaTheory.conBoffa_of_conZF h)

/-- The same assumption gives an actual countable model of NF. -/
theorem countable_model_of_conZF (h : BoffaTheory.ConZF) :
    ∃ (N : Type) (_ : Countable N) (F : N → N → Prop) (c : ℕ → N),
      ∀ p ∈ theory, RelationalLogic.Holds (fun _ : Unit => F) c p :=
  countable_model_of_shift (BoffaTheory.conBoffa_iff.mp (BoffaTheory.conBoffa_of_conZF h))

end Boffa.NewFoundations
