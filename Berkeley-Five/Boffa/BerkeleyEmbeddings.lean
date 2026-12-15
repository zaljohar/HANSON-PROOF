import Boffa.BerkeleyDefinition
import Boffa.InternalBoundedSetReadouts
import Boffa.InternalTransitiveClosure
import Boffa.InternalCumulativeProperties
import Boffa.InternalInfiniteCardinals
import Boffa.InternalSequenceOrder

/-!
# The two Berkeley embeddings (Section 2)

Everything below is relative to an arbitrary model of pure ZF. The critical
sequence is obtained by internal bounded recursion. In particular neither
the natural numbers nor the ordinals of the model need be standard.
-/
namespace Berkeley
open Boffa Boffa.MembershipLanguage Boffa.InternalFunctionFormulas
  Boffa.InternalSets Boffa.InternalFunctions Boffa.InternalOmega Boffa.InternalOrdinals
  Boffa.InternalFormulaCompilation Boffa.InternalFormulaCodes Boffa.InternalValuations
  Boffa.InternalBoundedAbsoluteness Boffa.InternalTransitiveClosure
  Boffa.InternalBoundedRecursion Boffa.InternalInfiniteCardinals
  Boffa.InternalFunctionRestrictions Boffa.InternalInduction
  Boffa.InternalCumulativeHierarchy
universe u
variable {M : Type u} {E : M → M → Prop}

private theorem index_numeral (hz : ZFModel E) (n : ℕ) {x : M}
    (hx : E x (numeral hz n)) : ∃ j : Fin n, x = numeral hz j.val := by
  induction n with
  | zero => exact (mem_empty hz x hx).elim
  | succ n ih =>
    rcases (mem_succ hz x (numeral hz n)).mp hx with h | h
    · obtain ⟨i,hi⟩ := ih h
      exact ⟨i.castSucc,hi⟩
    · exact ⟨Fin.last n,h⟩

/-- The model's own elementary maps work for each standard formula. -/
theorem Elementary.standard (hz : ZFModel E) {T e : M} (he : Elementary E T e)
    {n : ℕ} (p : Formula n) (a b : Fin n → M)
    (ha : ∀ i, E (a i) T) (hb : ∀ i, E (b i) T) (hab : ∀ i, Rel E e (a i) (b i)) :
    RealizeWithin E T p a ↔ RealizeWithin E T p b := by
  obtain ⟨q,hq,hsem⟩ := exists_code_adequate hz p
  obtain ⟨s,hs⟩ := exists_representation hz T a ha
  obtain ⟨t,ht⟩ := exists_representation hz T b hb
  rw [← hsem T a s hs, ← hsem T b t ht]
  apply he q s t _ ((mem_codes hz q).mp hq) (numeral_natural hz n) hs.1 ht.1
  intro i x y hx hy
  obtain ⟨j,rfl⟩ := index_numeral hz n (rel_typed hz hs.1.1.1 hx).1
  rw [hs.1.1.2 _ _ _ hx (hs.2 j),ht.1.1.2 _ _ _ hy (ht.2 j)]
  exact hab j

structure Emb (E : M → M → Prop) (T e : M) : Prop where
  tr : Transitive E T
  fn : IsFunction E e T T
  elem : Elementary E T e

variable {T e : M} (hz : ZFModel E)

namespace Emb
include hz
theorem within (h : Emb E T e) {n : ℕ} (p : Formula n) (a b : Fin n → M)
    (hab : ∀ i, Rel E e (a i) (b i)) :
    RealizeWithin E T p a ↔ RealizeWithin E T p b :=
  h.elem.standard hz p a b (fun i => (rel_typed hz h.fn.1.1 (hab i)).1)
    (fun i => (rel_typed hz h.fn.1.1 (hab i)).2) hab

theorem bounded (h : Emb E T e) {n : ℕ} (p : BoundedFormula n) (a b : Fin n → M)
    (hab : ∀ i, Rel E e (a i) (b i)) :
    Realize E p.toFormula a ↔ Realize E p.toFormula b := by
  have ha := fun i => (rel_typed hz h.fn.1.1 (hab i)).1
  have hb := fun i => (rel_typed hz h.fn.1.1 (hab i)).2
  exact (realizeWithin_iff h.tr p a ha).symm.trans
    ((h.within hz p.toFormula a b hab).trans (realizeWithin_iff h.tr p b hb))

theorem two (h : Emb E T e) (p : BoundedFormula 2)
    {x X y Y : M} (hx : Rel E e x X) (hy : Rel E e y Y) :
    Realize E p.toFormula (params2 x y) ↔ Realize E p.toFormula (params2 X Y) :=
  h.bounded hz p _ _ (Fin.cases hx (Fin.cases hy (fun i => Fin.elim0 i)))

theorem three (h : Emb E T e) (p : BoundedFormula 3)
    {x X y Y z Z : M} (hx : Rel E e x X) (hy : Rel E e y Y) (hz' : Rel E e z Z) :
    Realize E p.toFormula (extend x (params2 y z)) ↔
    Realize E p.toFormula (extend X (params2 Y Z)) :=
  h.bounded hz p _ _ (Fin.cases hx (Fin.cases hy (Fin.cases hz' (fun i => Fin.elim0 i))))

theorem four (h : Emb E T e) (p : BoundedFormula 4)
    {x X y Y z Z w W : M} (hx : Rel E e x X) (hy : Rel E e y Y)
    (hz' : Rel E e z Z) (hw : Rel E e w W) :
    Realize E p.toFormula (extend x (extend y (params2 z w))) ↔
    Realize E p.toFormula (extend X (extend Y (params2 Z W))) :=
  h.bounded hz p _ _ (Fin.cases hx (Fin.cases hy (Fin.cases hz'
    (Fin.cases hw (fun i => Fin.elim0 i)))))

theorem mem (h : Emb E T e) {x X y Y : M} (hx : Rel E e x X) (hy : Rel E e y Y) :
    E x y ↔ E X Y := h.two hz (.member 0 1) hx hy

theorem incl (h : Emb E T e) {x X y Y : M} (hx : Rel E e x X) (hy : Rel E e y Y) :
    Subset E x y ↔ Subset E X Y := h.two hz (.allIn 0 (.member 0 2)) hx hy

theorem unordered (h : Emb E T e) {x X y Y z Z : M} (hx : Rel E e x X)
    (hy : Rel E e y Y) (hz' : Rel E e z Z) : IsPair E x y z ↔ IsPair E X Y Z := by
  have H := h.three hz (InternalBoundedSetReadouts.pairAt 0 1 2) hx hy hz'
  rw [InternalBoundedSetReadouts.realize_pairAt,InternalBoundedSetReadouts.realize_pairAt] at H
  exact H

def graphAt {n} (f x y : Fin n) : BoundedFormula n :=
  .existsIn f (InternalBoundedSetReadouts.orderedPairAt 0 x.succ y.succ)

omit hz in
theorem realize_graphAt {n} (f x y : Fin n) (a : Fin n → M) :
    Realize E (graphAt f x y).toFormula a ↔ Rel E (a f) (a x) (a y) := by
  simp only [graphAt,realize_existsIn,InternalBoundedSetReadouts.realize_orderedPairAt]
  exact exists_congr fun _ => and_comm

theorem rel (h : Emb E T e) {x X y Y z Z : M} (hx : Rel E e x X)
    (hy : Rel E e y Y) (hz' : Rel E e z Z) : Rel E x y z ↔ Rel E X Y Z := by
  have H := h.three hz (graphAt 0 1 2) hx hy hz'
  rw [realize_graphAt,realize_graphAt] at H
  exact H

theorem unpin (h : Emb E T e) {a b : M}
    (hp : Rel E e (orderedPair hz a b) (orderedPair hz a b)) :
    Rel E e a a ∧ Rel E e b b := by
  have hpt := (rel_typed hz h.fn.1.1 hp).1
  have hab := h.tr _ hpt _ ((mem_orderedPair hz (pair hz a b) a b).mpr (Or.inr rfl))
  obtain ⟨A,hA⟩ := h.fn.2 _ (h.tr _ hab _ ((mem_pair hz a a b).mpr (Or.inl rfl)))
  obtain ⟨B,hB⟩ := h.fn.2 _ (h.tr _ hab _ ((mem_pair hz b a b).mpr (Or.inr rfl)))
  have H := h.three hz (InternalBoundedSetReadouts.orderedPairAt 0 1 2) hp hA hB
  rw [InternalBoundedSetReadouts.realize_orderedPairAt,
    InternalBoundedSetReadouts.realize_orderedPairAt] at H
  change IsOrderedPair E (orderedPair hz a b) a b ↔ IsOrderedPair E (orderedPair hz a b) A B at H
  have heq := (isOrderedPair_iff hz _ _ _).mp (H.mp ((isOrderedPair_iff hz _ _ _).mpr rfl))
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz a b A B).mp heq
  exact ⟨hA,hB⟩

end Emb

/-- Adjoin the transitive set X and the tag {X,p}. The unique member of T
that belongs to no other member is the tag. Membership orders its two entries. -/
theorem pin {δ ξ p : M} (hb : IsBerkeley E hz δ) (hξ : E ξ δ) (hpδ : ∀ X,
    Transitive E X → E p X → E δ X) :
    ∃ T ρ e, Emb E T e ∧ E ξ ρ ∧ E ρ δ ∧ ¬ Rel E e ρ ρ ∧
      (∀ x, E x ρ → Rel E e x x) ∧ Rel E e p p := by
  let X := transitiveClosure hz (singleton hz p)
  have hX : Transitive E X := transitiveClosure_transitive hz _
  have hp : E p X := mem_transitiveClosure_singleton hz p
  let tag := pair hz X p
  let T := binaryUnion hz X (pair hz X tag)
  have mT (z : M) : E z T ↔ E z X ∨ z = X ∨ z = tag :=
    (mem_binaryUnion hz z X _).trans (or_congr Iff.rfl (mem_pair hz z X tag))
  have hXT := (mT X).mpr (Or.inr (Or.inl rfl))
  have htT := (mT tag).mpr (Or.inr (Or.inr rfl))
  have ht : E X tag := (mem_pair hz X X p).mpr (Or.inl rfl)
  have htX : ¬ E tag X := fun H => not_mem_self hz X (hX _ H _ ht)
  have hT : Transitive E T := by
    intro z hzT y hy
    apply (mT y).mpr
    rcases (mT z).mp hzT with hzX|rfl|rfl
    · exact Or.inl (hX z hzX y hy)
    · exact Or.inl hy
    · rcases (mem_pair hz y X p).mp hy with rfl|rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hp
  obtain ⟨ρ,e,hξρ,hρ,he,hmove,hfix,hel⟩ := hb.2.2 T hT
    ((mT _).mpr (Or.inl (hpδ X hX hp))) ξ hξ
  have j : Emb E T e := ⟨hT,he,hel⟩
  refine ⟨T,ρ,e,j,hξρ,hρ,hmove,hfix,?_⟩
  obtain ⟨z,hz'⟩ := he.2 tag htT
  have htop : ∀ y, E y T → ¬ E tag y := by
    intro y hy
    rcases (mT y).mp hy with hy|rfl|rfl
    · exact fun H => htX (hX y hy _ H)
    · exact htX
    · exact not_mem_self hz _
  have htop' : ∀ y, E y T → ¬ E z y :=
    (j.within hz (.all (.implies (.member 1 0) .falsum))
       (fun _ : Fin 1 => tag) (fun _ => z) (fun _ => hz')).mp htop
  have hzTag : z = tag := by
    rcases (mT z).mp (rel_typed hz he.1.1 hz').2 with H|rfl|H
    · exact (htop' X hXT H).elim
    · exact (htop' tag htT ht).elim
    · exact H
  subst z
  obtain ⟨Y,hY⟩ := he.2 X hXT
  obtain ⟨q,hq⟩ := he.2 p (hT X hXT _ hp)
  have hpair := (j.unordered hz hz' hY hq).mp (isPair_pair hz X p)
  have hqY := (j.mem hz hq hY).mp hp
  rcases (mem_pair hz q X p).mp ((hpair q).mpr (Or.inr rfl)) with h|h
  · rw [h] at hqY
    rcases (mem_pair hz Y X p).mp ((hpair Y).mpr (Or.inl rfl)) with rfl|rfl
    · exact (not_mem_self hz _ hqY).elim
    · exact (not_mem_self hz X (hX _ hp _ hqY)).elim
  · exact h ▸ hq

private theorem inside_pair {X a b : M} (hX : Transitive E X)
    (hp : E (orderedPair hz a b) X) : E a X ∧ E b X := by
  have hab := hX _ hp _ ((mem_orderedPair hz (pair hz a b) a b).mpr (Or.inr rfl))
  exact ⟨hX _ hab _ ((mem_pair hz a a b).mpr (Or.inl rfl)),
    hX _ hab _ ((mem_pair hz b a b).mpr (Or.inr rfl))⟩

/-- Parameter fixing and upward movement at the critical ordinal. -/
theorem critical {δ ξ : M} (hb : IsBerkeley E hz δ) (hξ : E ξ δ) (p : M) :
    ∃ T ρ e R, Emb E T e ∧ E ξ ρ ∧ E ρ δ ∧ E ρ R ∧
      Rel E e ρ R ∧ (∀ x, E x ρ → Rel E e x x) ∧ Rel E e δ δ ∧ Rel E e p p := by
  obtain ⟨T,ρ,e,j,hξρ,hρ,hmove,hfix,hpin⟩ := pin hz (p := orderedPair hz δ p)
    hb hξ (fun _ hX hp => (inside_pair hz hX hp).1)
  obtain ⟨hd,hp⟩ := j.unpin hz hpin
  obtain ⟨R,hR⟩ := j.fn.2 _ (j.tr _ (rel_typed hz j.fn.1.1 hd).1 _ hρ)
  refine ⟨T,ρ,e,R,j,hξρ,hρ,?_,hR,hfix,hd,hp⟩
  rcases hb.1.1.2.2 _ hρ _ ((j.mem hz hR hd).mp hρ) with h|h|h
  · exact h
  · exact (hmove (h.symm ▸ hR)).elim
  · exact (not_mem_self hz R ((j.mem hz (hfix R h) hR).mp h)).elim

/-- Step at slots [i,g,y,ρ,e]. -/
private def iteration : Formula 5 :=
  ((emptyAt 0).implies (.equal 2 3)).and
    (.all ((successorAt 1 0).implies
      (.all ((relAt 3 1 0).implies (relAt 6 0 4)))))

private theorem iteration_spec (i g y ρ e : M) :
    Realize E iteration (extend i (extend g (extend y (params2 ρ e)))) ↔
    ((i = empty hz → y = ρ) ∧ ∀ k, i = succ hz k → ∀ x, Rel E g k x → Rel E e x y) := by
  have he (z : M) : IsEmpty E z ↔ z = empty hz :=
    ⟨empty_unique hz,fun h => h.symm ▸ mem_empty hz⟩
  simp only [iteration,realize_and,Realize,realize_emptyAt,he,
    realize_successorAt,isSuccessor_iff hz,realize_relAt]
  rfl

theorem orbit_of_total {ρ δ : M} (huniq : IsFunctional E e)
    (htotal : ∀ x, E x δ → ∃ y, E y δ ∧ Rel E e x y) (hρ : E ρ δ) :
    ∃ s, IsFunction E s (omega hz) δ ∧ Rel E s (empty hz) ρ ∧
      ∀ i x y, E i (omega hz) → Rel E s i x → Rel E s (succ hz i) y → Rel E e x y := by
  have hstep : ∀ i, E i (omega hz) → ∀ g, IsFunction E g i δ →
      ∃! y, E y δ ∧ Realize E iteration (extend i (extend g (extend y (params2 ρ e)))) := by
    intro i hi g hg
    simp only [iteration_spec hz]
    rcases natural_eq_empty_or_succ hz hi with rfl | ⟨k,hk,rfl⟩
    · refine ⟨ρ,⟨hρ,fun _ => rfl,?_⟩,fun y hy => hy.2.1 rfl⟩
      intro k h
      exact (succ_ne_empty hz k h.symm).elim
    · obtain ⟨x,hx⟩ := hg.2 _ ((mem_succ hz k k).mpr (Or.inr rfl))
      have hxd := (rel_typed hz hg.1.1 hx).2
      obtain ⟨y,hyd,hy⟩ := htotal _ hxd
      refine ⟨y,⟨hyd,fun h => (succ_ne_empty hz k h).elim,?_⟩,
        fun z hz' => huniq _ _ _ (hz'.2.2 k rfl x hx) hy⟩
      intro k' h x' hx'
      obtain rfl := ordinal_succ_injective hz (natural_isOrdinal hz hk) h
      rw [hg.1.2 _ _ _ hx' hx]
      exact hy
  obtain ⟨s,hs,hs'⟩ := exists_bounded_recursion hz (omega_isOrdinal hz)
    iteration (params2 ρ e) δ hstep
  simp only [iteration_spec hz] at hs'
  refine ⟨s,hs,?_,?_⟩
  · obtain ⟨y,hy⟩ := hs.2 _ (empty_mem_omega hz)
    exact ((hs' _ _ (empty_mem_omega hz) hy).1 rfl) ▸ hy
  · intro i x y hi hx hy
    exact (hs' _ _ (succ_mem_omega hz hi) hy).2 i rfl x
      ((rel_restrict hz s _ i x).mpr ⟨hx,(mem_succ hz i i).mpr (Or.inr rfl)⟩)

theorem orbit {ρ δ : M} (j : Emb E T e) (hd : Rel E e δ δ) (hρ : E ρ δ) :
    ∃ s, IsFunction E s (omega hz) δ ∧ Rel E s (empty hz) ρ ∧
      ∀ i x y, E i (omega hz) → Rel E s i x → Rel E s (succ hz i) y → Rel E e x y := by
  apply orbit_of_total hz j.fn.1.2 _ hρ
  intro x hxd
  obtain ⟨y,hy⟩ := j.fn.2 _ (j.tr _ (rel_typed hz j.fn.1.1 hd).1 _ hxd)
  exact ⟨y,(j.mem hz hy hd).mp hxd,hy⟩

private def moved : Formula 3 :=
  .all (.all ((relAt 3 2 1).implies ((relAt 4 1 0).implies (.member 1 0))))

private def increasingTo : Formula 2 :=
  .all (.all (.all ((relAt 4 3 2).implies
    ((relAt 4 1 0).implies ((Formula.member 1 3).implies (.member 0 2))))))

private theorem moved_spec (i s e : M) :
    Realize E moved (extend i (params2 s e)) ↔
      ∀ x y, Rel E s i x → Rel E e x y → E x y := by
  simp only [moved,Realize,realize_relAt]
  rfl

private theorem increasing_spec (i s : M) :
    Realize E increasingTo (extend i (fun _ : Fin 1 => s)) ↔
      ∀ y k x, Rel E s i y → Rel E s k x → E k i → E x y := by
  simp only [increasingTo,Realize,realize_relAt]
  rfl

theorem orbit_increasing {s ρ δ R : M} (j : Emb E T e)
    (hod : IsOrdinal E δ) (hr : Rel E e ρ R) (hrR : E ρ R)
    (hs : IsFunction E s (omega hz) δ) (hs0 : Rel E s (empty hz) ρ)
    (hstep : ∀ i x y, E i (omega hz) → Rel E s i x → Rel E s (succ hz i) y → Rel E e x y) :
    SequenceCompactness.Increasing E s := by
  have grow (i : M) (hi : E i (omega hz)) :
      ∀ x y, Rel E s i x → Rel E e x y → E x y := by
    have aux : ∀ i, E i (omega hz) → Realize E moved (extend i (params2 s e)) := by
      apply omega_induction hz moved (params2 s e)
      · rw [moved_spec]
        intro x y hx hy
        obtain rfl := hs.1.2 _ _ _ hx hs0
        rw [j.fn.1.2 _ _ _ hy hr]
        exact hrR
      · intro k hk ih
        rw [moved_spec] at ih
        rw [moved_spec]
        intro x y hx hy
        obtain ⟨z,hz'⟩ := hs.2 _ hk
        have hzx := hstep _ _ _ hk hz' hx
        exact (j.mem hz hzx hy).mp (ih _ _ hz' hzx)
    exact (moved_spec i s e).mp (aux i hi)
  have aux : ∀ i, E i (omega hz) → Realize E increasingTo (extend i (fun _ : Fin 1 => s)) := by
    apply omega_induction hz increasingTo (fun _ : Fin 1 => s)
    · rw [increasing_spec]
      exact fun _ k _ _ _ h => (mem_empty hz k h).elim
    · intro i hi ih
      rw [increasing_spec] at ih
      rw [increasing_spec]
      intro y k x hy hx hk
      obtain ⟨z,hz'⟩ := hs.2 _ hi
      have hzy := grow _ hi _ _ hz' (hstep _ _ _ hi hz' hy)
      rcases (mem_succ hz _ _).mp hk with hk|rfl
      · exact hod.2.1 _ (rel_typed hz hs.1.1 hy).2 _ hzy _ (ih _ _ _ hz' hx hk)
      · exact grow _ hi _ _ hx (hstep _ _ _ hi hx hy)
  intro i k x y hx hy hik
  exact (increasing_spec k s).mp (aux k (rel_typed hz hs.1.1 hy).1) y i x hy hx hik

/-- Lemma 2. The same proof even permits countably many colors. -/
theorem smaller {δ S h : M} (hb : IsBerkeley E hz δ)
    (hS : ∀ s, E s S ↔ IsFunction E s (omega hz) δ ∧ SequenceCompactness.Increasing E s)
    (hh : IsFunction E h S (omega hz)) :
    ∃ s t c, E s S ∧ E t S ∧ InternalSequenceOrder.Tail E hz s t ∧
      Rel E h s c ∧ Rel E h t c := by
  obtain ⟨T,ρ,e,R,j,hw,hρ,hρR,hR,hfix,hd,hpin⟩ := critical hz hb hb.2.1 (orderedPair hz S h)
  obtain ⟨hS',hh'⟩ := j.unpin hz hpin
  obtain ⟨s,hs,hs0,hstep⟩ := orbit hz j hd hρ
  have hsS := (hS s).mpr ⟨hs,orbit_increasing hz j hb.1.1 hR hρR hs hs0 hstep⟩
  obtain ⟨t,ht⟩ := j.fn.2 _ (j.tr _ (rel_typed hz j.fn.1.1 hS').1 _ hsS)
  have htS := (j.mem hz ht hS').mp hsS
  obtain ⟨c,hc⟩ := hh.2 _ hsS
  have hwfix := fun x (hx : E x (omega hz)) => hfix x ((isOrdinal_of_mem hb.1.1 hρ).1 _ hw x hx)
  refine ⟨s,t,c,hsS,htS,?_,hc,(j.rel hz hh' ht (hwfix c (rel_typed hz hh.1.1 hc).2)).mp hc⟩
  intro i y hi
  obtain ⟨x,hx⟩ := hs.2 _ hi
  obtain ⟨z,hz'⟩ := hs.2 _ (succ_mem_omega hz hi)
  have htz := (j.rel hz ht (hwfix i hi) (hstep _ _ _ hi hx hz')).mp hx
  exact ⟨fun hy => ((hS t).mp htS).1.1.2 _ _ _ htz hy ▸ hz',
    fun hy => hs.1.2 _ _ _ hz' hy ▸ htz⟩

private def levelFix : Formula 3 :=
  .all ((relAt 2 1 0).implies (.all ((Formula.member 0 1).implies (relAt 4 0 0))))

private theorem levelFix_spec (α g e : M) :
    Realize E levelFix (extend α (params2 g e)) ↔
      ∀ A, Rel E g α A → ∀ x, E x A → Rel E e x x := by
  simp only [levelFix,Realize,realize_relAt]
  rfl

include hz in
/-- Rank induction in W. Pinning the hierarchy graph makes each level at
a fixed index invariant. Every subset of a pointwise fixed level is fixed. -/
theorem fixed_levels {Δ κ g : M} (j : Emb E T e) (hΔ : IsOrdinal E Δ)
    (hκ : E κ Δ) (hfix : ∀ x, E x κ → Rel E e x x) (hg : IsHierarchy E g Δ)
    (hpin : Rel E e g g) {α A : M} (hα : E α κ) (hA : IsLevel E α A) :
    ∀ x, E x A → Rel E e x x := by
  have hκo := isOrdinal_of_mem hΔ hκ
  have stage (β B : M) (hβ : E β κ) (hB : Rel E g β B) : Rel E e B B := by
    have hBt := (inside_pair hz j.tr (j.tr _ (rel_typed hz j.fn.1.1 hpin).1 _
      ((rel_iff_mem_orderedPair hz _ _ _).mp hB))).2
    obtain ⟨Y,hY⟩ := j.fn.2 B hBt
    have hBY := hg.1.2.1 _ _ _ hB ((j.rel hz hpin (hfix β hβ) hY).mp hB)
    rw [← hBY] at hY
    exact hY
  have aux : ∀ i, E i κ → Realize E levelFix (extend i (params2 g e)) := by
    apply transitive_bound_induction hz κ (fun i k hi => hκo.1 i hi k)
      levelFix (params2 g e)
    intro i hi ih
    apply (levelFix_spec i g e).mpr
    intro B hB x hx
    obtain ⟨k,hk,C,hC,hxC⟩ := (hg.2 _ (hΔ.1 _ hκ i hi) B hB x).mp hx
    have hCC := stage k C (hκo.1 _ hi _ hk) hC
    obtain ⟨X,hX⟩ := j.fn.2 x (j.tr _ (rel_typed hz j.fn.1.1 (stage i B hi hB)).1 _ hx)
    have hXC := (j.incl hz hX hCC).mp hxC
    have heq : x = X := by
      apply hz.extensionality
      intro y
      have hy := fun h => (levelFix_spec k g e).mp (ih k hk) C hC y h
      exact ⟨fun h => (j.mem hz (hy (hxC y h)) hX).mp h,
        fun h => (j.mem hz (hy (hXC y h)) hX).mpr h⟩
    rw [← heq] at hX
    exact hX
  have hαΔ := hΔ.1 _ hκ _ hα
  obtain ⟨B,hB⟩ := hg.1.2.2 α hαΔ
  have heq := level_unique hz (isLevel_of_hierarchy hz hΔ hg hαΔ hB) hA
  rw [heq] at hB
  exact (levelFix_spec α g e).mp (aux α hα) A hB

end Berkeley
