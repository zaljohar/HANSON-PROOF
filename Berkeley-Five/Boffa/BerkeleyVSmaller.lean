import Boffa.BerkeleyEmbeddings
import Boffa.BerkeleyVLevelLimit

/-! §2, Lemma 2. Pin exactly (δ,h) over a limit rank X = Vβ.
The elementary map of T fixes X, and its actual ground restriction to X
preserves and reflects every membership formula by relativization. -/

namespace Berkeley
open Boffa MembershipLanguage InternalFunctionFormulas InternalSets InternalFunctions
  InternalOmega InternalOrdinals InternalFormulaCompilation InternalBoundedAbsoluteness
  InternalFunctionRestrictions InternalCumulativeHierarchy InternalPairClosedHull

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

namespace SmallerLevel

/-- Slot k names the subdomain and r sends each free variable into the
larger context. Under a binder both the slot and the old variables shift. -/
def guard : {n m : ℕ} → Formula n → Fin m → (Fin n → Fin m) → Formula m
  | _, _, .falsum, _, _ => .falsum
  | _, _, .equal i j, _, r => .equal (r i) (r j)
  | _, _, .member i j, _, r => .member (r i) (r j)
  | _, _, .implies p q, k, r => .implies (guard p k r) (guard q k r)
  | _, _, .all p, k, r => .all (.implies (.member 0 k.succ)
      (guard p k.succ (Fin.cases 0 (fun i => (r i).succ))))

theorem guard_iff {T : M} {n m : ℕ} (φ : Formula n) (k : Fin m)
    (r : Fin n → Fin m) (v : Fin m → M) (h : Subset E (v k) T) :
    RealizeWithin E T (guard φ k r) v ↔ RealizeWithin E (v k) φ (fun i => v (r i)) := by
  induction φ generalizing m with
  | falsum | equal | member => rfl
  | implies p q ihp ihq => exact imp_congr (ihp k r v h) (ihq k r v h)
  | all p ih =>
    let s : Fin (_+1) → Fin (m+1) := Fin.cases (0 : Fin (m+1)) (fun i => (r i).succ)
    have step (x : M) : RealizeWithin E T (guard p k.succ s) (extend x v) ↔
        RealizeWithin E (v k) p (extend x (fun i => v (r i))) := by
      have he : (fun i => extend x v (s i)) = extend x (fun i => v (r i)) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [ih k.succ s (extend x v) (show Subset E (extend x v k.succ) T from h),he]
      rfl
    exact ⟨fun f x hx => (step x).mp (f x (h x hx) hx),fun f x _ hx => (step x).mpr (f x hx)⟩

structure Restriction (E : M → M → Prop) (X f : M) : Prop where
  trans : Transitive E X
  fn : IsFunction E f X X
  elem : ∀ {n : ℕ} (φ : Formula n) (a b : Fin n → M),
    (∀ i, Rel E f (a i) (b i)) → (RealizeWithin E X φ a ↔ RealizeWithin E X φ b)

theorem restriction {T e X : M} (j : Emb E T e) (hX : Transitive E X) (he : Rel E e X X) :
    Restriction E X (restrict hz e X) := by
  have sub := j.tr X (rel_typed hz j.fn.1.1 he).1
  have hf := restrict_function hz j.fn sub
  refine ⟨hX,⟨⟨?_,hf.1.2⟩,hf.2⟩,?_⟩
  · intro z hz'
    obtain ⟨x,hx,y,_,hp⟩ := hf.1.1 z hz'
    have hxy := ((rel_restrict hz e X x y).mp ⟨z,hp,hz'⟩).1
    exact ⟨x,hx,y,(j.mem hz hxy he).mp hx,hp⟩
  · intro n φ a b hab
    have hg (v : Fin n → M) :
        RealizeWithin E T (guard φ 0 Fin.succ) (extend X v) ↔ RealizeWithin E X φ v :=
      guard_iff φ 0 Fin.succ (extend X v) (T := T) sub
    exact (hg a).symm.trans ((j.within hz _ _ _ (Fin.cases he
      (fun i => ((rel_restrict hz e X _ _).mp (hab i)).1))).trans (hg b))

include hz in
theorem Restriction.rel {X f x y z x' y' z' : M} (j : Restriction E X f)
    (hx : Rel E f x x') (hy : Rel E f y y') (hz' : Rel E f z z') :
    Rel E x y z ↔ Rel E x' y' z' := by
  let p := Emb.graphAt (n := 3) 0 1 2
  let a := extend x (params2 y z)
  let b := extend x' (params2 y' z')
  have hab : ∀ i, Rel E f (a i) (b i) :=
    Fin.cases hx (Fin.cases hy (Fin.cases hz' (fun i => Fin.elim0 i)))
  have ha := fun i => (rel_typed hz j.fn.1.1 (hab i)).1
  have hb := fun i => (rel_typed hz j.fn.1.1 (hab i)).2
  exact (Emb.realize_graphAt 0 1 2 a).symm.trans ((realizeWithin_iff j.trans p a ha).symm.trans
    ((j.elem p.toFormula a b hab).trans ((realizeWithin_iff j.trans p b hb).trans
      (Emb.realize_graphAt 0 1 2 b))))

/-- The rank X and the tag p are individually fixed. The first is the
larger by membership of the two elements of the unique top member. -/
theorem pin_rank {δ ξ p X : M} (hb : IsBerkeley E hz δ) (hξ : E ξ δ)
    (hX : Transitive E X) (hd : E δ X) (hp : E p X) :
    ∃ T ρ e, Emb E T e ∧ E ξ ρ ∧ E ρ δ ∧ ¬ Rel E e ρ ρ ∧
      (∀ x, E x ρ → Rel E e x x) ∧ Rel E e X X ∧ Rel E e p p := by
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
  obtain ⟨ρ,e,hξρ,hρ,he,hmove,hfix,hel⟩ := hb.2.2 T hT ((mT _).mpr (Or.inl hd)) ξ hξ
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
  have hq' : q = X ∨ q = p := (mem_pair hz q X p).mp ((hpair q).mpr (Or.inr rfl))
  have hY' : Y = X ∨ Y = p := (mem_pair hz Y X p).mp ((hpair Y).mpr (Or.inl rfl))
  rcases hY' with rfl|rfl <;> rcases hq' with rfl|rfl
  · exact (not_mem_self hz _ hqY).elim
  · exact ⟨hY,hq⟩
  · exact (not_mem_self hz _ (hX _ hp _ hqY)).elim
  · exact (not_mem_self hz _ hqY).elim

theorem product_mem {β X A B : M} (hX : IsLevel E β X)
    (hl : ∀ i, E i β → E (succ hz i) β) (ha : E A X) (hb : E B X) :
    E (product hz A B) X := by
  have h := isLevel_binaryUnion_mem hz hX hl ha hb
  apply isLevel_downward hz hX (isLevel_power_mem hz hX hl (isLevel_power_mem hz hX hl h))
  intro z hz'
  obtain ⟨a,ha',b,hb',rfl⟩ := (mem_product hz _ _ _).mp hz'
  exact orderedPair_mem_doublePower hz ((mem_binaryUnion hz _ _ _).mpr (.inl ha'))
    ((mem_binaryUnion hz _ _ _).mpr (.inr hb'))

theorem sequence_mem {β X δ s : M} (hX : IsLevel E β X)
    (hl : ∀ i, E i β → E (succ hz i) β) (hδ : E δ β) (hw : E (omega hz) δ)
    (hs : IsFunction E s (omega hz) δ) : E s X :=
  isLevel_downward hz hX (product_mem hz hX hl
    (isLevel_contains_index hz hX _ (hX.1.1 _ hδ _ hw)) (isLevel_contains_index hz hX _ hδ))
    ((relation_iff_subset_product hz _ _ _).mp hs.1.1)

end SmallerLevel

open SmallerLevel

/-- Lemma 2, with the exact pinned pair of the manuscript. As in the
finite-colour conclusion, membership in ω suffices for each colour. -/
theorem smaller_level {δ S h : M} (hb : IsBerkeley E hz δ)
    (hS : ∀ s, E s S ↔ IsFunction E s (omega hz) δ ∧ SequenceCompactness.Increasing E s)
    (hh : IsFunction E h S (omega hz)) :
    ∃ s t c, E s S ∧ E t S ∧ InternalSequenceOrder.Tail E hz s t ∧
      Rel E h s c ∧ Rel E h t c := by
  obtain ⟨β,hβ,hδβ,hl,_⟩ := large_limit hz hb.1.1 hb.2.1
  let X := level hz β hβ
  have hX : IsLevel E β X := isLevel_level hz β hβ
  have tr := isLevel_transitive hz hX
  have hd := isLevel_contains_index hz hX _ hδβ
  have hw := tr _ hd _ hb.2.1
  have seqRank := product_mem hz hX hl hw hd
  have hsX : E S X := by
    apply isLevel_downward hz hX (isLevel_power_mem hz hX hl seqRank)
    intro s hs
    exact (mem_power hz _ _).mpr ((relation_iff_subset_product hz _ _ _).mp ((hS s).mp hs).1.1.1)
  have hhX := isLevel_downward hz hX (product_mem hz hX hl hsX hw)
    ((relation_iff_subset_product hz _ _ _).mp hh.1.1)
  have hp := (pairClosed_iff hz X).mp (isLevel_pairClosed hz hX hl) δ h hd hhX
  obtain ⟨T,ρ,e,j,hωρ,hρ,hmove,hfix,hXX,hpp⟩ := pin_rank hz hb hb.2.1 tr hd hp
  obtain ⟨heδ,heh⟩ := j.unpin hz hpp
  let f := restrict hz e X
  have k : Restriction E X f := restriction hz j tr hXX
  have lift {x y} (hx : E x X) (he : Rel E e x y) : Rel E f x y :=
    (rel_restrict hz _ _ _ _).mpr ⟨he,hx⟩
  have orig {x y} (he : Rel E f x y) : Rel E e x y := ((rel_restrict hz _ _ _ _).mp he).1
  obtain ⟨R,hR⟩ := k.fn.2 ρ (tr _ hd _ hρ)
  have hρR : E ρ R := by
    rcases hb.1.1.2.2 _ hρ _ ((j.mem hz (orig hR) heδ).mp hρ) with he|he|he
    · exact he
    · have hR' := orig hR
      rw [← he] at hR'
      exact (hmove hR').elim
    · exact (not_mem_self hz R ((j.mem hz (hfix R he) (orig hR)).mp he)).elim
  have total (x : M) (hx : E x δ) : ∃ y, E y δ ∧ Rel E f x y := by
    obtain ⟨y,hy⟩ := k.fn.2 x (tr _ hd _ hx)
    exact ⟨y,(j.mem hz (orig hy) heδ).mp hx,hy⟩
  obtain ⟨s,hs,hs0,step⟩ := orbit_of_total hz k.fn.1.2 total hρ
  have inc := orbit_increasing hz j hb.1.1 (orig hR) hρR hs hs0
    (fun i x y hi hx hy => orig (step i x y hi hx hy))
  have hsS := (hS s).mpr ⟨hs,inc⟩
  obtain ⟨t,ht⟩ := k.fn.2 s (sequence_mem hz hX hl hδβ hb.2.1 hs)
  have fixed (i) (hi : E i (omega hz)) : Rel E f i i :=
    lift (tr _ hw _ hi) (hfix i ((isOrdinal_of_mem hb.1.1 hρ).1 _ hωρ i hi))
  obtain ⟨c,hc⟩ := hh.2 s hsS
  have htc := (k.rel hz (lift hhX heh) ht (fixed c (rel_typed hz hh.1.1 hc).2)).mp hc
  have htS := (rel_typed hz hh.1.1 htc).1
  refine ⟨s,t,c,hsS,htS,?_,hc,htc⟩
  intro i y hi
  obtain ⟨x,hx⟩ := hs.2 _ hi
  obtain ⟨z,hz'⟩ := hs.2 _ (succ_mem_omega hz hi)
  have htz := (k.rel hz ht (fixed i hi) (step _ _ _ hi hx hz')).mp hx
  exact ⟨fun hy => ((hS t).mp htS).1.1.2 _ _ _ htz hy ▸ hz',
    fun hy => hs.1.2 _ _ _ hz' hy ▸ htz⟩

end Berkeley
