import Boffa.BerkeleyEmbeddings
import Boffa.InternalFreeUltrafilter

/-!
# Section 2. The measure derived from an elementary embedding

All sets, graphs, and sequences in this file are elements of the given
membership structure. In particular countable completeness is relative to
its own natural numbers and applies to its internally coded functions.
-/
namespace Berkeley
open Boffa MembershipLanguage InternalFunctionFormulas InternalSets InternalFunctions
  InternalOmega InternalOrdinals InternalBoundedAbsoluteness InternalFreeUltrafilter
universe u
variable {M : Type u} {E : M → M → Prop}

structure Derived (E : M → M → Prop) (hz : ZFModel E) (κ C U : M) : Prop where
  free : Free E κ U
  nonprincipal : ∀ x, E x κ → ¬ E (singleton hz x) U
  complete : ∀ f, IsFunction E f (omega hz) U →
    ∃ a, E a U ∧ ∀ n b, Rel E f n b → Subset E a b
  homogeneous : ∀ f, IsFunction E f κ C →
    ∃ c a, E c C ∧ E a U ∧ ∀ x, E x a → Rel E f x c

variable {T e κ K C U : M} (hz : ZFModel E)
include hz in

/-- The filter is formed by pure Separation on the power set of κ. -/
theorem exists_seed_filter (e κ : M) :
    ∃ U, ∀ a, E a U ↔ Subset E a κ ∧ ∃ A, Rel E e a A ∧ E κ A := by
  let φ : Formula 3 := .exists_ (.and (relAt 2 1 0) (.member 3 0))
  obtain ⟨U,hU⟩ := hz.separation 2 φ (params2 e κ) (power hz κ)
  refine ⟨U,fun a => ?_⟩
  rw [hU a]
  simp only [φ, mem_power hz, realize_exists, realize_and, realize_relAt]
  rfl

theorem seed_free (j : Emb E T e) (hκ : Rel E e κ K) (hκK : E κ K)
    (hfix : ∀ x, E x κ → Rel E e x x) (hpow : E (power hz κ) T)
    (hU : ∀ a, E a U ↔ Subset E a κ ∧ ∃ A, Rel E e a A ∧ E κ A) :
    Free E κ U := by
  have inT (a : M) (ha : Subset E a κ) : E a T :=
    j.tr _ hpow _ ((mem_power hz _ _).mpr ha)
  refine ⟨⟨fun a ha => ((hU a).mp ha).1,
    (hU κ).mpr ⟨fun _ h => h,K,hκ,hκK⟩,?_,?_,?_⟩,?_,?_⟩
  · intro a ha
    obtain ⟨_,A,hA,hκA⟩ := (hU a).mp ha
    apply Classical.byContradiction
    intro hn
    have H := j.two hz (.allIn 0 .falsum) hA hκ
    exact H.mp (fun x hx => hn ⟨x,hx⟩) κ hκA
  · intro a b ha hab hb
    obtain ⟨_,A,hA,hκA⟩ := (hU a).mp ha
    obtain ⟨B,hB⟩ := j.fn.2 b (inT b hb)
    exact (hU b).mpr ⟨hb,B,hB,(j.incl hz hA hB).mp hab κ hκA⟩
  · intro a b ha hb
    obtain ⟨haκ,A,hA,hκA⟩ := (hU a).mp ha
    obtain ⟨_,B,hB,hκB⟩ := (hU b).mp hb
    obtain ⟨c,hc⟩ := exists_meet hz a b
    have hca : Subset E c a := fun x hx => ((hc x).mp hx).1
    have hcκ : Subset E c κ := fun x hx => haκ x (hca x hx)
    obtain ⟨Z,hZ⟩ := j.fn.2 c (inT c hcκ)
    have H := j.three hz (.allIn 0 (.implies (.member 0 2) (.member 0 3))) hA hB hZ
    have hκZ : E κ Z := H.mp (fun x hx hy => (hc x).mpr ⟨hx,hy⟩) κ hκA hκB
    exact ⟨c,(hU c).mpr ⟨hcκ,Z,hZ,hκZ⟩,hca,fun x hx => ((hc x).mp hx).2⟩
  · intro a ha
    obtain ⟨A,hA⟩ := j.fn.2 a (inT a ha)
    by_cases h : E κ A
    · exact Or.inl ((hU a).mpr ⟨ha,A,hA,h⟩)
    obtain ⟨b,hb⟩ := exists_complement hz κ a
    have hbκ : Subset E b κ := fun x hx => ((hb x).mp hx).1
    obtain ⟨B,hB⟩ := j.fn.2 b (inT b hbκ)
    have H := j.three hz (.allIn 0 (.implies (.neg (.member 0 2)) (.member 0 3))) hκ hA hB
    have hκB : E κ B := H.mp (fun x hx hy => (hb x).mpr ⟨hx,hy⟩) κ hκK h
    exact Or.inr ⟨b,(hU b).mpr ⟨hbκ,B,hB,hκB⟩,hb⟩
  · rintro a ha ⟨n,hn,ht⟩
    obtain ⟨A,hA⟩ := j.fn.2 a (inT a ha)
    have H := j.three hz (.allIn 0 (.implies (.member 2 0) (.member 0 3))) hκ (hfix n hn) hA
    exact (hU a).mpr ⟨ha,A,hA,H.mp ht κ hκK hn⟩

theorem seed_nonprincipal (j : Emb E T e) (hfix : ∀ x, E x κ → Rel E e x x)
    (hU : ∀ a, E a U ↔ Subset E a κ ∧ ∃ A, Rel E e a A ∧ E κ A) :
    ∀ x, E x κ → ¬ E (singleton hz x) U := by
  intro x hx hs
  obtain ⟨_,A,hA,hκA⟩ := (hU _).mp hs
  have H := j.two hz (.allIn 0 (.equal 0 2)) hA (hfix x hx)
  have eq : κ = x := H.mp (fun y hy => (mem_singleton hz y x).mp hy) κ hκA
  exact not_mem_self hz κ (eq.symm ▸ hx)

/-- A bounded formula for a point lying in every entry of a sequence.
The slots are [x,ω,P,f], where P is the power set of κ. -/
private def allEntries : BoundedFormula 4 :=
  .allIn 1 (.existsIn 3 (.and (Emb.graphAt 5 1 0) (.member 2 0)))

private theorem allEntries_spec (a : Fin 4 → M) :
    Realize E allEntries.toFormula a ↔
      ∀ n, E n (a 1) → ∃ b, E b (a 2) ∧ Rel E (a 3) n b ∧ E (a 0) b := by
  simp only [allEntries, realize_allIn, realize_existsIn, BoundedFormula.toFormula_and,
    realize_and, Emb.realize_graphAt]
  rfl

theorem seed_complete (j : Emb E T e) (hκ : Rel E e κ K) (hκK : E κ K)
    (hw : Rel E e (omega hz) (omega hz)) (hwκ : E (omega hz) κ) (ho : IsOrdinal E κ)
    (hfix : ∀ x, E x κ → Rel E e x x) (hpow : E (power hz κ) T)
    (hseq : ∀ f, IsFunction E f (omega hz) (power hz κ) → E f T)
    (hU : ∀ a, E a U ↔ Subset E a κ ∧ ∃ A, Rel E e a A ∧ E κ A)
    (f : M) (hf : IsFunction E f (omega hz) U) :
    ∃ a, E a U ∧ ∀ n b, Rel E f n b → Subset E a b := by
  let w := omega hz
  let P := power hz κ
  have hUP : Subset E U P := fun b hb => (mem_power hz _ _).mpr ((hU b).mp hb).1
  have hfP : IsFunction E f w P := by
    refine ⟨⟨?_,hf.1.2⟩,hf.2⟩
    intro z h
    obtain ⟨x,hx,y,hy,hp⟩ := hf.1.1 z h
    exact ⟨x,hx,y,hUP _ hy,hp⟩
  obtain ⟨F,hF⟩ := j.fn.2 f (hseq f hfP)
  obtain ⟨P',hP'⟩ := j.fn.2 P hpow
  obtain ⟨a,ha⟩ := hz.separation 3 allEntries.toFormula (extend w (params2 P f)) κ
  have haκ : Subset E a κ := fun x hx => ((ha x).mp hx).1
  obtain ⟨A,hA⟩ := j.fn.2 a (j.tr _ hpow _ ((mem_power hz a κ).mpr haκ))
  have transfer := j.bounded hz
    (.allIn 0 (.implies (allEntries.rename (Fin.cases 0 (Fin.cases 2 (Fin.cases 3 (fun _ => 4)))))
      (.member 0 5)))
    (extend κ (extend w (extend P (params2 f a))))
    (extend K (extend w (extend P' (params2 F A))))
    (Fin.cases hκ (Fin.cases hw (Fin.cases hP' (Fin.cases hF (Fin.cases hA (fun i => Fin.elim0 i))))))
  have hκA : E κ A := by
    have tr : (∀ x, E x κ → (∀ n, E n w → ∃ b, E b P ∧ Rel E f n b ∧ E x b) → E x a) ↔
        (∀ x, E x K → (∀ n, E n w → ∃ b, E b P' ∧ Rel E F n b ∧ E x b) → E x A) := by
      have imp {n} (p q : BoundedFormula n) (a : Fin n → M) :
          Realize E (p.implies q).toFormula a ↔
            (Realize E p.toFormula a → Realize E q.toFormula a) := Iff.rfl
      simp only [realize_allIn, imp, BoundedFormula.toFormula_rename, realize_rename,
        allEntries_spec] at transfer
      exact transfer
    refine tr.mp ?_ κ hκK ?_
    · intro x hx h
      exact (ha x).mpr ⟨hx,(allEntries_spec _).mpr h⟩
    · intro n hn
      obtain ⟨b,hb⟩ := hf.2 n hn
      have hbU := (rel_typed hz hf.1.1 hb).2
      obtain ⟨_,B,hB,hκB⟩ := (hU b).mp hbU
      exact ⟨B,(j.mem hz hB hP').mp (hUP b hbU),
        (j.rel hz hF (hfix n (ho.1 _ hwκ _ hn)) hB).mp hb,hκB⟩
  refine ⟨a,(hU a).mpr ⟨haκ,A,hA,hκA⟩,?_⟩
  intro n b hb x hx
  obtain ⟨b',_,hb',hxb'⟩ :=
    (allEntries_spec _).mp ((ha x).mp hx).2 n (rel_typed hz hf.1.1 hb).1
  exact hf.1.2 n b' b hb' hb ▸ hxb'

theorem seed_homogeneous (j : Emb E T e) (hκ : Rel E e κ K) (hκK : E κ K)
    (hpow : E (power hz κ) T) (hC : Rel E e C C)
    (hCfix : ∀ x, E x C → Rel E e x x)
    (hfun : ∀ f, IsFunction E f κ C → E f T)
    (hU : ∀ a, E a U ↔ Subset E a κ ∧ ∃ A, Rel E e a A ∧ E κ A)
    (f : M) (hf : IsFunction E f κ C) :
    ∃ c a, E c C ∧ E a U ∧ ∀ x, E x a → Rel E f x c := by
  obtain ⟨F,hF⟩ := j.fn.2 f (hfun f hf)
  have H := j.three hz (.allIn 0 (.existsIn 2 (Emb.graphAt 4 1 0))) hκ hC hF
  simp only [realize_allIn,realize_existsIn,Emb.realize_graphAt] at H
  have total : ∀ x, E x κ → ∃ y, E y C ∧ Rel E f x y := by
    intro x hx
    obtain ⟨y,hy⟩ := hf.2 x hx
    exact ⟨y,(rel_typed hz hf.1.1 hy).2,hy⟩
  obtain ⟨c,hc,hFc⟩ := H.mp total κ hκK
  obtain ⟨a,ha⟩ := hz.separation 2 (relAt 1 0 2) (params2 f c) κ
  have spec (x : M) : E x a ↔ E x κ ∧ Rel E f x c :=
    (ha x).trans (and_congr_right (fun _ => realize_relAt _ _ _ _ _))
  have haκ : Subset E a κ := fun x hx => ((spec x).mp hx).1
  obtain ⟨A,hA⟩ := j.fn.2 a (j.tr _ hpow _ ((mem_power hz a κ).mpr haκ))
  have J := j.four hz (.allIn 0 (.implies (Emb.graphAt 2 0 3) (.member 0 4))) hκ hF (hCfix c hc) hA
  change (∀ x, E x κ → Realize E (Emb.graphAt 2 0 3).toFormula
    (extend x (extend κ (extend f (params2 c a)))) → E x a) ↔
    (∀ x, E x K → Realize E (Emb.graphAt 2 0 3).toFormula
    (extend x (extend K (extend F (params2 c A)))) → E x A) at J
  simp only [Emb.realize_graphAt] at J
  have hκA : E κ A := J.mp (fun x hx h => (spec x).mpr ⟨hx,h⟩) κ hκK hFc
  exact ⟨c,a,hc,(hU a).mpr ⟨haκ,A,hA,hκA⟩,fun x hx => ((spec x).mp hx).2⟩

/-- The seed measure of Lemma 3, with separate closure assumptions on
the transitive set and the pointwise fixed family of colors. -/
theorem derive (j : Emb E T e) (hκ : Rel E e κ K) (hκK : E κ K)
    (hw : Rel E e (omega hz) (omega hz)) (hwκ : E (omega hz) κ) (ho : IsOrdinal E κ)
    (hfix : ∀ x, E x κ → Rel E e x x) (hpow : E (power hz κ) T)
    (hseq : ∀ f, IsFunction E f (omega hz) (power hz κ) → E f T)
    (hC : Rel E e C C) (hCfix : ∀ x, E x C → Rel E e x x)
    (hfun : ∀ f, IsFunction E f κ C → E f T) :
    ∃ U, Derived E hz κ C U := by
  obtain ⟨U,hU⟩ := exists_seed_filter hz e κ
  exact ⟨U, seed_free hz j hκ hκK hfix hpow hU, seed_nonprincipal hz j hfix hU,
    seed_complete hz j hκ hκK hw hwκ ho hfix hpow hseq hU,
    seed_homogeneous hz j hκ hκK hpow hC hCfix hfun hU⟩

end Berkeley
