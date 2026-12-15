import Boffa.InternalFiniteSets
import Boffa.InternalLexProducts
import Boffa.InternalCumulativeProperties
import Boffa.InternalWellOrdering

/-!
# Internal cardinal arithmetic for §2

Finite products and the square law are proved for an arbitrary membership
model of ZF. Minimal counterexamples and all enumeration graphs are internal.
-/

namespace Berkeley.Ranks

open Boffa Boffa.MembershipLanguage Boffa.InternalSets Boffa.InternalOrdinals
  Boffa.InternalCardinalProducts Boffa.InternalCardinals Boffa.InternalInfiniteCardinals
  Boffa.InternalFunctionFormulas Boffa.InternalFunctions Boffa.InternalWellOrdering
  Boffa.InternalRelationOperations Boffa.InternalFunctionRestrictions Boffa.InternalOmega
  Boffa.InternalOrderTypes Boffa.InternalWellOrders Boffa.InternalFiniteSets
  Boffa.InternalFiniteRangeUnion

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

def enumFormula : Formula 2 :=
  ((Formula.member 1 3).and ((functionFormula.rename (ternaryVars 0 1 2)).and
    (.all ((Formula.member 0 3).iff (inRangeAt 1 0))))).exists_.exists_

theorem enum_spec (v : Fin 2 → M) :
    Realize E enumFormula v ↔ Enumerated E (v 1) (v 0) := by
  simp only [enumFormula,realize_exists,realize_and,realize_rename,realize_functionFormula,
    Realize,realize_iff,realize_inRangeAt]
  rfl

theorem enum_nat {n : M} (hn : E n (omega hz)) : Enumerated E (omega hz) n := by
  let f := graph hz (.equal 0 1) Fin.elim0 n n
  refine ⟨n,f,hn,?_,?_⟩
  · apply graph_function hz
    · intro x y z _ _ _ hxy hxz
      exact hxy.symm.trans hxz
    · exact fun x hx => ⟨x,hx,rfl⟩
  · intro y
    constructor
    · exact fun hy => ⟨y,(rel_graph hz _ _ _ _ _ _).mpr ⟨hy,hy,rfl⟩⟩
    · rintro ⟨x,hxy⟩
      exact ((rel_graph hz _ _ _ _ _ _).mp hxy).2.1

theorem enum_product {A n : M} (hA : Enumerated E (omega hz) A) (hn : E n (omega hz)) :
    Enumerated E (omega hz) (product hz n A) := by
  let φ : Formula 3 := ((productAt 0 1 2).and (enumFormula.rename (binaryVars 0 3))).exists_
  let p := params2 A (omega hz)
  have spec (i : M) : Realize E φ (extend i p) ↔ Enumerated E (omega hz) (product hz i A) := by
    simp only [φ,realize_exists,realize_and,realize_productAt,realize_rename,enum_spec]
    change (∃ P, IsProduct E P i A ∧ Enumerated E (omega hz) P) ↔ _
    simp only [isProduct_iff_eq hz,exists_eq_left]
  apply (spec n).mp
  refine omega_induction hz φ p ((spec _).mpr ?_) ?_ n hn
  · apply enumerated_sub hz (enum_nat hz (empty_mem_omega hz))
    intro z hz'
    obtain ⟨x,hx,_⟩ := (mem_product hz _ _ _).mp hz'
    exact (mem_empty hz x hx).elim
  · intro i hi ih
    apply (spec _).mpr
    let B := product hz (succ hz i) A
    let r := graph hz (orderedPairAt 1 2 0) (fun _ : Fin 1 => i) A B
    have hr : IsFunction E r A B := by
      apply graph_function hz
      · intro x y z _ _ _ hy hz'
        exact ((isOrderedPair_iff hz y i x).mp ((realize_orderedPairAt E _ _ _ _).mp hy)).trans
          ((isOrderedPair_iff hz z i x).mp ((realize_orderedPairAt E _ _ _ _).mp hz')).symm
      · intro x hx
        exact ⟨orderedPair hz i x, (mem_product hz _ _ _).mpr
          ⟨i,(mem_succ hz _ _).mpr (Or.inr rfl),x,hx,rfl⟩,
          (realize_orderedPairAt E _ _ _ _).mpr ((isOrderedPair_iff hz _ _ _).mpr rfl)⟩
    obtain ⟨Z,hZ,hrel⟩ := enumerated_image hz hA hr.1 hr.2
    apply enumerated_sub hz (enumerated_union hz ((spec i).mp ih) hZ)
    intro z hz'
    apply (mem_binaryUnion hz _ _ _).mpr
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_product hz _ _ _).mp hz'
    rcases (mem_succ hz _ _).mp ha with ha | rfl
    · exact Or.inl ((mem_product hz _ _ _).mpr ⟨a,ha,b,hb,rfl⟩)
    · exact Or.inr ((hrel _).mpr ⟨b,hb,(rel_graph hz _ _ _ _ _ _).mpr
        ⟨hb,hz',(realize_orderedPairAt E _ _ _ _).mpr ((isOrderedPair_iff hz _ _ _).mpr rfl)⟩⟩)

theorem enum_injects {A : M} (hA : Enumerated E (omega hz) A) :
    ∃ n, E n (omega hz) ∧ Injects E A n := by
  obtain ⟨n,f,hn,hf,hr⟩ := hA
  exact ⟨n,hn,enumerated_injects hz (natural_isOrdinal hz hn) hf hr⟩

noncomputable section
open scoped Classical

/-- Prepend the maximum coordinate before ordering the pairs. -/
def topEntry (E : M → M → Prop) (x y : M) : M := if E x y then y else x

def pack (x y : M) := orderedPair hz (topEntry E x y) (orderedPair hz x y)

def packFormula : Formula 2 :=
  ((orderedPairAt 2 1 0).and
    (((Formula.member 1 0).and (orderedPairAt 3 0 2)).or
     ((Formula.member 1 0).neg.and (orderedPairAt 3 1 2)))).exists_.exists_

theorem pack_spec (x y z : M) :
    Realize E packFormula (extend (orderedPair hz x y) (extend z Fin.elim0)) ↔
      z = pack hz x y := by
  simp only [packFormula,realize_exists,realize_and,realize_or,realize_neg,
    realize_orderedPairAt,Realize,isOrderedPair_iff hz]
  change (∃ a b, orderedPair hz x y = orderedPair hz a b ∧
    ((E a b ∧ z = orderedPair hz b (orderedPair hz x y)) ∨
      (¬ E a b ∧ z = orderedPair hz a (orderedPair hz x y)))) ↔ _
  simp only [orderedPair_eq_iff hz x y, and_assoc,exists_eq_left',pack,topEntry]
  by_cases h : E x y <;> simp [h]

def square (A : M) := product hz A A
def cube (A : M) := product hz A (square hz A)
def packed (A : M) := graph hz packFormula Fin.elim0 (square hz A) (cube hz A)
def triples (A : M) := range hz (packed hz A) (cube hz A)
def firstOrder (A : M) := graph hz (.member 0 1) Fin.elim0 A A

theorem firstOrder_spec (A x y : M) :
    Rel E (firstOrder hz A) x y ↔ E x A ∧ E y A ∧ E x y := by
  rw [firstOrder,rel_graph hz]
  rfl

theorem firstOrder_well {A : M} (hA : IsOrdinal E A) :
    IsWellOrder E (firstOrder hz A) A := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun x _ h => not_mem_self hz x ((firstOrder_spec hz _ _ _).mp h).2.2
  · intro x y z hx _ hz' hxy hyz
    exact (firstOrder_spec hz _ _ _).mpr ⟨hx,hz',hA.2.1 z hz' y
      ((firstOrder_spec hz _ _ _).mp hyz).2.2 x ((firstOrder_spec hz _ _ _).mp hxy).2.2⟩
  · intro x y hx hy
    rcases hA.2.2 x hx y hy with h | h | h
    · exact Or.inl ((firstOrder_spec hz _ _ _).mpr ⟨hx,hy,h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((firstOrder_spec hz _ _ _).mpr ⟨hy,hx,h⟩))
  · intro S hS he
    obtain ⟨x,⟨hx,hmin⟩,_⟩ := least_in_subset hz hA hS he
    exact ⟨x,hx,fun y hy h => hmin y hy ((firstOrder_spec hz _ _ _).mp h).2.2⟩

theorem top_mem {μ x y : M} (hx : E x μ) (hy : E y μ) : E (topEntry E x y) μ := by
  by_cases h : E x y <;> simp [topEntry,h,hx,hy]

theorem packed_injective (μ : M) : IsInjection E (packed hz μ) (square hz μ) (cube hz μ) := by
  apply graph_injection hz
  · intro z a b h _ _ ha hb
    obtain ⟨x,_,y,_,rfl⟩ := (mem_product hz _ _ _).mp h
    exact ((pack_spec hz x y a).mp ha).trans ((pack_spec hz x y b).mp hb).symm
  · intro z h
    obtain ⟨x,hx,y,hy,rfl⟩ := (mem_product hz _ _ _).mp h
    exact ⟨_, (mem_product hz _ _ _).mpr ⟨_,top_mem hx hy,_,h,rfl⟩,(pack_spec hz x y _).mpr rfl⟩
  · intro a b z ha hb _ hza hzb
    obtain ⟨x,_,y,_,rfl⟩ := (mem_product hz _ _ _).mp ha
    obtain ⟨x',_,y',_,rfl⟩ := (mem_product hz _ _ _).mp hb
    exact ((orderedPair_eq_iff hz _ _ _ _).mp
      (((pack_spec hz x y _).mp hza).symm.trans ((pack_spec hz x' y' _).mp hzb))).2

theorem triples_unpack {μ z : M} (h : E z (triples hz μ)) :
    ∃ x y, E x μ ∧ E y μ ∧ z = pack hz x y := by
  obtain ⟨w,hw,r⟩ := (mem_range_typed hz (packed_injective hz μ).1.1.1 z).mp h
  obtain ⟨x,hx,y,hy,rfl⟩ := (mem_product hz _ _ _).mp hw
  exact ⟨x,y,hx,hy,(pack_spec hz x y z).mp ((rel_graph hz _ _ _ _ _ _).mp r).2.2⟩

def tripleOrder (μ : M) := InternalLexProducts.order hz (firstOrder hz μ)
  (InternalOmegaSquared.lexOrder hz μ) μ (square hz μ)

theorem triple_well {μ : M} (hμ : IsOrdinal E μ) :
    IsWellOrder E (tripleOrder hz μ) (triples hz μ) :=
  wellOrder_subset (InternalLexProducts.wellOrder hz (firstOrder_well hz hμ)
    (InternalOmegaSquared.lexOrder_wellOrder hz hμ))
    (fun _ h => ((mem_range hz _ _ _).mp h).1)

theorem triple_bound {μ x y z : M} (hμ : IsOrdinal E μ)
    (hx : E x μ) (hy : E y μ) (hz' : E z (triples hz μ)) (hl : Rel E (tripleOrder hz μ) z (pack hz x y)) :
    E z (cube hz (succ hz (topEntry E x y))) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := triples_unpack hz hz'
  have htop : E (topEntry E a b) (succ hz (topEntry E x y)) := by
    apply (mem_succ hz _ _).mpr
    rcases (InternalLexProducts.lex_pair hz).mp
      ((InternalLexProducts.order_spec hz _ _ _ _ _ _).mp hl).2.2 with h | h
    · exact Or.inl ((firstOrder_spec hz _ _ _).mp h).2.2
    · exact Or.inr h.1
  have hsub := (isOrdinal_succ hz (isOrdinal_of_mem hμ (top_mem hx hy))).1 _ htop
  have hs : E a (succ hz (topEntry E x y)) ∧ E b (succ hz (topEntry E x y)) := by
    by_cases hab : E a b
    · rw [topEntry,if_pos hab] at hsub htop
      exact ⟨hsub a hab,htop⟩
    · rw [topEntry,if_neg hab] at hsub htop
      rcases (hμ.2.2 a ha b hb).resolve_left hab with he | hba
      · exact ⟨htop,he ▸ htop⟩
      · exact ⟨htop,hsub b hba⟩
  exact (mem_product hz _ _ _).mpr ⟨_,htop,_,
    (mem_product hz _ _ _).mpr ⟨_,hs.1,_,hs.2,rfl⟩,rfl⟩

/-- A point indexed by μ in the collapse would place a copy of μ inside
a strictly smaller cube. The inverse and its restriction are ground graphs. -/
theorem square_step {μ : M} (hμ : IsCardinal E μ) (hω : Subset E (omega hz) μ)
    (ih : ∀ β, E β μ → ¬ E β (omega hz) → SquareInjects E β) : SquareInjects E μ := by
  have no_cube (β : M) (hb : E β μ) : ¬ Injects E μ (cube hz β) := by
    intro hc
    by_cases hf : E β (omega hz)
    · obtain ⟨n,hn,h⟩ := enum_injects hz (enum_product hz (enum_product hz (enum_nat hz hf) hf) hf)
      exact hμ.2 n (hω n hn) (injects_trans hz hc h)
    · have h := (squareInjects_iff hz β).mp (ih β hb hf)
      exact hμ.2 β hb (injects_trans hz hc (injects_trans hz
        (injects_product hz (injects_refl hz β) h) h))
  obtain ⟨α,hα,f,hf⟩ := exists_orderType hz (triple_well hz hμ.1)
  have hnot : ¬ E μ α := by
    intro hm
    obtain ⟨z,hz'⟩ := hf.2.1 μ hm
    obtain ⟨x,y,hx,hy,rfl⟩ := triples_unpack hz (rel_typed hz hf.1.1.1.1 hz').1
    apply no_cube _ (infinite_cardinal_successor_closed hz hμ hω _ (top_mem hx hy))
    have hi := (inverse_bijection hz (show IsBijection E f (triples hz μ) α from
      ⟨hf.1,hf.2.1⟩)).1
    have hr := injection_restrict hz hi (hα.1 μ hm)
    refine ⟨_,injection_mono_target (injection_to_range hz hr) ?_⟩
    intro a ha
    obtain ⟨b,hb,r⟩ := (mem_range_typed hz hr.1.1.1 _).mp ha
    have hf' := (rel_inverse hz hf.1.1.1.1 _ _).mp ((rel_restrict hz _ _ _ _).mp r).1
    exact triple_bound hz hμ.1 hx hy (rel_typed hz hf.1.1.1.1 hf').1
      ((hf.2.2 _ _ _ _ hf' hz').mpr hb)
  have hsub : Subset E α μ := by
    rcases ordinal_trichotomy hz hα hμ.1 with h | h | h
    · exact hμ.1.1 _ h
    · exact h ▸ fun _ hv => hv
    · exact (hnot h).elim
  apply (squareInjects_iff hz μ).mpr
  exact injects_trans hz ⟨_,injection_to_range hz (packed_injective hz μ)⟩
    (injects_mono_target ⟨f,hf.1⟩ hsub)

/-- The square law for every infinite ordinal of a model of ZF. -/
theorem square_law {δ : M} (hδ : IsOrdinal E δ) (hω : Subset E (omega hz) δ) :
    SquareInjects E δ := by
  by_contra hbad
  let φ : Formula 2 := ((Formula.member 0 1).neg.and (squareAt 0).neg)
  let p : Fin 1 → M := fun _ => omega hz
  have spec (i : M) : Realize E φ (extend i p) ↔ ¬ E i (omega hz) ∧ ¬ SquareInjects E i := by
    simp only [φ,realize_neg,realize_and,realize_squareAt,Realize]
    rfl
  have ho := isOrdinal_succ hz hδ
  obtain ⟨μ,hm,_⟩ := definable_min hz _ ho φ p
    ⟨δ,(mem_succ hz _ _).mpr (Or.inr rfl),(spec δ).mpr
      ⟨fun h => not_mem_self hz δ (hω _ h),hbad⟩⟩
  have hord := isOrdinal_of_mem ho hm.1
  obtain ⟨hinf,hfail⟩ := (spec μ).mp hm.2.1
  have hωμ : Subset E (omega hz) μ := by
    rcases ordinal_trichotomy hz (omega_isOrdinal hz) hord with h | h | h
    · exact hord.1 _ h
    · exact h ▸ fun _ hv => hv
    · exact (hinf h).elim
  have ih : ∀ β, E β μ → ¬ E β (omega hz) → SquareInjects E β := by
    intro β hb hn
    by_contra h
    exact hm.2.2 β (ho.1 _ hm.1 β hb) ((spec β).mpr ⟨hn,h⟩) hb
  have hcard : IsCardinal E μ := by
    refine ⟨hord,?_⟩
    intro β hb hi
    have hbω : ¬ E β (omega hz) :=
      fun h => (omega_isCardinal hz).2 _ h (injects_mono_domain hz hωμ hi)
    exact hfail (squareInjects_of_mutual hz hi (injects_of_subset hz (hord.1 _ hb)) (ih β hb hbω))
  exact hfail (square_step hz hcard hωμ ih)

/-! ## Rank cuts as lexicographic sums

Use triples (i,x,y) ordered lexicographically in the cube of δ. For
i = 0,1,2,3,4 their blocks in order are δ, ω, ω, ω·ξ, and τ. Thus τ = 0
gives γξ. Taking ξ = δ and τ = ω gives θ + ω. The coordinates of the
two infinite blocks at the start have x = 0. -/

def num : ℕ → M
  | 0 => empty hz
  | n+1 => succ hz (num n)

theorem num_mem (n : ℕ) : E (num hz n) (omega hz) := by
  induction n with
  | zero => exact empty_mem_omega hz
  | succ _ ih => exact succ_mem_omega hz ih

def rankParams (ξ τ : M) : Fin 8 → M :=
  extend ξ (extend (omega hz) (extend (num hz 0) (extend (num hz 1)
    (extend (num hz 2) (extend (num hz 3) (extend (num hz 4) (fun _ => τ)))))))

def blockFormula : Formula 9 :=
  ((orderedPairAt 4 3 0).and ((orderedPairAt 0 2 1).and
    ((((Formula.equal 3 7).and (.equal 2 7))).or
     (((((Formula.equal 3 8).or (.equal 3 9)).and
         ((Formula.equal 2 7).and (.member 1 6)))).or
      ((((Formula.equal 3 10).and ((Formula.member 2 5).and (.member 1 6)))).or
       ((Formula.equal 3 11).and ((Formula.equal 2 7).and (.member 1 12)))))))).exists_.exists_.exists_.exists_

def Blocks (δ ξ τ A : M) : Prop :=
  ∀ z, E z A ↔ E z (cube hz δ) ∧ ∃ i x y,
    z = orderedPair hz i (orderedPair hz x y) ∧
      ((i = num hz 0 ∧ x = num hz 0) ∨
       ((i = num hz 1 ∨ i = num hz 2) ∧ x = num hz 0 ∧ E y (omega hz)) ∨
       (i = num hz 3 ∧ E x ξ ∧ E y (omega hz)) ∨
       (i = num hz 4 ∧ x = num hz 0 ∧ E y τ))

theorem blocks_exist (δ ξ τ : M) : ∃ A, Blocks hz δ ξ τ A := by
  obtain ⟨A,hA⟩ := hz.separation 8 blockFormula (rankParams hz ξ τ) (cube hz δ)
  refine ⟨A,?_⟩
  intro z
  rw [hA]
  simp only [blockFormula,realize_exists,realize_and,realize_or,realize_orderedPairAt,Realize,
    isOrderedPair_iff hz]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i,x,y,q,hz',hq,h⟩
    exact ⟨i,x,y,hz'.trans (congrArg (orderedPair hz i) hq),h⟩
  · rintro ⟨i,x,y,hz',h⟩
    exact ⟨i,x,y,_,hz',rfl,h⟩

def RankCut (δ ξ τ α : M) : Prop :=
  ∃ A, Blocks hz δ ξ τ A ∧ IsOrderType E (tripleOrder hz δ) A α

theorem rankCut_exists (δ ξ τ : M) (hδ : IsOrdinal E δ) :
    ∃! α, RankCut hz δ ξ τ α := by
  obtain ⟨A,hA⟩ := blocks_exist hz δ ξ τ
  have hw : IsWellOrder E (tripleOrder hz δ) A :=
    wellOrder_subset (InternalLexProducts.wellOrder hz (firstOrder_well hz hδ)
      (InternalOmegaSquared.lexOrder_wellOrder hz hδ)) (fun z h => ((hA z).mp h).1)
  obtain ⟨α,hα,hu⟩ := exists_unique_orderType hz hw
  refine ⟨α,⟨A,hA,hα⟩,?_⟩
  rintro β ⟨B,hB,hβ⟩
  have he := hz.extensionality A B (fun z => (hA z).trans (hB z).symm)
  subst B
  exact hu β hβ

/-- Every internally well-ordered subset of the cube of the smaller
infinite ordinal has order type strictly below the larger cardinal. -/
theorem cube_order_bound {δ Δ α A r : M} (hδ : IsOrdinal E δ)
    (hω : Subset E (omega hz) δ) (hΔ : IsCardinal E Δ) (hlt : E δ Δ)
    (hA : Subset E A (cube hz δ)) (ht : IsOrderType E r A α) : E α Δ := by
  obtain ⟨ho,f,hf⟩ := ht
  have hi := (inverse_bijection hz (show IsBijection E f A α from ⟨hf.1,hf.2.1⟩)).1
  have hs := (squareInjects_iff hz δ).mp (square_law hz hδ hω)
  have hcube : Injects E (cube hz δ) δ :=
    injects_trans hz (injects_product hz (injects_refl hz δ) hs) hs
  have hn : ¬ Subset E Δ α := fun h => hΔ.2 δ hlt
    (injects_mono_domain hz h (injects_trans hz (injects_mono_target ⟨_,hi⟩ hA) hcube))
  rcases ordinal_trichotomy hz ho hΔ.1 with h | h | h
  · exact h
  · exact (hn (h ▸ fun _ hv => hv)).elim
  · exact (hn (ho.1 _ h)).elim

theorem rankCut_bound {δ Δ ξ τ α : M} (hδ : IsOrdinal E δ)
    (hω : Subset E (omega hz) δ) (hΔ : IsCardinal E Δ) (hlt : E δ Δ)
    (ht : RankCut hz δ ξ τ α) : E α Δ := by
  obtain ⟨A,hA,hα⟩ := ht
  exact cube_order_bound hz hδ hω hΔ hlt (fun z h => ((hA z).mp h).1) hα

/-- The ordinal θ + ω used as the lower bound on the critical point. -/
theorem theta_plus_omega_lt {δ Δ : M} (hδ : IsOrdinal E δ)
    (hω : Subset E (omega hz) δ) (hΔ : IsCardinal E Δ) (hlt : E δ Δ) :
    ∃! α, RankCut hz δ δ (omega hz) α ∧ E α Δ := by
  obtain ⟨α,hα,hu⟩ := rankCut_exists hz δ δ (omega hz) hδ
  exact ⟨α,⟨hα,rankCut_bound hz hδ hω hΔ hlt hα⟩,fun β hb => hu β hb.1⟩

/-- The first block alone contains a copy of δ, so every cut is above ω. -/
theorem delta_mem_rankCut {δ ξ τ α : M} (hδ : IsCardinal E δ)
    (hω : E (omega hz) δ) (ht : RankCut hz δ ξ τ α) : E δ α := by
  obtain ⟨A,hA,hα,f,hf⟩ := ht
  let z := num hz 0
  have hzδ : E z δ := hδ.1.1 _ hω _ (num_mem hz 0)
  let φ : Formula 3 := ((orderedPairAt 0 3 1).and (orderedPairAt 2 3 0)).exists_
  let p : Fin 1 → M := fun _ => z
  have spec (x y : M) : Realize E φ (extend x (extend y p)) ↔
      y = orderedPair hz z (orderedPair hz z x) := by
    simp only [φ,realize_exists,realize_and,realize_orderedPairAt,isOrderedPair_iff hz]
    change (∃ q, q = orderedPair hz z x ∧ y = orderedPair hz z q) ↔ _
    rw [exists_eq_left]
  have hi : IsInjection E (graph hz φ p δ A) δ A := by
    apply graph_injection hz
    · intro x y w _ _ _ h h'
      exact ((spec _ _).mp h).trans ((spec _ _).mp h').symm
    · intro x hx
      exact ⟨_,(hA _).mpr ⟨(mem_product hz _ _ _).mpr ⟨z,hzδ,_,
        (mem_product hz _ _ _).mpr ⟨z,hzδ,x,hx,rfl⟩,rfl⟩,z,z,x,rfl,Or.inl ⟨rfl,rfl⟩⟩,
        (spec _ _).mpr rfl⟩
    · intro x y w _ _ _ h h'
      have he := ((spec _ _).mp h).symm.trans ((spec _ _).mp h')
      exact ((orderedPair_eq_iff hz _ _ _ _).mp ((orderedPair_eq_iff hz _ _ _ _).mp he).2).2
  let b := orderedPair hz (num hz 1) (orderedPair hz z z)
  have h1δ : E (num hz 1) δ := hδ.1.1 _ hω _ (num_mem hz 1)
  have hb : E b A := (hA b).mpr ⟨(mem_product hz _ _ _).mpr ⟨_,h1δ,_,
    (mem_product hz _ _ _).mpr ⟨_,hzδ,_,hzδ,rfl⟩,rfl⟩,_,_,_,rfl,
    Or.inr (Or.inl ⟨Or.inl rfl,rfl,num_mem hz 0⟩)⟩
  obtain ⟨β,hbβ⟩ := hf.1.1.2 b hb
  have hβα := (rel_typed hz hf.1.1.1.1 hbβ).2
  have hinj : Injects E δ β := by
    have hc := injection_compose hz hi hf.1
    refine ⟨_, injection_mono_target (injection_to_range hz hc) ?_⟩
    intro y hy
    obtain ⟨x,hx,r⟩ := (mem_range_typed hz hc.1.1.1 y).mp hy
    obtain ⟨w,hw,hw'⟩ := (rel_compose hz hi.1.1.1 hf.1.1.1.1 _ _).mp r
    apply (hf.2.2 _ _ _ _ hw' hbβ).mp
    apply (InternalLexProducts.order_spec hz _ _ _ _ _ _).mpr
    have hwA := (rel_typed hz hi.1.1.1 hw).2
    refine ⟨((hA _).mp hwA).1,((hA _).mp hb).1,?_⟩
    rw [(spec _ _).mp ((rel_graph hz _ _ _ _ _ _).mp hw).2.2]
    exact (InternalLexProducts.lex_pair hz).mpr (Or.inl
      ((firstOrder_spec hz _ _ _).mpr ⟨hzδ,h1δ,(mem_succ hz _ _).mpr (Or.inr rfl)⟩))
  rcases ordinal_subset_initial hz hδ.1 (isOrdinal_of_mem hα hβα)
    (cardinal_subset_of_injects hz hδ (isOrdinal_of_mem hα hβα) hinj) with he|he
  · exact he.symm ▸ hβα
  · exact hα.1 _ hβα _ he

theorem omega_mem_rankCut {δ ξ τ α : M} (hδ : IsCardinal E δ)
    (hω : E (omega hz) δ) (ht : RankCut hz δ ξ τ α) : E (omega hz) α := by
  have h := delta_mem_rankCut hz hδ hω ht
  obtain ⟨_,_,ho,_⟩ := ht
  exact ho.1 _ h _ hω

theorem rankCut_limit {δ ξ θ : M} (hδ : IsCardinal E δ) (hω : E (omega hz) δ)
    (ht : RankCut hz δ ξ (empty hz) θ) : ∀ b, E b θ → E (succ hz b) θ := by
  obtain ⟨A,hA,hθ,f,hf⟩ := ht
  intro b hb
  obtain ⟨w,hw⟩ := hf.2.1 b hb
  have hwA := (rel_typed hz hf.1.1.1.1 hw).1
  obtain ⟨hc,i,x,y,rfl,his⟩ := (hA _).mp hwA
  have hh : ∃ i' x' y', E i' δ ∧ E x' δ ∧ E y' δ ∧
      orderedPair hz i (orderedPair hz x y) = orderedPair hz i' (orderedPair hz x' y') := by
    obtain ⟨a,ha,v,hv,he⟩ := (mem_product hz _ _ _).mp hc
    obtain ⟨c,hc',d,hd,rfl⟩ := (mem_product hz _ _ _).mp hv
    exact ⟨a,c,d,ha,hc',hd,he⟩
  obtain ⟨a,c,d,ha,hc',hd,he⟩ := hh
  obtain ⟨rfl,he'⟩ := (orderedPair_eq_iff hz _ _ _ _).mp he
  obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz _ _ _ _).mp he'
  have hsy := infinite_cardinal_successor_closed hz hδ (hδ.1.1 _ hω) _ hd
  let v := orderedPair hz i (orderedPair hz x (succ hz y))
  have hvc : E v (cube hz δ) := (mem_product hz _ _ _).mpr ⟨_,ha,_,
    (mem_product hz _ _ _).mpr ⟨_,hc',_,hsy,rfl⟩,rfl⟩
  have hv : E v A := by
    refine (hA _).mpr ⟨hvc,i,x,succ hz y,rfl,?_⟩
    rcases his with h | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨_,_,l⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h,k,succ_mem_omega hz l⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h,k,succ_mem_omega hz l⟩))
    · exact (mem_empty hz _ l).elim
  obtain ⟨β,hβ⟩ := hf.1.1.2 v hv
  apply InternalOmegaSquared.successor_mem_of_two_steps hz hθ _ (rel_typed hz hf.1.1.1.1 hβ).2
  apply (hf.2.2 _ _ _ _ hw hβ).mp
  exact (InternalLexProducts.order_spec hz _ _ _ _ _ _).mpr ⟨hc,hvc,
    (InternalLexProducts.lex_pair hz).mpr (Or.inr ⟨rfl,
      (InternalOmegaSquared.rel_lexOrder_pair hz hc' hd hc' hsy).mpr
        (Or.inr ⟨rfl,(mem_succ hz _ _).mpr (Or.inr rfl)⟩)⟩)⟩

open Boffa.InternalCumulativeHierarchy Boffa.InternalPairClosedHull

theorem rankCut_domains {δ ξ θ D S : M} (hδ : IsCardinal E δ) (hω : E (omega hz) δ)
    (ht : RankCut hz δ ξ (empty hz) θ) (hd : IsLevel E θ D)
    (hs : ∀ s, E s S → IsFunction E s (omega hz) δ) :
    Subset E (product hz (omega hz) δ) D ∧ Subset E (product hz S (omega hz)) D := by
  have hl := rankCut_limit hz hδ hω ht
  have hδθ := delta_mem_rankCut hz hδ hω ht
  have hV := isLevel_level hz δ hδ.1
  have hδV := isLevel_contains_index hz hV
  have hωV : Subset E (omega hz) (level hz δ hδ.1) := fun y hy => hδV y (hδ.1.1 _ hω y hy)
  have hw : Subset E (product hz (omega hz) δ) (power hz (power hz (level hz δ hδ.1))) := by
    intro z hz'
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_product hz _ _ _).mp hz'
    exact orderedPair_mem_doublePower hz (hωV _ ha) (hδV _ hb)
  have hV' := isLevel_successor hz (isLevel_successor hz hV)
  have hsub := isLevel_mono hz hV' hd (hd.1.1 _ (hl _ (hl _ hδθ)))
  refine ⟨fun z hy => hsub _ (hw z hy),?_⟩
  intro z hz'
  obtain ⟨s,hS,n,hn,rfl⟩ := (mem_product hz _ _ _).mp hz'
  apply (pairClosed_iff hz D).mp (isLevel_pairClosed hz hd hl)
  · apply (isLevel_mem_iff hz hd s).mpr
    refine ⟨_,hl _ (hl _ hδθ),_,hV',?_⟩
    exact fun x hx => hw _ ((relation_iff_subset_product hz _ _ _).mp (hs s hS).1.1 _ hx)
  · exact (isLevel_mono hz hV hd (hd.1.1 _ hδθ)) _ (hωV _ hn)

end
end Berkeley.Ranks
