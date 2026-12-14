import Boffa.InternalUltrafilterTrees
import Boffa.InternalSequenceCons
import Boffa.InternalTreeGrafting
import Boffa.InternalSequenceOrder

/-! Prepending an entry and deleting it on the internally finite nodes of
ultrafilter trees. The tree transformations are actual ground sets. -/
namespace Boffa.InternalTreePrefix

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalFunctionUpdates InternalOmegaSquared InternalFreeUltrafilter InternalUltrafilterTrees
  InternalSequenceCons InternalSequenceOrder SequenceCompactness

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hz : ZFModel E)

local notation "w" => omega hz
local notation "S" => nodes hz w
local notation "zero" => empty hz

theorem empty_node : IsNode E w zero :=
  ⟨InternalFiniteRangeUnion.finiteSequence_empty hz _,by
    intro i j x y h _ _
    obtain ⟨z,_,h⟩ := h
    exact (mem_empty hz z h).elim⟩

theorem cons_subset {a s t p q : M} (hp : Cons E p a s) (hq : Cons E q a t)
    (h : Subset E s t) : Subset E p q := by
  intro z hz'
  rcases (hp z).mp hz' with h0 | ⟨k,l,y,hl,hy,hpair⟩
  · exact (hq z).mpr (Or.inl h0)
  · exact (hq z).mpr (Or.inr ⟨k,l,y,hl,rel_mono h hy,hpair⟩)

theorem cons_subset_iff {a s t p q : M} (hp : Cons E p a s) (hq : Cons E q a t)
    (hs : IsFiniteSequence E s w) : Subset E p q ↔ Subset E s t := by
  refine ⟨?_,cons_subset hp hq⟩
  intro h z hz'
  obtain ⟨n,hn,hs⟩ := (finiteSequence_iff hz s w).mp hs
  obtain ⟨i,hi,y,_,hpair⟩ := hs.1.1 z hz'
  have ho := isOrdinal_of_mem (natural_isOrdinal hz hn) hi
  have hrel := (rel_cons_succ hz ho hp y).mpr ⟨z,hpair,hz'⟩
  have ht := (rel_cons_succ hz ho hq y).mp (rel_mono h hrel)
  obtain ⟨r,hr,hr'⟩ := ht
  have e := (isOrderedPair_iff hz _ _ _).mp hpair
  have e' := (isOrderedPair_iff hz _ _ _).mp hr
  exact (e.trans e'.symm).symm ▸ hr'

theorem cons_node {a s p : M} (ha : E a w) (hs : IsNode E w s) (hp : Cons E p a s)
    (hgt : ∀ i y, Rel E s i y → E a y) : IsNode E w p := by
  refine ⟨cons_finiteSequence hz hs.1 ha hp,?_⟩
  intro i j x y hx hy hj
  rcases (rel_cons hz hp i x).mp hx with ⟨_,rfl⟩ | ⟨k,hk,rfl⟩
  · rcases (rel_cons hz hp j y).mp hy with ⟨rfl,_⟩ | ⟨l,hl,_⟩
    · exact (mem_empty hz i hj).elim
    · exact hgt l y hl
  · rcases (rel_cons hz hp j y).mp hy with ⟨rfl,_⟩ | ⟨l,hl,rfl⟩
    · exact (mem_empty hz _ hj).elim
    · obtain ⟨n,hn,h⟩ := (finiteSequence_iff hz s w).mp hs.1
      have hlw := omega_transitive hz n hn l (rel_typed hz h.1.1 hl).1
      exact hs.2 k l x y hk hl ((succ_mem_succ_iff hz (natural_isOrdinal hz hlw)).mp hj)

theorem node_tail {a s p : M} (hs : IsFiniteSequence E s w)
    (hp : Cons E p a s) (hn : IsNode E w p) :
    IsNode E w s ∧ ∀ i y, Rel E s i y → E a y := by
  obtain ⟨n,hn',hf⟩ := (finiteSequence_iff hz s w).mp hs
  have hw (i y : M) (h : Rel E s i y) : E i w :=
    omega_transitive hz n hn' i (rel_typed hz hf.1.1 h).1
  refine ⟨⟨hs,?_⟩,?_⟩
  · intro i j x y hix hjy hij
    exact hn.2 (succ hz i) (succ hz j) x y
      ((rel_cons_succ hz (natural_isOrdinal hz (hw i x hix)) hp x).mpr hix)
      ((rel_cons_succ hz (natural_isOrdinal hz (hw j y hjy)) hp y).mpr hjy)
      (succ_lt_succ hz (hw j y hjy) hij)
  · intro i y hy
    exact hn.2 zero (succ hz i) a y ((rel_cons_empty hz hp a).mpr rfl)
      ((rel_cons_succ hz (natural_isOrdinal hz (hw i y hy)) hp y).mpr hy)
      (empty_mem_succ hz (natural_isOrdinal hz (hw i y hy)))

theorem exists_node_tail {a p : M} (hp : IsNode E w p) (ha : Rel E p zero a) :
    ∃ s, IsNode E w s ∧ Cons E p a s := by
  obtain ⟨n,hn,hf⟩ := (finiteSequence_iff hz p w).mp hp.1
  rcases natural_eq_empty_or_succ hz hn with rfl | ⟨k,hk,rfl⟩
  · exact (mem_empty hz zero (rel_typed hz hf.1.1 ha).1).elim
  · obtain ⟨s,hs⟩ := exists_tail hz (natural_isOrdinal hz hk) hf
    have hc := head_tail_cons hz hk hf ha hs
    exact ⟨s,(node_tail hz ((finiteSequence_iff hz s w).mpr
      ⟨k,hk,tail_function hz (natural_isOrdinal hz hk) hf hs⟩) hc hp).1,hc⟩

theorem cons_tail_unique {a p s t : M} (hs : IsFiniteSequence E s w)
    (ht : IsFiniteSequence E t w) (hp : Cons E p a s) (hq : Cons E p a t) : s = t :=
  hz.extensionality s t (fun z =>
    ⟨(cons_subset_iff hz hp hq hs).mp (fun _ h => h) z,
      (cons_subset_iff hz hq hp ht).mp (fun _ h => h) z⟩)

theorem append_cons_iff {a b s t p q : M} (hs : IsFiniteSequence E s w)
    (ha : E a w) (hp : Cons E p a s) (hq : Cons E q a t)
    (ht : IsFiniteSequence E t w) :
    Append E p b q ↔ Append E s b t := by
  obtain ⟨n,hn,hf⟩ := (finiteSequence_iff hz s w).mp hs
  have hd := function_domain hz hf
  have hdp := function_domain hz (cons_function hz hn hf ha hp)
  rw [append_iff_update hz hdp,append_iff_update hz hd]
  constructor
  · intro h
    have hs'' : ∀ z, E z t ↔ E z s ∨ z = orderedPair hz n b := by
      have hn' : E (succ hz n) w := succ_mem_omega hz hn
      obtain ⟨m,hm,hft⟩ := (finiteSequence_iff hz t w).mp ht
      intro z
      constructor
      · intro hz'
        obtain ⟨i,hi,y,_,hpz⟩ := hft.1.1 z hz'
        have hii := natural_isOrdinal hz (omega_transitive hz m hm i hi)
        have hrel := (rel_cons_succ hz hii hq y).mpr ⟨z,hpz,hz'⟩
        rw [h,rel_update] at hrel
        rcases hrel with hrel | ⟨he,hy⟩
        · exact Or.inl ((isOrderedPair_iff hz z i y).mp hpz ▸
            (rel_iff_mem_orderedPair hz s i y).mp ((rel_cons_succ hz hii hp y).mp hrel))
        · have e := InternalInfiniteCardinals.ordinal_succ_injective hz hii he
          exact Or.inr (e ▸ hy ▸ (isOrderedPair_iff hz z i y).mp hpz)
      · intro hz'
        rcases hz' with hz' | rfl
        · obtain ⟨i,hi,y,_,hpz⟩ := hf.1.1 z hz'
          have hii := natural_isOrdinal hz (omega_transitive hz n hn i hi)
          have hrel := (rel_cons_succ hz hii hp y).mpr ⟨z,hpz,hz'⟩
          have hrel' : Rel E q (succ hz i) y := by
            rw [h,rel_update]
            exact Or.inl hrel
          exact ((isOrderedPair_iff hz z i y).mp hpz).symm ▸
            (rel_iff_mem_orderedPair hz t i y).mp ((rel_cons_succ hz hii hq y).mp hrel')
        · have hrel : Rel E q (succ hz n) b := by rw [h,rel_update]; exact Or.inr ⟨rfl,rfl⟩
          exact (rel_iff_mem_orderedPair hz t n b).mp
            ((rel_cons_succ hz (natural_isOrdinal hz hn) hq b).mp hrel)
    exact hz.extensionality t _ (fun z => (hs'' z).trans (mem_update hz z s n b).symm)
  · intro h
    apply hz.extensionality q _
    intro z
    rw [hq z,consEntry_iff hz,mem_update hz,hp z,consEntry_iff hz]
    simp only [h,rel_update]
    constructor
    · rintro (h0 | ⟨i,y,hi,he⟩)
      · exact Or.inl (Or.inl h0)
      · rcases hi with hi | ⟨rfl,rfl⟩
        · exact Or.inl (Or.inr ⟨i,y,hi,he⟩)
        · exact Or.inr he
    · rintro ((h0 | ⟨i,y,hi,he⟩) | he)
      · exact Or.inl h0
      · exact Or.inr ⟨i,y,Or.inl hi,he⟩
      · exact Or.inr ⟨n,b,Or.inr ⟨rfl,rfl⟩,he⟩

/-- Nonempty nodes with a common first entry are precisely the lifts of
nodes whose entries all exceed that entry. -/
def Strip (E : M → M → Prop) (nodes a T R : M) : Prop :=
  ∀ s, E s R ↔ E s nodes ∧ ∃ t, E t T ∧ Cons E t a s

def Lift (E : M → M → Prop) (root a R T : M) : Prop :=
  ∀ t, E t T ↔ t = root ∨ ∃ s, E s R ∧ Cons E t a s

theorem exists_strip (a T : M) : ∃ R, Strip E S a T R := by
  let φ : Formula 3 := ((Formula.member 0 3).and (consAt 0 2 1)).exists_
  obtain ⟨R,hR⟩ := hz.separation 2 φ (extend a (extend T Fin.elim0)) S
  exact ⟨R,by
    intro s
    rw [hR s]
    simp only [φ,realize_exists,realize_and,Realize,realize_consAt]
    rfl⟩

theorem exists_lift {a R : M} (ha : E a w) (hR : Subset E R S)
    (hgt : ∀ s, E s R → ∀ i y, Rel E s i y → E a y) :
    ∃ T, Lift E zero a R T ∧ Subset E T S := by
  let φ : Formula 4 := (Formula.equal 0 1).or
    (((Formula.member 0 4).and (consAt 1 3 0)).exists_)
  obtain ⟨T,hT⟩ := hz.separation 3 φ (extend zero (extend a (extend R Fin.elim0))) S
  have h (t : M) : E t T ↔ E t S ∧ (t = zero ∨ ∃ s, E s R ∧ Cons E t a s) := by
    rw [hT t]
    simp only [φ,realize_or,realize_exists,realize_and,Realize,realize_consAt]
    rfl
  refine ⟨T,?_,fun t ht => ((h t).mp ht).1⟩
  intro t
  refine ⟨fun ht => ((h t).mp ht).2,fun ht => (h t).mpr ⟨?_,ht⟩⟩
  rcases ht with rfl | ⟨s,hs,hc⟩
  · exact (mem_nodes hz w zero).mpr (empty_node hz)
  · exact (mem_nodes hz w t).mpr
      (cons_node hz ha ((mem_nodes hz w s).mp (hR s hs)) hc (hgt s hs))


theorem append_zero_cons {a p : M} (hp : Append E zero a p) : Cons E p a zero := by
  have d : InternalFunctionFormulas.IsDomain E zero zero := by
    intro x
    exact ⟨fun hx => (mem_empty hz x hx).elim,fun ⟨y,z,_,hz'⟩ => (mem_empty hz z hz').elim⟩
  intro z
  rw [(append_iff_update hz d).mp hp,mem_update hz,consEntry_iff hz]
  constructor
  · rintro (h | h)
    · exact (mem_empty hz z h).elim
    · exact Or.inl h
  · rintro (h | ⟨i,y,⟨r,_,hr⟩,_⟩)
    · exact Or.inr h
    · exact (mem_empty hz r hr).elim

theorem nonempty_head {t : M} (ht : IsNode E w t) (hne : t ≠ zero) : ∃ a, Rel E t zero a := by
  obtain ⟨n,hn,hf⟩ := (finiteSequence_iff hz t w).mp ht.1
  rcases natural_eq_empty_or_succ hz hn with rfl | ⟨k,hk,rfl⟩
  · apply (hne _).elim
    apply empty_unique hz
    intro z hz'
    obtain ⟨i,hi,_,_,_⟩ := hf.1.1 z hz'
    exact mem_empty hz i hi
  · exact hf.2 zero (empty_mem_succ hz (natural_isOrdinal hz hk))

theorem strip_tree {U a p t T R : M} (ha : E a w) (hT : IsTree E w U S p T)
    (hp : Cons E p a t) (ht : IsNode E w t) (hR : Strip E S a T R) :
    IsTree E w U S t R := by
  have ns {s : M} (hs : E s R) : IsNode E w s := (mem_nodes hz _ _).mp ((hR s).mp hs).1
  refine ⟨fun s hs => ((hR s).mp hs).1,(hR t).mpr ⟨(mem_nodes hz _ _).mpr ht,p,hT.stem,hp⟩,?_,?_,?_⟩
  · intro x y hx hy hxy
    obtain ⟨_,q,hq,hcy⟩ := (hR y).mp hy
    have hnode := (mem_nodes hz _ _).mp (hT.typed q hq)
    have hgt := (node_tail hz (ns hy).1 hcy hnode).2
    have hx' := (mem_nodes hz _ _).mp hx
    obtain ⟨r,hr⟩ := exists_cons hz ((finiteSequence_iff hz x w).mp hx'.1).choose_spec.1
      ((finiteSequence_iff hz x w).mp hx'.1).choose_spec.2 ha
    have hrS := (mem_nodes hz _ _).mpr (cons_node hz ha hx' hr
      (fun i z hh => hgt i z (rel_mono hxy hh)))
    exact (hR x).mpr ⟨hx,r,hT.initialSegments r q hrS hq (cons_subset hr hcy hxy),hr⟩
  · intro x hx
    obtain ⟨_,q,hq,hcx⟩ := (hR x).mp hx
    exact (hT.comparable q hq).elim
      (fun h => Or.inl ((cons_subset_iff hz hcx hp (ns hx).1).mp h))
      (fun h => Or.inr ((cons_subset_iff hz hp hcx ht.1).mp h))
  · intro x hx htx
    obtain ⟨_,q,hq,hcx⟩ := (hR x).mp hx
    obtain ⟨B,hBU,hB⟩ := hT.splits q hq (cons_subset hp hcx htx)
    refine ⟨B,hBU,fun b => (hB b).trans ?_⟩
    apply and_congr_right
    intro hb
    constructor
    · rintro ⟨r,hr,hap⟩
      have hre := rel_mono (InternalTreeGrafting.append_subset hap)
        ((rel_cons_empty hz hcx a).mpr rfl)
      obtain ⟨y,hy,hcy⟩ := exists_node_tail hz ((mem_nodes hz _ _).mp (hT.typed r hr)) hre
      exact ⟨y,(hR y).mpr ⟨(mem_nodes hz _ _).mpr hy,r,hr,hcy⟩,
        (append_cons_iff hz (ns hx).1 ha hcx hcy hy.1).mp hap⟩
    · rintro ⟨y,hy,hap⟩
      obtain ⟨_,r,hr,hcy⟩ := (hR y).mp hy
      exact ⟨r,hr,(append_cons_iff hz (ns hx).1 ha hcx hcy (ns hy).1).mpr hap⟩

theorem lift_tree {U a t p R T : M} (ha : E a w) (hR : IsTree E w U S t R)
    (hT : Lift E zero a R T) (hTS : Subset E T S) (hp : Cons E p a t) :
    IsTree E w U S p T := by
  have ns {s : M} (hs : E s R) : IsNode E w s := (mem_nodes hz _ _).mp (hR.typed s hs)
  have nt {t : M} (ht : E t T) : IsNode E w t := (mem_nodes hz _ _).mp (hTS t ht)
  have nonzero {p s : M} (h : Cons E p a s) : p ≠ zero := by
    intro e
    obtain ⟨z,_,hz'⟩ := (rel_cons_empty hz h a).mpr rfl
    exact mem_empty hz z (e ▸ hz')
  have ht' := ns hR.stem
  refine ⟨hTS,(hT p).mpr (Or.inr ⟨t,hR.stem,hp⟩),?_,?_,?_⟩
  · intro x y hx hy hxy
    by_cases ex : x = zero
    · exact (hT x).mpr (Or.inl ex)
    rcases (hT y).mp hy with rfl | ⟨s,hs,hcy⟩
    · exact (ex (empty_unique hz (fun z hz' => mem_empty hz z (hxy z hz')))).elim
    obtain ⟨b,hb⟩ := nonempty_head hz ((mem_nodes hz _ _).mp hx) ex
    have e := (rel_cons_empty hz hcy b).mp (rel_mono hxy hb)
    subst b
    obtain ⟨r,hr,hcx⟩ := exists_node_tail hz ((mem_nodes hz _ _).mp hx) hb
    have hrs := (cons_subset_iff hz hcx hcy hr.1).mp hxy
    exact (hT x).mpr (Or.inr ⟨r,hR.initialSegments r s ((mem_nodes hz _ _).mpr hr) hs hrs,hcx⟩)
  · intro x hx
    rcases (hT x).mp hx with rfl | ⟨s,hs,hcx⟩
    · exact Or.inl (fun z hz' => (mem_empty hz z hz').elim)
    · exact (hR.comparable s hs).elim (fun h => Or.inl (cons_subset hcx hp h))
        (fun h => Or.inr (cons_subset hp hcx h))
  · intro x hx hpx
    rcases (hT x).mp hx with rfl | ⟨s,hs,hcx⟩
    · exact (nonzero hp (empty_unique hz (fun z hz' => mem_empty hz z (hpx z hz')))).elim
    obtain ⟨B,hBU,hB⟩ := hR.splits s hs ((cons_subset_iff hz hp hcx ht'.1).mp hpx)
    refine ⟨B,hBU,fun b => (hB b).trans ?_⟩
    apply and_congr_right
    intro hb
    constructor
    · rintro ⟨r,hr,hap⟩
      obtain ⟨n,hn,hf⟩ := (finiteSequence_iff hz r w).mp (ns hr).1
      obtain ⟨q,hcq⟩ := exists_cons hz hn hf ha
      exact ⟨q,(hT q).mpr (Or.inr ⟨r,hr,hcq⟩),
        (append_cons_iff hz (ns hs).1 ha hcx hcq (ns hr).1).mpr hap⟩
    · rintro ⟨q,hq,hap⟩
      have hhead := rel_mono (InternalTreeGrafting.append_subset hap)
        ((rel_cons_empty hz hcx a).mpr rfl)
      rcases (hT q).mp hq with rfl | ⟨r,hr,hcr⟩
      · obtain ⟨z,_,hz'⟩ := hhead
        exact (mem_empty hz z hz').elim
      · exact ⟨r,hr,(append_cons_iff hz (ns hs).1 ha hcx hcr (ns hr).1).mp hap⟩

theorem exists_shift_trees {U T : M} (hU : Free E w U) (hT : IsTree E w U S zero T) :
    ∃ a p R Q,
      E a w ∧ Cons E p a zero ∧ IsTree E w U S zero R ∧ IsTree E w U S p Q ∧
      Subset E R T ∧ Subset E Q T ∧ Lift E zero a R Q := by
  obtain ⟨B,hBU,hB⟩ := hT.splits zero hT.stem (fun _ h => h)
  obtain ⟨a,ha⟩ := hU.proper.nonempty B hBU
  obtain ⟨ha,p,hp,hap⟩ := (hB a).mp ha
  have hcp := append_zero_cons hz hap
  obtain ⟨T',hT',hspec⟩ := exists_cone hz hT hp (fun z hz' => (mem_empty hz z hz').elim)
    (fun s hs => ((mem_nodes hz _ _).mp hs).1)
  obtain ⟨A,hA⟩ := exists_strip hz a T'
  have hAT := strip_tree hz ha hT' hcp (empty_node hz) hA
  obtain ⟨R,hR⟩ := exists_meet hz T A
  have hRT := tree_intersection hz hU.proper hT hAT hR
    (fun x hx => ((mem_nodes hz _ _).mp hx).1)
  have hRsub : Subset E R S := hRT.typed
  have hgt : ∀ s, E s R → ∀ i y, Rel E s i y → E a y := by
    intro s hs
    obtain ⟨hsS,t,ht,hc⟩ := (hA s).mp ((hR s).mp hs).2
    exact (node_tail hz ((mem_nodes hz _ _).mp hsS).1 hc
      ((mem_nodes hz _ _).mp (hT'.typed t ht))).2
  obtain ⟨Q,hQ,hQS⟩ := exists_lift hz ha hRsub hgt
  refine ⟨a,p,R,Q,ha,hcp,hRT,lift_tree hz ha hRT hQ hQS hcp,
    (fun s hs => ((hR s).mp hs).1),?_,hQ⟩
  intro t ht
  rcases (hQ t).mp ht with rfl | ⟨s,hs,hc⟩
  · exact hT.stem
  · obtain ⟨_,u,hu,hcu⟩ := (hA s).mp ((hR s).mp hs).2
    exact (cons_unique hz hcu hc) ▸ ((hspec u).mp hu).1

end Boffa.InternalTreePrefix
