import Boffa.InternalTreePrefix
import Boffa.InternalTreeNameForcing
import Boffa.InternalGroundCones

/-! Deleting the first entry is an actual ground-coded isomorphism of the
two cones used in the ultrafilter forcing argument. -/
namespace Boffa.InternalTreeTailCones

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalRelationOperations InternalFiniteSequences InternalSequenceCons
  InternalFreeUltrafilter InternalUltrafilterTrees InternalTreePrefix InternalTreePureDecision
  InternalTreeNameForcing InternalGroundCones InternalWellOrdering GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop}
variable (hz : ZFModel E) (U : M)

local notation "w" => omega hz
local notation "S" => nodes hz w
local notation "P" => forcing hz U
local notation "r" => orderGraph hz U
local notation "zero" => empty hz

def PairsLifted (E : M → M → Prop) (root a p q : M) : Prop :=
  ∃ s A t B, IsOrderedPair E p s A ∧ IsOrderedPair E q t B ∧ Cons E t a s ∧ Lift E root a A B

def pairsLiftedFormula : Formula 4 :=
  ((orderedPairAt 4 3 2).and ((orderedPairAt 5 1 0).and ((consAt 1 7 3).and
     (.all ((Formula.member 0 1).iff ((Formula.equal 0 7).or
       (((Formula.member 0 4).and (consAt 1 9 0)).exists_))))))).exists_.exists_.exists_.exists_

theorem realize_pairsLiftedFormula (env : Fin 4 → M) :
    Realize E pairsLiftedFormula env ↔ PairsLifted E (env 2) (env 3) (env 0) (env 1) := by
  simp only [pairsLiftedFormula,PairsLifted,Lift,realize_exists,realize_and,realize_orderedPairAt,
    realize_consAt,Realize,realize_iff,realize_or]
  rfl

theorem lift_nonempty {a s t : M} (hp : Cons E t a s) : t ≠ zero := by
  intro e
  obtain ⟨z,_,hz'⟩ := (rel_cons_empty hz hp a).mpr rfl
  exact mem_empty hz z (e ▸ hz')

theorem lift_subset_iff {a A A' B B' : M}
    (hA : Subset E A S) (hA' : Subset E A' S) (ha : E a w)
    (hB : Lift E zero a A B) (hB' : Lift E zero a A' B') :
    Subset E A A' ↔ Subset E B B' := by
  constructor
  · intro h t ht
    rcases (hB t).mp ht with rfl | ⟨s,hs,hs'⟩
    · exact (hB' zero).mpr (Or.inl rfl)
    · exact (hB' t).mpr (Or.inr ⟨s,h s hs,hs'⟩)
  · intro h s hs
    have hn := ((mem_nodes hz w s).mp (hA s hs)).1
    let t := prepend hz hn ha
    have hp : Cons E t a s := cons_prepend hz hn ha
    rcases (hB' t).mp (h t ((hB t).mpr (Or.inr ⟨s,hs,hp⟩))) with e | ⟨s',hs',hp'⟩
    · exact (lift_nonempty hz hp e).elim
    · exact (cons_tail_unique hz ((mem_nodes hz w s').mp (hA' s' hs')).1 hn hp' hp) ▸ hs'

theorem lifted_order {a s A t B s' A' t' B' : M} (ha : E a w)
    (h₁ : IsTree E w U S s A) (h₂ : IsTree E w U S s' A')
    (hp : Cons E t a s) (hp' : Cons E t' a s')
    (hB : Lift E zero a A B) (hB' : Lift E zero a A' B') :
    Stronger E s A s' A' ↔ Stronger E t B t' B' :=
  and_congr (cons_subset_iff hz hp' hp ((mem_nodes hz w s').mp (h₂.typed _ h₂.stem)).1).symm
    (lift_subset_iff hz h₁.typed h₂.typed ha hB hB')

theorem lifted_total {a t R Q s A : M} (ha : E a w)
    (hR : IsTree E w U S zero R) (hcp : Cons E t a zero)
    (hQ : IsTree E w U S t Q) (hlift : Lift E zero a R Q)
    (hA : IsTree E w U S s A) (hAR : Stronger E s A zero R) :
    ∃ b B, IsTree E w U S b B ∧ Stronger E b B t Q ∧
      Cons E b a s ∧ Lift E zero a A B := by
  have hgt : ∀ x, E x A → ∀ i y, Rel E x i y → E a y := by
    intro x hx
    have hn := ((mem_nodes hz w x).mp (hA.typed x hx)).1
    let y := prepend hz hn ha
    have hp : Cons E y a x := cons_prepend hz hn ha
    have hy : E y Q := (hlift y).mpr (Or.inr ⟨x,hAR.2 x hx,hp⟩)
    exact (node_tail hz hn hp ((mem_nodes hz w y).mp (hQ.typed y hy))).2
  obtain ⟨B,hB,hBS⟩ := exists_lift hz ha hA.typed hgt
  have hsn := ((mem_nodes hz w s).mp (hA.typed s hA.stem)).1
  let b := prepend hz hsn ha
  have hb : Cons E b a s := cons_prepend hz hsn ha
  exact ⟨b,B,lift_tree hz ha hA hB hBS hb,
    (lifted_order hz U ha hA hR hb hcp hB hlift).mp hAR,hb,hB⟩

theorem lifted_onto {a t R Q b B : M} (ha : E a w)
    (hR : IsTree E w U S zero R) (hcp : Cons E t a zero)
    (hlift : Lift E zero a R Q)
    (hB : IsTree E w U S b B) (hBQ : Stronger E b B t Q) :
    ∃ s A, IsTree E w U S s A ∧ Stronger E s A zero R ∧
      Cons E b a s ∧ Lift E zero a A B := by
  have hn : b ≠ zero := fun e => lift_nonempty hz hcp
    (empty_unique hz (fun z hz' => mem_empty hz z (e ▸ hBQ.1 z hz')))
  have hbQ := hBQ.2 b hB.stem
  obtain ⟨s,hs,hbs⟩ := ((hlift b).mp hbQ).resolve_left hn
  have hsn := (mem_nodes hz w s).mp (hR.typed s hs)
  obtain ⟨A,hA⟩ := exists_strip hz a B
  have hAT := strip_tree hz ha hB hbs hsn hA
  have hAB : Lift E zero a A B := by
    intro x
    constructor
    · intro hx
      rcases (hlift x).mp (hBQ.2 x hx) with rfl | ⟨y,hy,hy'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y,(hA y).mpr ⟨hR.typed y hy,x,hx,hy'⟩,hy'⟩
    · rintro (rfl | ⟨y,hy,hy'⟩)
      · exact hB.initialSegments zero b ((mem_nodes hz w zero).mpr (empty_node hz))
          hB.stem (fun z hz' => (mem_empty hz z hz').elim)
      · obtain ⟨hyS,z,hzB,hz'⟩ := (hA y).mp hy
        exact (cons_unique hz hz' hy') ▸ hzB
  exact ⟨s,A,hAT,(lifted_order hz U ha hAT hR hbs hcp hAB hlift).mpr hBQ,hbs,hAB⟩

/-- Both cone carriers and the map are ground sets, with the prepend
relation giving the exact graph. -/
theorem exists_tail_cone_iso {a t R Q : M} (ha : E a w)
    (hR : IsTree E w U S zero R) (hcp : Cons E t a zero)
    (hQ : IsTree E w U S t Q) (hlift : Lift E zero a R Q) :
    ∃ C D f, IsCone E (P).carrier r (ofTree hz U hR).val C ∧
      IsCone E (P).carrier r (ofTree hz U hQ).val D ∧ IsConeIso E r C D f ∧
      ∀ p q, Rel E f p q ↔ E p C ∧ E q D ∧ PairsLifted E zero a p q := by
  obtain ⟨C,hC⟩ := exists_cone hz (P).carrier r (ofTree hz U hR).val
  obtain ⟨D,hD⟩ := exists_cone hz (P).carrier r (ofTree hz U hQ).val
  let f := graph hz pairsLiftedFormula (extend zero (extend a Fin.elim0)) C D
  have hf (p q : M) : Rel E f p q ↔ E p C ∧ E q D ∧ PairsLifted E zero a p q := by
    rw [rel_graph hz,realize_pairsLiftedFormula]
    rfl
  have asC {x A : M} (hA : IsTree E w U S x A) :
      E (ofTree hz U hA).val C ↔ Stronger E x A zero R := by
    rw [hC,(order_spec hz U (ofTree hz U hA) (ofTree hz U hR)),le_ofTree hz U hR hA]
    exact ⟨And.right,fun h => ⟨(ofTree hz U hA).property,h⟩⟩
  have asD {x B : M} (hB : IsTree E w U S x B) :
      E (ofTree hz U hB).val D ↔ Stronger E x B t Q := by
    rw [hD,(order_spec hz U (ofTree hz U hB) (ofTree hz U hQ)),le_ofTree hz U hQ hB]
    exact ⟨And.right,fun h => ⟨(ofTree hz U hB).property,h⟩⟩
  have read {p s A : M} (hpP : E p (P).carrier) (hp : IsOrderedPair E p s A) :
      IsTree E w U S s A := by
    obtain ⟨t,T,ht,h⟩ := (condition_spec hz U p).mp hpP
    have he := (orderedPair_eq_iff hz s A t T).mp
      (((isOrderedPair_iff hz _ _ _).mp hp).symm.trans ((isOrderedPair_iff hz _ _ _).mp ht))
    exact he.1.symm ▸ he.2.symm ▸ h
  have total : ∀ p, E p C → ∃ q, Rel E f p q := by
    intro p hp
    obtain ⟨s,A,hA,hp'⟩ := read_condition hz U ⟨p,((hC p).mp hp).1⟩
    have e : p = (ofTree hz U hA).val := congrArg Subtype.val hp'
    rw [e] at hp ⊢
    obtain ⟨b,B,hB,hBQ,hbs,hLB⟩ := lifted_total hz U ha hR hcp hQ hlift hA (asC hA |>.mp hp)
    exact ⟨(ofTree hz U hB).val,(hf _ _).mpr
      ⟨hp,(asD hB).mpr hBQ,s,A,b,B,(isOrderedPair_iff hz _ _ _).mpr rfl,
        (isOrderedPair_iff hz _ _ _).mpr rfl,hbs,hLB⟩⟩
  have onto : ∀ q, E q D → ∃ p, Rel E f p q := by
    intro q hq
    obtain ⟨b,B,hB,hq'⟩ := read_condition hz U ⟨q,((hD q).mp hq).1⟩
    have e : q = (ofTree hz U hB).val := congrArg Subtype.val hq'
    rw [e] at hq ⊢
    obtain ⟨s,A,hA,hAR,hbs,hLB⟩ := lifted_onto hz U ha hR hcp hlift hB (asD hB |>.mp hq)
    exact ⟨(ofTree hz U hA).val,(hf _ _).mpr
      ⟨(asC hA).mpr hAR,hq,s,A,b,B,(isOrderedPair_iff hz _ _ _).mpr rfl,
        (isOrderedPair_iff hz _ _ _).mpr rfl,hbs,hLB⟩⟩
  refine ⟨C,D,f,hC,hD,?_,hf⟩
  refine ⟨⟨⟨⟨⟨graph_relation hz _ _ _ _,?_⟩,total⟩,?_⟩,onto⟩,?_⟩
  · intro p q q' h h'
    obtain ⟨_,_,s,A,b,B,hp,hq,hb,hB⟩ := (hf p q).mp h
    obtain ⟨_,_,s',A',b',B',hp',hq',hb',hB'⟩ := (hf p q').mp h'
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz s A s' A').mp
      (((isOrderedPair_iff hz _ _ _).mp hp).symm.trans ((isOrderedPair_iff hz _ _ _).mp hp'))
    have eb := cons_unique hz hb hb'
    have eB := hz.extensionality B B' (fun x => (hB x).trans (hB' x).symm)
    exact ((isOrderedPair_iff hz _ _ _).mp hq).trans
      (eb ▸ eB ▸ ((isOrderedPair_iff hz _ _ _).mp hq').symm)
  · intro p p' q h h'
    obtain ⟨hpC,_,s,A,b,B,hp,hq,hb,hB⟩ := (hf p q).mp h
    obtain ⟨hpC',_,s',A',b',B',hp',hq',hb',hB'⟩ := (hf p' q).mp h'
    obtain ⟨rfl,rfl⟩ := (orderedPair_eq_iff hz b B b' B').mp
      (((isOrderedPair_iff hz _ _ _).mp hq).symm.trans ((isOrderedPair_iff hz _ _ _).mp hq'))
    have hA := read ((hC p).mp hpC).1 hp
    have hA' := read ((hC p').mp hpC').1 hp'
    have eA := hz.extensionality A A' (fun x =>
      ⟨(lift_subset_iff hz hA.typed hA'.typed ha hB hB').mpr (fun _ h => h) x,
        (lift_subset_iff hz hA'.typed hA.typed ha hB' hB).mpr (fun _ h => h) x⟩)
    have et := cons_tail_unique hz ((mem_nodes hz _ _).mp (hA.typed s hA.stem)).1
      ((mem_nodes hz _ _).mp (hA'.typed s' hA'.stem)).1 hb hb'
    exact ((isOrderedPair_iff hz _ _ _).mp hp).trans
      (et ▸ eA ▸ ((isOrderedPair_iff hz _ _ _).mp hp').symm)
  · intro p p' q q' h h'
    obtain ⟨hpC,hqD,s,A,b,B,hp,hq,hb,hB⟩ := (hf p q).mp h
    obtain ⟨hpC',hqD',s',A',b',B',hp',hq',hb',hB'⟩ := (hf p' q').mp h'
    have hA := read ((hC p).mp hpC).1 hp
    have hA' := read ((hC p').mp hpC').1 hp'
    have hQ := read ((hD q).mp hqD).1 hq
    have hQ' := read ((hD q').mp hqD').1 hq'
    rw [(isOrderedPair_iff hz _ _ _).mp hp,(isOrderedPair_iff hz _ _ _).mp hp',
      (isOrderedPair_iff hz _ _ _).mp hq,(isOrderedPair_iff hz _ _ _).mp hq']
    exact (order_spec hz U (ofTree hz U hA) (ofTree hz U hA')).trans
      ((le_ofTree hz U hA' hA).trans ((lifted_order hz U ha hA hA' hb hb' hB hB').trans
        ((le_ofTree hz U hQ' hQ).symm.trans (order_spec hz U (ofTree hz U hQ) (ofTree hz U hQ')).symm)))

end Boffa.InternalTreeTailCones
