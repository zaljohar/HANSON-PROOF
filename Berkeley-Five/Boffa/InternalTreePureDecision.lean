import Boffa.InternalTreeGrafting
import Boffa.InternalChoiceSelection

/-! Pure decision for two actual ground codes of regular open decisions.
This isolates the tree argument from the full-name forcing truth lemma. -/
namespace Boffa.InternalTreePureDecision

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences InternalChoice
  InternalChoiceSelection InternalFreeUltrafilter InternalUltrafilterTrees InternalTreePruning
  InternalTreeGrafting InternalHistoryInvariant

universe u
variable {M : Type u} {E : M → M → Prop}

def Stronger (E : M → M → Prop) (s Q t T : M) : Prop :=
  Subset E t s ∧ Subset E Q T

structure RegularCode (hz : ZFModel E) (w U S D : M) : Prop where
  downward : ∀ t T s Q, IsTree E w U S t T → IsTree E w U S s Q → Stronger E s Q t T →
    E (orderedPair hz t T) D → E (orderedPair hz s Q) D
  regular : ∀ t T, IsTree E w U S t T →
    (∀ s Q, IsTree E w U S s Q → Stronger E s Q t T →
      ∃ r P, IsTree E w U S r P ∧ Stronger E r P s Q ∧ E (orderedPair hz r P) D) →
    E (orderedPair hz t T) D

theorem stronger_trans {s Q t T r P : M} :
    Stronger E s Q t T → Stronger E t T r P → Stronger E s Q r P :=
  fun h₁ h₂ => ⟨fun x hx => h₁.1 x (h₂.1 x hx),fun x hx => h₂.2 x (h₁.2 x hx)⟩

def Pure (hz : ZFModel E) (w U S T D t K : M) : Prop :=
  IsTree E w U S t K ∧ Subset E K T ∧ E (orderedPair hz t K) D

def pureAt {k} (w U S T D t K : Fin k) : Formula k :=
  (treeAt w U S t K).and ((subsetAt K T).and
    (((orderedPairAt 0 t.succ K.succ).and (Formula.member 0 D.succ)).exists_))

theorem realize_pureAt (hz : ZFModel E) {k} (w U S T D t K : Fin k) (env : Fin k → M) :
    Realize E (pureAt w U S T D t K) env ↔
      Pure hz (env w) (env U) (env S) (env T) (env D) (env t) (env K) := by
  simp only [pureAt,Pure,realize_and,realize_treeAt,realize_subsetAt,realize_exists,
    realize_orderedPairAt,Realize,isOrderedPair_iff hz]
  change (IsTree E (env w) (env U) (env S) (env t) (env K) ∧ Subset E (env K) (env T) ∧
    ∃ p, p = orderedPair hz (env t) (env K) ∧ E p (env D)) ↔ _
  rw [exists_eq_left]

def childWitnessAt {k} (w U S T D t a K : Fin k) : Formula k :=
  ((appendAt t.succ a.succ 0).and (pureAt w.succ U.succ S.succ T.succ D.succ 0 K.succ)).exists_

theorem realize_childWitness (hz : ZFModel E) {k} (w U S T D t a K : Fin k) (env : Fin k → M) :
    Realize E (childWitnessAt w U S T D t a K) env ↔
      ∃ s, Append E (env t) (env a) s ∧ Pure hz (env w) (env U) (env S) (env T) (env D) s (env K) := by
  simp only [childWitnessAt,realize_exists,realize_and,realize_appendAt,realize_pureAt hz]
  rfl

theorem joins_decisions (hz : ZFModel E) (hc : Choice E) {w U S t T X D : M}
    (hU : Proper E w (fun a => E a U)) (hT : IsTree E w U S t T)
    (hX : E X U) (hD : RegularCode hz w U S D)
    (hnode : ∀ x, E x S → IsFiniteSequence E x w)
    (he : ∀ a, E a X → ∃ s K, Append E t a s ∧ Pure hz w U S T D s K) :
    ∃ P, Pure hz w U S T D t P := by
  let φ : Formula 8 := childWitnessAt 2 3 4 5 6 7 0 1
  let env : Fin 6 → M := extend w (extend U (extend S (extend T (extend D (extend t Fin.elim0)))))
  obtain ⟨f,hf,hf'⟩ := bounded_selection hz hc φ env X (power hz T) (by
    intro a ha
    obtain ⟨s,K,hs,hK⟩ := he a ha
    exact ⟨K,(mem_power hz K T).mpr hK.2.1,(realize_childWitness hz 2 3 4 5 6 7 0 1 _).mpr ⟨s,hs,hK⟩⟩)
  have witness (a K : M) (h : Rel E f a K) : ∃ s, Append E t a s ∧ Pure hz w U S T D s K :=
    (realize_childWitness hz 2 3 4 5 6 7 0 1 _).mp (hf' a K h)
  have hK (a K : M) (h : Rel E f a K) : ∃ s, Append E t a s ∧ IsTree E w U S s K := by
    obtain ⟨s,hs,hK⟩ := witness a K h
    exact ⟨s,hs,hK.1⟩
  obtain ⟨P,hP⟩ := exists_graft hz f T (fun a K h => (mem_power hz K T).mp (rel_typed hz hf.1.1 h).2)
  obtain ⟨hPT,hPsub⟩ := graft_tree hz hU hT hX hf hK hP
  refine ⟨P,hPT,hPsub,hD.regular t P hPT ?_⟩
  have enter (x Q : M) (hx : x ≠ t) (hQ : IsTree E w U S x Q) (htu : Stronger E x Q t P) :
      E (orderedPair hz x Q) D := by
    have hxP := htu.2 x hQ.stem
    obtain ⟨a,K,h,hxK⟩ := (hP x).mp hxP
    obtain ⟨s,hs,htree,hKT,hKD⟩ := witness a K h
    have hsx : Subset E s x := by
      rcases htree.comparable x hxK with hxs | hsx
      · rcases no_intermediate hz hs htu.1 hxs with e|e
        · exact False.elim (hx e)
        · exact fun p hp => e.symm ▸ hp
      · exact hsx
    apply hD.downward s K x Q htree hQ ⟨hsx,?_⟩ hKD
    intro z hz'
    rcases hQ.comparable z hz' with hzx | hxz
    · exact htree.initialSegments z x (hQ.typed z hz') hxK hzx
    · exact graft_cone_contained hz hf hK hP hs h hnode z (htu.2 z hz') (fun p hp => hxz p (hsx p hp))
  intro x Q hQ hsub
  classical
  by_cases eq : x = t
  · subst x
    obtain ⟨B,hBU,hB⟩ := hQ.splits t hQ.stem (fun _ h => h)
    obtain ⟨a,ha⟩ := hU.nonempty B hBU
    obtain ⟨_,s,hsQ,hs⟩ := (hB a).mp ha
    have hts := append_subset hs
    obtain ⟨K,hK,hK'⟩ := exists_cone hz hQ hsQ hts hnode
    have stronger : Stronger E s K t Q := ⟨hts,fun z hz' => ((hK' z).mp hz').1⟩
    have hne : s ≠ t := by
      intro e
      obtain ⟨n,hn,hs⟩ := hs
      have hna := (isOrderedPair_iff hz _ n a).mpr rfl
      have hpair := (hs (orderedPair hz n a)).mpr (Or.inr hna)
      have hmem := e ▸ hpair
      have hb := (hn n).mpr ⟨a,orderedPair hz n a,hna,hmem⟩
      exact not_mem_self hz n hb
    exact ⟨s,K,hK,stronger,enter s K hne hK (stronger_trans stronger hsub)⟩
  · exact ⟨x,Q,hQ,⟨fun _ h => h,fun _ h => h⟩,enter x Q eq hQ hsub⟩

theorem pure_decision (hz : ZFModel E) (hc : Choice E) {w U S t T D₀ D₁ : M}
    (hU : Free E w U) (hT : IsTree E w U S t T)
    (hnode : ∀ x, E x S → IsFiniteSequence E x w)
    (h₀ : RegularCode hz w U S D₀) (h₁ : RegularCode hz w U S D₁)
    (dense : ∀ x Q, IsTree E w U S x Q → Stronger E x Q t T →
      ∃ y P, IsTree E w U S y P ∧ Stronger E y P x Q ∧
        (E (orderedPair hz y P) D₀ ∨ E (orderedPair hz y P) D₁)) :
    ∃ Q, IsTree E w U S t Q ∧ Subset E Q T ∧
      (E (orderedPair hz t Q) D₀ ∨ E (orderedPair hz t Q) D₁) := by
  classical
  let φ : Formula 7 := ((pureAt 2 3 4 5 6 1 0).exists_).or ((pureAt 2 3 4 5 7 1 0).exists_)
  let env : Fin 6 → M := extend w (extend U (extend S (extend T (extend D₀ (extend D₁ Fin.elim0)))))
  obtain ⟨B,hB⟩ := hz.separation 6 φ env T
  have hB' (x : M) : E x B ↔ E x T ∧ ((∃ K, Pure hz w U S T D₀ x K) ∨ (∃ K, Pure hz w U S T D₁ x K)) := by
    rw [hB x]
    simp only [φ,realize_or,realize_exists,realize_pureAt hz]
    rfl
  have hmark : Subset E B T := fun x hx => ((hB' x).mp hx).1
  have closed : MarkClosed E w U t T B := by
    intro x A hx htx hAU hA
    let ψ : Formula 7 := (childWitnessAt 2 3 4 5 6 7 1 0).exists_
    let env : Fin 6 → M := extend w (extend U (extend S (extend T (extend D₀ (extend x Fin.elim0)))))
    obtain ⟨X,hX⟩ := hz.separation 6 ψ env A
    have hX' (a : M) :
        E a X ↔ E a A ∧ ∃ K s, Append E x a s ∧ Pure hz w U S T D₀ s K := by
      rw [hX a]
      simp only [ψ,realize_exists,realize_childWitness hz]
      rfl
    have choice : ∃ D W : M, RegularCode hz w U S D ∧ (D = D₀ ∨ D = D₁) ∧ E W U ∧
        ∀ a, E a W → ∃ s K, Append E x a s ∧ Pure hz w U S T D s K := by
      by_cases hxU : E X U
      · exact ⟨D₀,X,h₀,Or.inl rfl,hxU,fun a ha => by
          obtain ⟨_,K,s,hs,hK⟩ := (hX' a).mp ha
          exact ⟨s,K,hs,hK⟩⟩
      · have hXw : Subset E X w := fun a ha => hU.proper.typed A hAU a ((hX' a).mp ha).1
        obtain ⟨C,hCU,hC⟩ := (hU.decides X hXw).resolve_left hxU
        obtain ⟨W,hWU,hWA,hWC⟩ := hU.proper.refineBoth A C hAU hCU
        refine ⟨D₁,W,h₁,Or.inr rfl,hWU,?_⟩
        intro a ha
        have haA := hWA a ha
        obtain ⟨_,s,hsT,hsB,hs⟩ := (hA a).mp haA
        rcases ((hB' s).mp hsB).2 with ⟨K,hK⟩|⟨K,hK⟩
        · exact False.elim (((hC a).mp (hWC a ha)).2 ((hX' a).mpr ⟨haA,K,s,hs,hK⟩))
        · exact ⟨s,K,hs,hK⟩
    obtain ⟨D,W,hD,hD',hW,hwitness⟩ := choice
    obtain ⟨base,hbase,base_spec⟩ := exists_cone hz hT hx htx hnode
    have hw' (a : M) (ha : E a W) : ∃ s K, Append E x a s ∧ Pure hz w U S base D s K := by
      obtain ⟨s,K,hs,htree,hKT,hKD⟩ := hwitness a ha
      refine ⟨s,K,hs,htree,?_,hKD⟩
      intro z hz'
      apply (base_spec z).mpr
      refine ⟨hKT z hz',?_⟩
      rcases htree.comparable z hz' with hzs | hsz
      · exact prefixes_comparable hz (hnode z (htree.typed z hz')) (hnode x (hT.typed x hx))
          (hnode s (htree.typed s htree.stem)) hzs (append_subset hs)
      · exact Or.inr (fun r hr => hsz r (append_subset hs r hr))
    obtain ⟨P,hP,hPT,hPD⟩ := joins_decisions hz hc hU.proper hbase hW hD hnode hw'
    have sub : Subset E P T := fun z hz' => ((base_spec z).mp (hPT z hz')).1
    apply (hB' x).mpr
    exact ⟨hx,hD'.elim (fun h => Or.inl ⟨P,hP,sub,h ▸ hPD⟩) (fun h => Or.inr ⟨P,hP,sub,h ▸ hPD⟩)⟩
  have htB : E t B := Classical.byContradiction (fun hn => by
    obtain ⟨Q,hQ,hQT,havoid⟩ := exists_unmarked_tree hz hU hT hnode hmark closed hn
    obtain ⟨y,P,hP,hPQ,hd⟩ := dense t Q hQ ⟨fun _ h => h,hQT⟩
    have hyQ := hPQ.2 y hP.stem
    have hpT : Subset E P T := fun z hz' => hQT z (hPQ.2 z hz')
    exact havoid y hyQ hPQ.1 ((hB' y).mpr
      ⟨hQT y hyQ,hd.elim (fun h => Or.inl ⟨P,hP,hpT,h⟩) (fun h => Or.inr ⟨P,hP,hpT,h⟩)⟩))
  rcases ((hB' t).mp htB).2 with ⟨K,hK⟩ | ⟨K,hK⟩
  · exact ⟨K,hK.1,hK.2.1,Or.inl hK.2.2⟩
  · exact ⟨K,hK.1,hK.2.1,Or.inr hK.2.2⟩

end Boffa.InternalTreePureDecision
