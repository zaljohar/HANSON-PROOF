import Boffa.InternalTreePruning

/-! An actual ground family of witness trees can be joined at their
common predecessor. The cone of each chosen successor stays in that
successor's assigned witness tree. -/
namespace Boffa.InternalTreeGrafting

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalFunctionUpdates InternalFreeUltrafilter InternalUltrafilterTrees InternalTreePruning

universe u
variable {M : Type u} {E : M → M → Prop}

def Graft (E : M → M → Prop) (f A : M) : Prop :=
  ∀ x, E x A ↔ ∃ a T, Rel E f a T ∧ E x T

theorem exists_graft (hz : ZFModel E) (f T : M)
    (hsub : ∀ a K, Rel E f a K → Subset E K T) :
    ∃ A, Graft E f A := by
  let φ : Formula 2 := ((relAt 3 1 0).and (Formula.member 2 0)).exists_.exists_
  obtain ⟨A,hA⟩ := hz.separation 1 φ (extend f Fin.elim0) T
  refine ⟨A,?_⟩
  intro x
  rw [hA x]
  simp only [φ,realize_exists,realize_and,realize_relAt,Realize]
  change (E x T ∧ ∃ a K, Rel E f a K ∧ E x K) ↔ ∃ a K, Rel E f a K ∧ E x K
  exact ⟨And.right,fun ⟨a,K,hK,hx⟩ => ⟨hsub a K hK x hx,a,K,hK,hx⟩⟩

theorem append_subset {t a s : M} (h : Append E t a s) : Subset E t s := by
  obtain ⟨_,_,h⟩ := h
  exact fun x hx => (h x).mpr (Or.inl hx)

theorem append_labels_eq (hz : ZFModel E) {t a b s r x : M}
    (hs : Append E t a s) (hr : Append E t b r) (hx : IsFunctional E x)
    (hsx : Subset E s x) (hrx : Subset E r x) : a = b := by
  obtain ⟨n,hn,hsa⟩ := hs
  obtain ⟨m,hm,hrb⟩ := hr
  have en := domain_unique hz hn hm
  subst m
  have hap := (isOrderedPair_iff hz (orderedPair hz n a) n a).mpr rfl
  have hbp := (isOrderedPair_iff hz (orderedPair hz n b) n b).mpr rfl
  exact hx n a b
    ⟨_,hap,hsx _ ((hsa _).mpr (Or.inr hap))⟩
    ⟨_,hbp,hrx _ ((hrb _).mpr (Or.inr hbp))⟩

theorem graft_tree (hz : ZFModel E) {w U S t T X f A : M}
    (hU : Proper E w (fun a => E a U)) (hT : IsTree E w U S t T)
    (hX : E X U) (hf : IsFunction E f X (power hz T))
    (hK : ∀ a K, Rel E f a K → ∃ s, Append E t a s ∧ IsTree E w U S s K)
    (hA : Graft E f A) : IsTree E w U S t A ∧ Subset E A T := by
  classical
  have sub (a K : M) (h : Rel E f a K) : Subset E K T :=
    (mem_power hz K T).mp (rel_typed hz hf.1.1 h).2
  have hAT : Subset E A T := by
    intro x hx
    obtain ⟨a,K,hK,hxK⟩ := (hA x).mp hx
    exact sub a K hK x hxK
  refine ⟨⟨fun x hx => hT.typed x (hAT x hx),?_,?_,fun x hx => hT.comparable x (hAT x hx),?_⟩,hAT⟩
  · obtain ⟨a,ha⟩ := hU.nonempty X hX
    obtain ⟨K,h⟩ := hf.2 a ha
    obtain ⟨s,hs,htree⟩ := hK a K h
    exact (hA t).mpr ⟨a,K,h,htree.initialSegments t s (hT.typed t hT.stem) htree.stem (append_subset hs)⟩
  · intro x y hx hy hxy
    obtain ⟨a,K,h,hyK⟩ := (hA y).mp hy
    obtain ⟨s,hs,htree⟩ := hK a K h
    exact (hA x).mpr ⟨a,K,h,htree.initialSegments x y hx hyK hxy⟩
  · intro x hx htx
    obtain ⟨B,hB⟩ := exists_successor_set hz w A x
    refine ⟨B,?_,hB⟩
    have hBw : Subset E B w := fun y hy => ((hB y).mp hy).1
    by_cases e : x = t
    · subst x
      apply hU.upward X B hX ?_ hBw
      intro a ha
      obtain ⟨K,h⟩ := hf.2 a ha
      obtain ⟨s,hs,htree⟩ := hK a K h
      exact (hB a).mpr ⟨hU.typed X hX a ha,s,(hA s).mpr ⟨a,K,h,htree.stem⟩,hs⟩
    · obtain ⟨a,K,h,hxK⟩ := (hA x).mp hx
      obtain ⟨s,hs,htree⟩ := hK a K h
      have hsx : Subset E s x := by
        rcases htree.comparable x hxK with hxs | hsx
        · rcases no_intermediate hz hs htx hxs with hx | hx
          · exact False.elim (e hx)
          · exact fun z hz' => hx.symm ▸ hz'
        · exact hsx
      obtain ⟨C,hCU,hC⟩ := htree.splits x hxK hsx
      apply hU.upward C B hCU ?_ hBw
      intro y hy
      obtain ⟨hyw,z,hzK,happ⟩ := (hC y).mp hy
      exact (hB y).mpr ⟨hyw,z,(hA z).mpr ⟨a,K,h,hzK⟩,happ⟩

theorem graft_cone_contained (hz : ZFModel E) {w U S t X Y f A a K s : M}
    (hf : IsFunction E f X Y)
    (hK : ∀ a K, Rel E f a K → ∃ s, Append E t a s ∧ IsTree E w U S s K)
    (hA : Graft E f A) (hs : Append E t a s) (ha : Rel E f a K)
    (hnode : ∀ x, E x S → IsFiniteSequence E x w) :
    ∀ x, E x A → Subset E s x → E x K := by
  intro x hx hsx
  obtain ⟨b,L,hb,hxL⟩ := (hA x).mp hx
  obtain ⟨r,hr,htree⟩ := hK b L hb
  have functional (q : M) (hq : E q L) : IsFunctional E q := by
    obtain ⟨n,hn,hf⟩ := hnode q (htree.typed q hq)
    exact hf.1.2
  have eq : a = b := by
    rcases htree.comparable x hxL with hxr | hrx
    · exact append_labels_eq hz hs hr (functional r htree.stem) (fun z hz' => hxr z (hsx z hz')) (fun _ h => h)
    · exact append_labels_eq hz hs hr (functional x hxL) hsx hrx
  have hKL := hf.1.2 a K L ha (eq.symm ▸ hb)
  exact hKL.symm ▸ hxL

end Boffa.InternalTreeGrafting
