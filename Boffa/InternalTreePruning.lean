import Boffa.InternalUltrafilterTrees

/-! The pruning step of pure decision. If marked nodes satisfy the
ultrafilter closure condition, an unmarked stem admits an actual
condition whose entire splitting part consists of unmarked nodes. -/
namespace Boffa.InternalTreePruning

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalHistoryInvariant InternalFreeUltrafilter InternalUltrafilterTrees

universe u
variable {M : Type u} {E : M → M → Prop}

def Avoids (E : M → M → Prop) (t B x : M) : Prop :=
  ∀ p, E p B → Subset E t p → Subset E p x → False

def avoidsAt {k} (t B x : Fin k) : Formula k :=
  .all ((Formula.member 0 B.succ).implies
    ((subsetAt t.succ 0).implies ((subsetAt 0 x.succ).implies .falsum)))

theorem realize_avoidsAt {k} (t B x : Fin k) (env : Fin k → M) :
    Realize E (avoidsAt t B x) env ↔ Avoids E (env t) (env B) (env x) := by
  simp only [avoidsAt,Avoids,Realize,realize_subsetAt]
  rfl

def MarkClosed (E : M → M → Prop) (w U t T B : M) : Prop :=
  ∀ x A, E x T → Subset E t x → E A U →
    (∀ y, E y A ↔ E y w ∧ ∃ z, E z T ∧ E z B ∧ Append E x y z) → E x B

theorem no_intermediate (hz : ZFModel E) {s x t p : M}
    (ht : Append E s x t) (hsp : Subset E s p) (hpt : Subset E p t) :
    p = s ∨ p = t := by
  classical
  obtain ⟨n,_,ht⟩ := ht
  by_cases h : E (orderedPair hz n x) p
  · refine Or.inr (hz.extensionality p t (fun a => ⟨hpt a,?_⟩))
    intro ha
    rcases (ht a).mp ha with ha | hp
    · exact hsp a ha
    · exact ((isOrderedPair_iff hz a n x).mp hp).symm ▸ h
  · refine Or.inl (hz.extensionality p s (fun a => ⟨?_,hsp a⟩))
    intro ha
    rcases (ht a).mp (hpt a ha) with ha' | hp
    · exact ha'
    · exact False.elim (h (((isOrderedPair_iff hz a n x).mp hp) ▸ ha))

theorem exists_unmarked_tree (hz : ZFModel E) {w U S t T B : M}
    (hU : Free E w U) (hT : IsTree E w U S t T)
    (hnode : ∀ x, E x S → IsFiniteSequence E x w)
    (hmark : Subset E B T) (hclosed : MarkClosed E w U t T B) (ht : ¬ E t B) :
    ∃ Q, IsTree E w U S t Q ∧ Subset E Q T ∧
      ∀ x, E x Q → Subset E t x → ¬ E x B := by
  obtain ⟨Q,hQ⟩ := hz.separation 2 (avoidsAt 1 2 0)
    (extend t (extend B Fin.elim0)) T
  have spec (x : M) : E x Q ↔ E x T ∧ Avoids E t B x :=
    (hQ x).trans (and_congr_right (fun _ => realize_avoidsAt 1 2 0 _))
  have below : Subset E Q T := fun x hx => ((spec x).mp hx).1
  have unmarked (x : M) (hx : E x Q) (htx : Subset E t x) : ¬ E x B :=
    fun h => ((spec x).mp hx).2 x h htx (fun _ h => h)
  refine ⟨Q,⟨fun x hx => hT.typed x (below x hx),?_,?_,fun x hx => hT.comparable x (below x hx),?_⟩,
    below,unmarked⟩
  · refine (spec t).mpr ⟨hT.stem,?_⟩
    intro p hp htp hpt
    have ep := hz.extensionality p t (fun z => ⟨hpt z,htp z⟩)
    exact ht (ep ▸ hp)
  · intro x y hx hy hxy
    exact (spec x).mpr ⟨hT.initialSegments x y hx (below y hy) hxy,
      fun p hp htp hpx => ((spec y).mp hy).2 p hp htp (fun z hz' => hxy z (hpx z hz'))⟩
  · intro x hx htx
    obtain ⟨A,hAU,hA⟩ := hT.splits x (below x hx) htx
    obtain ⟨C,hC⟩ := exists_successor_set hz w B x
    have hC' (y : M) :
        E y C ↔ E y w ∧ ∃ z, E z T ∧ E z B ∧ Append E x y z := by
      constructor
      · intro hy
        obtain ⟨hyw,z,hz',ha⟩ := (hC y).mp hy
        exact ⟨hyw,z,hmark z hz',hz',ha⟩
      · rintro ⟨hyw,z,_,hz',ha⟩
        exact (hC y).mpr ⟨hyw,z,hz',ha⟩
    have hCU : ¬ E C U := fun h => unmarked x hx htx (hclosed x C (below x hx) htx h hC')
    have hCw : Subset E C w := fun y hy => ((hC y).mp hy).1
    obtain ⟨D,hDU,hD⟩ := (hU.decides C hCw).resolve_left hCU
    obtain ⟨V,hVU,hVA,hVD⟩ := hU.proper.refineBoth A D hAU hDU
    obtain ⟨L,hL⟩ := exists_successor_set hz w Q x
    refine ⟨L,hU.proper.upward V L hVU ?_ (fun y hy => ((hL y).mp hy).1),hL⟩
    intro y hy
    obtain ⟨hyw,z,hz',happ⟩ := (hA y).mp (hVA y hy)
    have hzB : ¬ E z B := fun hb => ((hD y).mp (hVD y hy)).2
      ((hC' y).mpr ⟨hyw,z,hz',hb,happ⟩)
    have hxz : Subset E x z := by
      obtain ⟨_,_,h⟩ := happ
      exact fun p hp => (h p).mpr (Or.inl hp)
    have hstay : Avoids E t B z := by
      intro p hp htp hpz
      have hc := prefixes_comparable hz (hnode p (hT.typed p (hmark p hp)))
        (hnode x (hT.typed x (below x hx))) (hnode z (hT.typed z hz')) hpz hxz
      rcases hc with hpx | hxp
      · exact ((spec x).mp hx).2 p hp htp hpx
      · rcases no_intermediate hz happ hxp hpz with ep | ep
        · exact unmarked x hx htx (ep ▸ hp)
        · exact hzB (ep ▸ hp)
    exact (hL y).mpr ⟨hyw,z,(spec z).mpr ⟨hz',hstay⟩,happ⟩

end Boffa.InternalTreePruning
