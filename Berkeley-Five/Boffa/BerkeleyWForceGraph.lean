import Boffa.BerkeleyWForcePoset
/-! Internal codes for the order and the graph of projection to an exact
(nonempty) coordinate support. -/
namespace Berkeley.WForce

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalFiniteSequences InternalUltrafilterTrees InternalFreeUltrafilter
  InternalOrdinals InternalFunctionUpdates InternalFunctionRestrictions InternalHistoryInvariant
  InternalRelationOperations GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop}

namespace Diagram

variable {hz : ZFModel E} (d : Diagram hz)

def Projects (a t T b s S : M) : Prop :=
  d.sub a b ∧ SeqMap E (d.f a b) t s ∧ ImageTree E (d.f a b) T S

private def mapAt {n} (r C a b f : Fin n) : Formula n :=
  .and (relAt r a b) (.exists_ (.and (orderedPairAt 0 a.succ b.succ) (relAt C.succ 0 f.succ)))

private theorem map_spec {n} (r C a b f : Fin n) (v : Fin n → M) (hz : ZFModel E) :
    Realize E (mapAt r C a b f) v ↔ Rel E (v r) (v a) (v b) ∧
      Rel E (v C) (orderedPair hz (v a) (v b)) (v f) := by
  simp only [mapAt,realize_and,realize_relAt,realize_exists,realize_orderedPairAt,isOrderedPair_iff hz]
  refine and_congr_right (fun _ => ?_)
  change (∃ x, x = orderedPair hz (v a) (v b) ∧ Rel E (v C) x (v f)) ↔ _
  exact ⟨fun ⟨_,h,h'⟩ => h ▸ h',fun h => ⟨_,rfl,h⟩⟩

private def compareAt {n} (f t T s S : Fin n) : Formula n :=
  .and (.exists_ (.and (.member 0 S.succ) (.and (seqMapAt f.succ t.succ 0) (subsetAt s.succ 0))))
    (forwardAt f T S)

private theorem compare_spec {n} (f t T s S : Fin n) (v : Fin n → M) :
    Realize E (compareAt f t T s S) v ↔
    (∃ u, E u (v S) ∧ SeqMap E (v f) (v t) u ∧ Subset E (v s) u) ∧
      ∀ x, E x (v T) → ∃ y, E y (v S) ∧ SeqMap E (v f) x y := by
  simp only [compareAt,realize_and,realize_exists,Realize,realize_seqMapAt,
    realize_subsetAt,realize_forwardAt]
  rfl

private def orderAt : Formula 5 :=
  .or (.equal 1 4) (.exists_ (.exists_ (.exists_ (.exists_ (.exists_ (.exists_ (.exists_
    (.and (codeAt 7 6 5 4) (.and (codeAt 8 3 2 1)
      (.and (mapAt 9 10 6 3 0) (compareAt 0 5 4 2 1)))))))))))

private def projectAt : Formula 6 :=
  .exists_ (.exists_ (.exists_ (.exists_ (.exists_ (.exists_ (.exists_
    (.and (codeAt 7 6 5 4) (.and (codeAt 8 3 2 1)
      (.and (mapAt 9 10 6 3 0) (.and (relAt 11 3 12)
        (.and (seqMapAt 0 5 2) (imageTreeAt 0 4 1))))))))))))

noncomputable def orderGraph : M :=
  graph hz orderAt (extend d.r (params2 d.fC (empty hz))) d.poset.carrier d.poset.carrier

noncomputable def projGraph (B : M) : M :=
  graph hz projectAt (extend d.r (extend d.fC (params2 d.DC B))) d.poset.carrier d.poset.carrier

theorem order_representation (p q : Condition d.poset) :
    Rel E d.orderGraph p.val q.val ↔ p ≤ q := by
  rw [orderGraph,rel_graph hz]
  simp only [p.property,q.property,true_and,orderAt,realize_or,Realize,realize_exists,
    realize_and,realize_codeAt hz,map_spec _ _ _ _ _ _ hz,compare_spec]
  change (q.val = empty hz ∨ ∃ a t T b s S f, p.val = code hz a t T ∧ q.val = code hz b s S ∧
    (Rel E d.r a b ∧ Rel E d.fC (orderedPair hz a b) f) ∧
    (∃ u, E u S ∧ SeqMap E f t u ∧ Subset E s u) ∧
    ∀ x, E x T → ∃ y, E y S ∧ SeqMap E f x y) ↔ d.Below p.val q.val
  apply or_congr_right
  constructor
  · rintro ⟨a,t,T,b,s,S,f,hp,hq,⟨hr,hf⟩,h⟩
    have ha := ((d.mem_code _ _ _).mp (hp ▸ p.property)).1
    have hb := ((d.mem_code _ _ _).mp (hq ▸ q.property)).1
    have hab := (d.order _ _ ha hb).mp hr
    rw [(d.fSpec _ _ ha hb hab _).mp hf] at h
    exact ⟨a,t,T,b,s,S,hp,hq,hab,h⟩
  · rintro ⟨a,t,T,b,s,S,hp,hq,hab,h⟩
    have ha := ((d.mem_code _ _ _).mp (hp ▸ p.property)).1
    have hb := ((d.mem_code _ _ _).mp (hq ▸ q.property)).1
    exact ⟨a,t,T,b,s,S,_,hp,hq,⟨(d.order _ _ ha hb).mpr hab,
      (d.fSpec _ _ ha hb hab _).mpr rfl⟩,h⟩

theorem projGraph_spec (B p q : M) :
    Rel E (d.projGraph B) p q ↔ E p d.poset.carrier ∧ E q d.poset.carrier ∧
      ∃ a t T b s S, p = code hz a t T ∧ q = code hz b s S ∧ d.Dom b = B ∧
        d.Projects a t T b s S := by
  rw [projGraph,rel_graph hz]
  simp only [projectAt,realize_exists,realize_and,realize_codeAt hz,map_spec _ _ _ _ _ _ hz,
    realize_relAt,realize_seqMapAt,realize_imageTreeAt]
  refine and_congr_right (fun hp => and_congr_right (fun hq => ?_))
  change (∃ a t T b s S f, p = code hz a t T ∧ q = code hz b s S ∧
    (Rel E d.r a b ∧ Rel E d.fC (orderedPair hz a b) f) ∧ Rel E d.DC b B ∧
    SeqMap E f t s ∧ ImageTree E f T S) ↔ _
  constructor
  · rintro ⟨a,t,T,b,s,S,f,rfl,rfl,⟨hr,hf⟩,hB,h⟩
    have ha := ((d.mem_code _ _ _).mp hp).1
    have hb := ((d.mem_code _ _ _).mp hq).1
    have hab := (d.order _ _ ha hb).mp hr
    rw [(d.fSpec _ _ ha hb hab _).mp hf] at h
    exact ⟨a,t,T,b,s,S,rfl,rfl,((d.baseD _ hb _).mp hB).symm,hab,h⟩
  · rintro ⟨a,t,T,b,s,S,rfl,rfl,rfl,hab,h⟩
    have ha := ((d.mem_code _ _ _).mp hp).1
    have hb := ((d.mem_code _ _ _).mp hq).1
    exact ⟨a,t,T,b,s,S,_,rfl,rfl,⟨(d.order _ _ ha hb).mpr hab,
      (d.fSpec _ _ ha hb hab _).mpr rfl⟩,(d.baseD _ hb _).mpr rfl,h⟩

end Diagram
end Berkeley.WForce
