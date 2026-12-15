import Boffa.BerkeleyWForceData

/-! Applying an internal map entry by entry to an internally finite stem. -/
namespace Berkeley.WForce

open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalFiniteSequences InternalUltrafilterTrees InternalFreeUltrafilter
  InternalOrdinals InternalFunctionUpdates InternalFunctionRestrictions InternalHistoryInvariant
  InternalRelationOperations GroundPoset

universe u
variable {M : Type u} {E : M → M → Prop}

def SeqMap (E : M → M → Prop) (f t s : M) : Prop :=
  ∃ n, IsDomain E n t ∧ IsDomain E n s ∧
    ∀ i x y, Rel E t i x → Rel E s i y → Rel E f x y

def seqMapAt {k} (f t s : Fin k) : Formula k :=
  .exists_ (.and (domainAt 0 t.succ) (.and (domainAt 0 s.succ)
    (.all (.all (.all (.implies (relAt t.succ.succ.succ.succ 2 1)
      (.implies (relAt s.succ.succ.succ.succ 2 0) (relAt f.succ.succ.succ.succ 1 0))))))))

theorem realize_seqMapAt {k} (f t s : Fin k) (e : Fin k → M) :
    Realize E (seqMapAt f t s) e ↔ SeqMap E (e f) (e t) (e s) := by
  simp only [SeqMap,seqMapAt,realize_exists,realize_and,realize_domainAt,Realize,realize_relAt]
  rfl

def ImageTree (E : M → M → Prop) (f T S : M) : Prop :=
  (∀ x, E x T → ∃ y, E y S ∧ SeqMap E f x y) ∧
  (∀ y, E y S → ∃ x, E x T ∧ SeqMap E f x y)

def forwardAt {k} (f T S : Fin k) : Formula k :=
  .all (.implies (.member 0 T.succ)
    (.exists_ (.and (.member 0 S.succ.succ) (seqMapAt f.succ.succ 1 0))))

def imageTreeAt {k} (f T S : Fin k) : Formula k :=
  .and (forwardAt f T S) (.all (.implies (.member 0 S.succ)
    (.exists_ (.and (.member 0 T.succ.succ) (seqMapAt f.succ.succ 0 1)))))

theorem realize_forwardAt {k} (f T S : Fin k) (e : Fin k → M) :
    Realize E (forwardAt f T S) e ↔ ∀ x, E x (e T) → ∃ y, E y (e S) ∧ SeqMap E (e f) x y := by
  simp only [forwardAt,Realize,realize_exists,realize_and,realize_seqMapAt]
  rfl

theorem realize_imageTreeAt {k} (f T S : Fin k) (e : Fin k → M) :
    Realize E (imageTreeAt f T S) e ↔ ImageTree E (e f) (e T) (e S) := by
  simp only [ImageTree,imageTreeAt,realize_and,realize_forwardAt,Realize,realize_exists,realize_seqMapAt]
  rfl

variable (hz : ZFModel E) {K L f g h s t u r x y z n : M}

theorem seq_of_mem {T U : M} (hT : IsTree E K U (finiteSequences hz K) t T)
    (hx : E x T) : IsFiniteSequence E x K := (mem_finiteSequences hz K x).mp (hT.typed x hx)

include hz
theorem SeqMap.right_dom (h : SeqMap E f t s) (ht : IsDomain E n t) : IsDomain E n s := by
  obtain ⟨m,hm,hs,_⟩ := h
  exact domain_unique hz hm ht ▸ hs

theorem SeqMap.left_dom (h : SeqMap E f t s) (hs : IsDomain E n s) : IsDomain E n t := by
  obtain ⟨m,ht,hm,_⟩ := h
  exact domain_unique hz hm hs ▸ ht

omit hz
theorem SeqMap.entry (h : SeqMap E f t s) {i : M} (hi : Rel E t i x) (hj : Rel E s i y) :
    Rel E f x y := h.choose_spec.2.2 i x y hi hj

theorem SeqMap.forward (h : SeqMap E f t s) {i : M} (hi : Rel E t i x) :
    ∃ y, Rel E s i y ∧ Rel E f x y := by
  obtain ⟨n,ht,hs,hmap⟩ := h
  obtain ⟨y,hy⟩ := (hs i).mp ((ht i).mpr ⟨x,hi⟩)
  exact ⟨y,hy,hmap i x y hi hy⟩

theorem SeqMap.backward (h : SeqMap E f t s) {i : M} (hi : Rel E s i y) :
    ∃ x, Rel E t i x ∧ Rel E f x y := by
  obtain ⟨n,ht,hs,hmap⟩ := h
  obtain ⟨x,hx⟩ := (ht i).mp ((hs i).mpr ⟨y,hi⟩)
  exact ⟨x,hx,hmap i x y hx hi⟩

include hz
theorem SeqMap.comp (hts : SeqMap E f t s) (hsu : SeqMap E g s u)
    (hcomp : ∀ x y z, Rel E f x y → Rel E g y z → Rel E h x z) : SeqMap E h t u := by
  obtain ⟨n,ht,hs,ho⟩ := hts
  refine ⟨n,ht,hsu.right_dom hz hs,?_⟩
  intro i x z hx hz'
  obtain ⟨y,hy,hg⟩ := hsu.backward hz'
  exact hcomp x y z (ho i x y hx hy) hg

theorem SeqMap.identity (ht : IsFiniteSequence E t K) (hid : ∀ x, E x K → Rel E f x x) :
    SeqMap E f t t := by
  obtain ⟨n,_,hf⟩ := ht
  refine ⟨n,function_domain hz hf,function_domain hz hf,?_⟩
  intro i x y hx hy
  exact hf.1.2 i x y hx hy ▸ hid x (rel_typed hz hf.1.1 hx).2

theorem SeqMap.mono (hf : IsFunction E f K L) (h : SeqMap E f t s)
    (h' : SeqMap E f u r) (hs : IsFiniteSequence E s L) (ht : Subset E t u) :
    Subset E s r := by
  obtain ⟨n,_,hs⟩ := hs
  intro p hp
  obtain ⟨i,_,y,_,hy⟩ := hs.1.1 p hp
  obtain ⟨x,hx,hxy⟩ := h.backward (show Rel E s i y from ⟨p,hy,hp⟩)
  obtain ⟨z,hz',hxz⟩ := h'.forward (rel_mono ht hx)
  have hzy := hf.1.2 x z y hxz hxy
  subst z
  rw [(isOrderedPair_iff hz p i y).mp hy]
  exact (rel_iff_mem_orderedPair hz r i y).mp hz'

theorem SeqMap.unique (hf : IsFunction E f K L) (h : SeqMap E f t s) (h' : SeqMap E f t u)
    (hs : IsFiniteSequence E s L) (hu : IsFiniteSequence E u L) : s = u :=
  hz.extensionality s u (fun p => ⟨h.mono hz hf h' hs (fun _ h => h) p,
    h'.mono hz hf h hu (fun _ h => h) p⟩)

theorem seqMap_exists (hf : IsFunction E f K L) (ht : IsFiniteSequence E t K) :
    ∃ s, IsFiniteSequence E s L ∧ SeqMap E f t s := by
  obtain ⟨n,hn,ht⟩ := ht
  have hs := function_compose hz ht hf
  refine ⟨_,⟨n,hn,hs⟩,n,function_domain hz ht,function_domain hz hs,?_⟩
  intro i x y hx hy
  obtain ⟨z,hz',hzy⟩ := (rel_compose hz ht.1.1 hf.1.1 i y).mp hy
  exact ht.1.2 i z x hz' hx ▸ hzy

omit hz
theorem SeqMap.inv (hts : SeqMap E f t s)
    (hinv : ∀ x y, Rel E f x y → Rel E g y x) : SeqMap E g s t := by
  obtain ⟨n,ht,hs,ho⟩ := hts
  exact ⟨n,hs,ht,fun i y x hy hx => hinv x y (ho i x y hx hy)⟩

end Berkeley.WForce
