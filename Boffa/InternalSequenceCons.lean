import Boffa.InternalFiniteSequences
import Boffa.InternalRelationOperations

/-!
# Actual prepend and tail operations on internally finite function graphs

The predicates use only the membership language, empty-set and successor
relations, and ordered-pair graph membership. Their definitions contain no
chosen set constructors or model axioms. Standard Separation constructs
the required graphs. All domains are actual internal naturals, including
externally nonstandard ones; no external list representation is used.
-/

namespace Boffa.InternalSequenceCons

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalOmega InternalInfiniteCardinals InternalFiniteSequences
  InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Exact members of a prepended graph. -/
def ConsEntry (E : M → M → Prop) (z x s : M) : Prop :=
  (∃ e : M, IsEmpty E e ∧ IsOrderedPair E z e x) ∨
    ∃ k l y : M, IsSuccessor E l k ∧ Rel E s k y ∧ IsOrderedPair E z l y

def Cons (E : M → M → Prop) (t x s : M) : Prop :=
  ∀ z : M, E z t ↔ ConsEntry E z x s

/-- Slots `[z,x,s]`. -/
def consEntryFormula : Formula 3 :=
  ((emptyAt 0).and (orderedPairAt 1 0 2)).exists_ |>.or
    (((successorAt 1 2).and ((relAt 5 2 0).and
      (orderedPairAt 3 1 0))).exists_.exists_.exists_)

@[simp] theorem realize_consEntryFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E consEntryFormula env ↔ ConsEntry E (env 0) (env 1) (env 2) := by
  simp only [consEntryFormula, realize_or, realize_exists, realize_and,
    realize_emptyAt, realize_orderedPairAt, realize_successorAt, realize_relAt, ConsEntry]
  rfl

/-- Slots `[t,x,s]`. -/
def consFormula : Formula 3 :=
  .all ((Formula.member 0 1).iff (consEntryFormula.rename (ternaryVars 0 2 3)))

@[simp] theorem realize_consFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E consFormula env ↔ Cons E (env 0) (env 1) (env 2) := by
  simp only [consFormula, Realize, realize_iff, realize_rename,
    realize_consEntryFormula, Cons]
  rfl

def consAt {m : ℕ} (t x s : Fin m) : Formula m :=
  consFormula.rename (ternaryVars t x s)

@[simp] theorem realize_consAt (E : M → M → Prop) {m : ℕ}
    (t x s : Fin m) (env : Fin m → M) :
    Realize E (consAt t x s) env ↔ Cons E (env t) (env x) (env s) := by
  simp only [consAt, realize_rename, realize_consFormula]
  rfl

theorem cons_unique (hZF : ZFModel E) {t u x s : M}
    (ht : Cons E t x s) (hu : Cons E u x s) : t = u :=
  hZF.extensionality t u (fun z => (ht z).trans (hu z).symm)

theorem consEntry_iff (hZF : ZFModel E) (z x s : M) :
    ConsEntry E z x s ↔ z = orderedPair hZF (empty hZF) x ∨
      ∃ k y : M, Rel E s k y ∧ z = orderedPair hZF (succ hZF k) y := by
  constructor
  · rintro (⟨e, he, hp⟩ | ⟨k, l, y, hl, hky, hp⟩)
    · have heq := empty_unique hZF he
      subst e
      exact Or.inl ((isOrderedPair_iff hZF _ _ _).mp hp)
    · have heq := (isSuccessor_iff hZF l k).mp hl
      subst l
      exact Or.inr ⟨k, y, hky, (isOrderedPair_iff hZF _ _ _).mp hp⟩
  · rintro (hz | ⟨k, y, hky, hz⟩)
    · exact Or.inl ⟨empty hZF, mem_empty hZF, (isOrderedPair_iff hZF _ _ _).mpr hz⟩
    · exact Or.inr ⟨k, succ hZF k, y, (isSuccessor_iff hZF _ _).mpr rfl,
        hky, (isOrderedPair_iff hZF _ _ _).mpr hz⟩

/-- The exact relation is valid independently of sequence typing. -/
theorem rel_cons (hZF : ZFModel E) {t x s : M} (ht : Cons E t x s) (i y : M) :
    Rel E t i y ↔ (i = empty hZF ∧ y = x) ∨
      ∃ k : M, Rel E s k y ∧ i = succ hZF k := by
  rw [rel_iff_mem_orderedPair hZF, ht, consEntry_iff hZF, orderedPair_eq_iff hZF]
  constructor
  · rintro (h | ⟨k, z, hkz, hp⟩)
    · exact Or.inl h
    · obtain ⟨hik, hyz⟩ := (orderedPair_eq_iff hZF i y _ z).mp hp
      subst z
      exact Or.inr ⟨k, hkz, hik⟩
  · rintro (h | ⟨k, hky, hik⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, y, hky, (orderedPair_eq_iff hZF i y _ y).mpr ⟨hik, rfl⟩⟩

theorem rel_cons_empty (hZF : ZFModel E) {t x s : M} (ht : Cons E t x s) (y : M) :
    Rel E t (empty hZF) y ↔ y = x := by
  rw [rel_cons hZF ht]
  constructor
  · rintro (⟨_, hy⟩ | ⟨k, _, hk⟩)
    · exact hy
    · exact False.elim (succ_ne_empty hZF k hk.symm)
  · intro hy
    exact Or.inl ⟨rfl, hy⟩

theorem rel_cons_succ (hZF : ZFModel E) {t x s k : M}
    (hk : IsOrdinal E k) (ht : Cons E t x s) (y : M) :
    Rel E t (succ hZF k) y ↔ Rel E s k y := by
  rw [rel_cons hZF ht]
  constructor
  · rintro (⟨he, _⟩ | ⟨l, hly, hkl⟩)
    · exact False.elim (succ_ne_empty hZF k he)
    · exact (ordinal_succ_injective hZF hk hkl).symm ▸ hly
  · intro hky
    exact Or.inr ⟨k, hky, rfl⟩

/-- Successor shifts preserve the internal initial-segment index bound. -/
theorem succ_mem_succ_iff (hZF : ZFModel E) {n k : M} (hn : IsOrdinal E n) :
    E (succ hZF k) (succ hZF n) ↔ E k n := by
  constructor
  · intro h
    have hk : E k (succ hZF k) := (mem_succ hZF k k).mpr (Or.inr rfl)
    rcases (mem_succ hZF _ n).mp h with hs | hs
    · exact hn.1 _ hs k hk
    · exact hs ▸ hk
  · intro hk
    have hsub : Subset E (succ hZF k) n := by
      intro z hz
      rcases (mem_succ hZF z k).mp hz with hzk | hzk
      · exact hn.1 k hk z hzk
      · exact hzk.symm ▸ hk
    rcases ordinal_subset_initial hZF (isOrdinal_succ hZF (isOrdinal_of_mem hn hk)) hn hsub with heq | hm
    · exact (mem_succ hZF _ n).mpr (Or.inr heq)
    · exact (mem_succ hZF _ n).mpr (Or.inl hm)

theorem empty_mem_succ (hZF : ZFModel E) {n : M} (hn : IsOrdinal E n) :
    E (empty hZF) (succ hZF n) := by
  rcases ordinal_subset_initial hZF (isOrdinal_empty hZF) hn
      (fun x hx => False.elim (mem_empty hZF x hx)) with heq | hm
  · exact (mem_succ hZF _ n).mpr (Or.inr heq)
  · exact (mem_succ hZF _ n).mpr (Or.inl hm)

/-- The predecessor case is internal, and its predecessor lies in n. -/
theorem index_cases (hZF : ZFModel E) {n i : M} (hn : E n (omega hZF))
    (hi : E i (succ hZF n)) :
    i = empty hZF ∨ ∃ k : M, E k n ∧ i = succ hZF k := by
  have hiω := omega_transitive hZF (succ hZF n) (succ_mem_omega hZF hn) i hi
  rcases natural_eq_empty_or_succ hZF hiω with he | ⟨k, _, hik⟩
  · exact Or.inl he
  · exact Or.inr ⟨k, (succ_mem_succ_iff hZF (natural_isOrdinal hZF hn)).mp (hik ▸ hi), hik⟩

theorem consEntry_bounded (hZF : ZFModel E) {n A s x : M}
    (hn : IsOrdinal E n) (hs : IsFunction E s n A) (hx : E x A) {z : M}
    (hz : ConsEntry E z x s) : E z (product hZF (succ hZF n) A) := by
  rcases (consEntry_iff hZF z x s).mp hz with hz | ⟨k, y, hky, hz⟩
  · exact (mem_product hZF z _ A).mpr
      ⟨empty hZF, empty_mem_succ hZF hn, x, hx, hz⟩
  · have hb := rel_typed hZF hs.1.1 hky
    exact (mem_product hZF z _ A).mpr
      ⟨succ hZF k, (succ_mem_succ_iff hZF hn).mpr hb.1, y, hb.2, hz⟩

/-- Standard Separation constructs the whole prepended graph. -/
theorem exists_cons (hZF : ZFModel E) {n A s x : M}
    (hn : E n (omega hZF)) (hs : IsFunction E s n A) (hx : E x A) :
    ∃ t : M, Cons E t x s := by
  obtain ⟨t, ht⟩ := hZF.separation 2 consEntryFormula (params2 x s)
    (product hZF (succ hZF n) A)
  refine ⟨t, ?_⟩
  intro z
  rw [ht z, realize_consEntryFormula]
  change (E z (product hZF (succ hZF n) A) ∧ ConsEntry E z x s) ↔ _
  exact ⟨fun h => h.2, fun h => ⟨consEntry_bounded hZF (natural_isOrdinal hZF hn) hs hx h, h⟩⟩

theorem cons_function (hZF : ZFModel E) {n A s x t : M}
    (hn : E n (omega hZF)) (hs : IsFunction E s n A) (hx : E x A)
    (ht : Cons E t x s) : IsFunction E t (succ hZF n) A := by
  have hnord := natural_isOrdinal hZF hn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply (relation_iff_subset_product hZF t _ A).mpr
    intro z hz
    exact consEntry_bounded hZF hnord hs hx ((ht z).mp hz)
  · intro i y z hiy hiz
    rcases (rel_cons hZF ht i y).mp hiy with ⟨hi, hy⟩ | ⟨k, hky, hik⟩
    · subst i
      exact hy.trans ((rel_cons_empty hZF ht z).mp hiz).symm
    · rcases (rel_cons hZF ht i z).mp hiz with ⟨hi, _⟩ | ⟨l, hlz, hil⟩
      · exact False.elim (succ_ne_empty hZF k (hik.symm.trans hi))
      · have hkl := ordinal_succ_injective hZF
          (isOrdinal_of_mem hnord (rel_typed hZF hs.1.1 hky).1) (hik.symm.trans hil)
        subst l
        exact hs.1.2 k y z hky hlz
  · intro i hi
    rcases index_cases hZF hn hi with he | ⟨k, hk, hik⟩
    · subst i
      exact ⟨x, (rel_cons_empty hZF ht x).mpr rfl⟩
    · obtain ⟨y, hky⟩ := hs.2 k hk
      exact ⟨y, (rel_cons hZF ht i y).mpr (Or.inr ⟨k, hky, hik⟩)⟩

theorem exists_unique_cons_typed (hZF : ZFModel E) {n A s x : M}
    (hn : E n (omega hZF)) (hs : IsFunction E s n A) (hx : E x A) :
    ∃! t : M, Cons E t x s ∧ IsFunction E t (succ hZF n) A := by
  obtain ⟨t, ht⟩ := exists_cons hZF hn hs hx
  exact ⟨t, ⟨ht, cons_function hZF hn hs hx ht⟩,
    fun u hu => cons_unique hZF hu.1 ht⟩

theorem exists_unique_cons (hZF : ZFModel E) {A s x : M}
    (hs : IsFiniteSequence E s A) (hx : E x A) : ∃! t : M, Cons E t x s := by
  obtain ⟨n, hn, hs⟩ := (finiteSequence_iff hZF s A).mp hs
  obtain ⟨t, ht⟩ := exists_cons hZF hn hs hx
  exact ⟨t, ht, fun u hu => cons_unique hZF hu ht⟩

theorem cons_finiteSequence (hZF : ZFModel E) {A s x t : M}
    (hs : IsFiniteSequence E s A) (hx : E x A) (ht : Cons E t x s) :
    IsFiniteSequence E t A := by
  obtain ⟨n, hn, hs⟩ := (finiteSequence_iff hZF s A).mp hs
  exact (finiteSequence_iff hZF t A).mpr
    ⟨succ hZF n, succ_mem_omega hZF hn, cons_function hZF hn hs hx ht⟩

noncomputable def prepend (hZF : ZFModel E) {A s x : M}
    (hs : IsFiniteSequence E s A) (hx : E x A) : M :=
  Classical.choose (exists_unique_cons hZF hs hx)

theorem cons_prepend (hZF : ZFModel E) {A s x : M}
    (hs : IsFiniteSequence E s A) (hx : E x A) : Cons E (prepend hZF hs hx) x s :=
  (Classical.choose_spec (exists_unique_cons hZF hs hx)).1

theorem prepend_finiteSequence (hZF : ZFModel E) {A s x : M}
    (hs : IsFiniteSequence E s A) (hx : E x A) :
    IsFiniteSequence E (prepend hZF hs hx) A :=
  cons_finiteSequence hZF hs hx (cons_prepend hZF hs hx)

/-- Exact members of the graph obtained by dropping index zero and
shifting every successor index back to its predecessor. -/
def TailEntry (E : M → M → Prop) (z t : M) : Prop :=
  ∃ k l y : M, IsSuccessor E l k ∧ Rel E t l y ∧ IsOrderedPair E z k y

def Tail (E : M → M → Prop) (s t : M) : Prop :=
  ∀ z : M, E z s ↔ TailEntry E z t

/-- Slots `[z,t]`. -/
def tailEntryFormula : Formula 2 :=
  ((successorAt 1 2).and ((relAt 4 1 0).and
    (orderedPairAt 3 2 0))).exists_.exists_.exists_

@[simp] theorem realize_tailEntryFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E tailEntryFormula env ↔ TailEntry E (env 0) (env 1) := by
  simp only [tailEntryFormula, realize_exists, realize_and, realize_successorAt,
    realize_relAt, realize_orderedPairAt, TailEntry]
  rfl

/-- Slots `[s,t]`. -/
def tailFormula : Formula 2 :=
  .all ((Formula.member 0 1).iff (tailEntryFormula.rename (binaryVars 0 2)))

@[simp] theorem realize_tailFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E tailFormula env ↔ Tail E (env 0) (env 1) := by
  simp only [tailFormula, Realize, realize_iff, realize_rename,
    realize_tailEntryFormula, Tail]
  rfl

def tailAt {m : ℕ} (s t : Fin m) : Formula m := tailFormula.rename (binaryVars s t)

@[simp] theorem realize_tailAt (E : M → M → Prop) {m : ℕ}
    (s t : Fin m) (env : Fin m → M) :
    Realize E (tailAt s t) env ↔ Tail E (env s) (env t) := by
  simp only [tailAt, realize_rename, realize_tailFormula]
  rfl

theorem tail_unique (hZF : ZFModel E) {s u t : M}
    (hs : Tail E s t) (hu : Tail E u t) : s = u :=
  hZF.extensionality s u (fun z => (hs z).trans (hu z).symm)

theorem tailEntry_iff (hZF : ZFModel E) (z t : M) :
    TailEntry E z t ↔ ∃ k y : M,
      Rel E t (succ hZF k) y ∧ z = orderedPair hZF k y := by
  constructor
  · rintro ⟨k, l, y, hl, hly, hp⟩
    have heq := (isSuccessor_iff hZF l k).mp hl
    subst l
    exact ⟨k, y, hly, (isOrderedPair_iff hZF _ _ _).mp hp⟩
  · rintro ⟨k, y, hky, hz⟩
    exact ⟨k, succ hZF k, y, (isSuccessor_iff hZF _ _).mpr rfl,
      hky, (isOrderedPair_iff hZF _ _ _).mpr hz⟩

theorem rel_tail (hZF : ZFModel E) {s t : M} (hs : Tail E s t) (k y : M) :
    Rel E s k y ↔ Rel E t (succ hZF k) y := by
  rw [rel_iff_mem_orderedPair hZF, hs, tailEntry_iff hZF]
  constructor
  · rintro ⟨l, z, hlz, hp⟩
    obtain ⟨hkl, hyz⟩ := (orderedPair_eq_iff hZF k y l z).mp hp
    subst l
    subst z
    exact hlz
  · intro hky
    exact ⟨k, y, hky, rfl⟩

theorem tailEntry_bounded (hZF : ZFModel E) {n A t : M}
    (hn : IsOrdinal E n) (ht : IsFunction E t (succ hZF n) A) {z : M}
    (hz : TailEntry E z t) : E z (product hZF n A) := by
  obtain ⟨k, y, hky, hz⟩ := (tailEntry_iff hZF z t).mp hz
  have hb := rel_typed hZF ht.1.1 hky
  exact (mem_product hZF z n A).mpr
    ⟨k, (succ_mem_succ_iff hZF hn).mp hb.1, y, hb.2, hz⟩

/-- Tail construction also uses ordinary standard Separation in a product. -/
theorem exists_tail (hZF : ZFModel E) {n A t : M}
    (hn : IsOrdinal E n) (ht : IsFunction E t (succ hZF n) A) :
    ∃ s : M, Tail E s t := by
  obtain ⟨s, hs⟩ := hZF.separation 1 tailEntryFormula (fun _ => t) (product hZF n A)
  refine ⟨s, ?_⟩
  intro z
  rw [hs z, realize_tailEntryFormula]
  change (E z (product hZF n A) ∧ TailEntry E z t) ↔ _
  exact ⟨fun h => h.2, fun h => ⟨tailEntry_bounded hZF hn ht h, h⟩⟩

theorem tail_function (hZF : ZFModel E) {n A t s : M}
    (hn : IsOrdinal E n) (ht : IsFunction E t (succ hZF n) A)
    (hs : Tail E s t) : IsFunction E s n A := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply (relation_iff_subset_product hZF s n A).mpr
    intro z hz
    exact tailEntry_bounded hZF hn ht ((hs z).mp hz)
  · intro k y z hky hkz
    exact ht.1.2 (succ hZF k) y z
      ((rel_tail hZF hs k y).mp hky) ((rel_tail hZF hs k z).mp hkz)
  · intro k hk
    obtain ⟨y, hky⟩ := ht.2 (succ hZF k) ((succ_mem_succ_iff hZF hn).mpr hk)
    exact ⟨y, (rel_tail hZF hs k y).mpr hky⟩

theorem exists_unique_tail_typed (hZF : ZFModel E) {n A t : M}
    (hn : IsOrdinal E n) (ht : IsFunction E t (succ hZF n) A) :
    ∃! s : M, Tail E s t ∧ IsFunction E s n A := by
  obtain ⟨s, hs⟩ := exists_tail hZF hn ht
  exact ⟨s, ⟨hs, tail_function hZF hn ht hs⟩,
    fun u hu => tail_unique hZF hu.1 hs⟩

/-- Dropping the head of a cons graph recovers its entire old tail. -/
theorem tail_of_cons (hZF : ZFModel E) {n A s x t : M}
    (hn : IsOrdinal E n) (hs : IsRelation E s n A) (ht : Cons E t x s) : Tail E s t := by
  intro z
  rw [tailEntry_iff hZF]
  constructor
  · intro hz
    obtain ⟨k, hk, y, _, hp⟩ := hs z hz
    have hky : Rel E s k y := ⟨z, hp, hz⟩
    exact ⟨k, y, (rel_cons hZF ht _ y).mpr (Or.inr ⟨k, hky, rfl⟩),
      (isOrderedPair_iff hZF _ _ _).mp hp⟩
  · rintro ⟨k, y, hky, hz⟩
    rcases (rel_cons hZF ht _ y).mp hky with ⟨he, _⟩ | ⟨l, hly, hkl⟩
    · exact False.elim (succ_ne_empty hZF k he)
    · have hlk := ordinal_succ_injective hZF
        (isOrdinal_of_mem hn (rel_typed hZF hs hly).1) hkl.symm
      subst l
      exact hz.symm ▸ (rel_iff_mem_orderedPair hZF s k y).mp hly

theorem cons_head_unique (hZF : ZFModel E) {t x y s u : M}
    (ht : Cons E t x s) (hu : Cons E t y u) : x = y :=
  (rel_cons_empty hZF hu x).mp ((rel_cons_empty hZF ht x).mpr rfl)

theorem head_tail_cons (hZF : ZFModel E) {n A t s x : M}
    (hn : E n (omega hZF)) (ht : IsFunction E t (succ hZF n) A)
    (hx : Rel E t (empty hZF) x) (hs : Tail E s t) : Cons E t x s := by
  intro z
  rw [consEntry_iff hZF]
  constructor
  · intro hz
    obtain ⟨i, hi, y, _, hp⟩ := ht.1.1 z hz
    have hiy : Rel E t i y := ⟨z, hp, hz⟩
    have hzp := (isOrderedPair_iff hZF z i y).mp hp
    rcases index_cases hZF hn hi with he | ⟨k, _, hik⟩
    · subst i
      have hyx := ht.1.2 (empty hZF) y x hiy hx
      exact Or.inl (hyx ▸ hzp)
    · exact Or.inr ⟨k, y, (rel_tail hZF hs k y).mpr (hik ▸ hiy), hik ▸ hzp⟩
  · rintro (hz | ⟨k, y, hky, hz⟩)
    · exact hz.symm ▸ (rel_iff_mem_orderedPair hZF t (empty hZF) x).mp hx
    · exact hz.symm ▸ (rel_iff_mem_orderedPair hZF t (succ hZF k) y).mp
        ((rel_tail hZF hs k y).mp hky)

/-- Every sequence of successor length has an actual head and tail. -/
theorem exists_head_tail (hZF : ZFModel E) {n A t : M}
    (hn : E n (omega hZF)) (ht : IsFunction E t (succ hZF n) A) :
    ∃ x s : M, E x A ∧ IsFunction E s n A ∧ Cons E t x s := by
  have hnord := natural_isOrdinal hZF hn
  obtain ⟨x, hx⟩ := ht.2 (empty hZF) (empty_mem_succ hZF hnord)
  obtain ⟨s, hs⟩ := exists_tail hZF hnord ht
  exact ⟨x, s, (rel_typed hZF ht.1.1 hx).2, tail_function hZF hnord ht hs,
    head_tail_cons hZF hn ht hx hs⟩

/-- Both parts of the decomposition are unique actual ground objects. -/
theorem exists_unique_head_tail (hZF : ZFModel E) {n A t : M}
    (hn : E n (omega hZF)) (ht : IsFunction E t (succ hZF n) A) :
    ∃! x : M, E x A ∧ ∃! s : M, IsFunction E s n A ∧ Cons E t x s := by
  obtain ⟨x, s, hx, hs, hcons⟩ := exists_head_tail hZF hn ht
  refine ⟨x, ⟨hx, s, ⟨hs, hcons⟩, ?_⟩, ?_⟩
  · intro u hu
    exact tail_unique hZF
      (tail_of_cons hZF (natural_isOrdinal hZF hn) hu.1.1.1 hu.2)
      (tail_of_cons hZF (natural_isOrdinal hZF hn) hs.1.1 hcons)
  · intro y hy
    obtain ⟨u, hu, _⟩ := hy.2
    exact cons_head_unique hZF hu.2 hcons

end Boffa.InternalSequenceCons
