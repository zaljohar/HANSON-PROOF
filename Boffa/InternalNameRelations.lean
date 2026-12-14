import Boffa.InternalSetNames
import Boffa.InternalRelationOperations

/-!
# Actual ground relations on a condition and two names

Triples use the ground Kuratowski code `⟨p,⟨a,b⟩⟩`. Every relation constructed
here is obtained by first-order Separation from an actual product, and its
exact triple predicate is proved. The arguments a and b are ground codes;
the separate name predicate can be imposed by the defining formula or bounds.
-/

namespace Boffa.InternalNameRelations

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop}

def TripleRel (E : M → M → Prop) (R p a b : M) : Prop :=
  ∃ ab : M, IsOrderedPair E ab a b ∧ Rel E R p ab

def fourVars {n : ℕ} (a b c d : Fin n) : Fin 4 → Fin n :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

/-- Slots `[R,p,a,b]`. -/
def tripleFormula : Formula 4 :=
  ((orderedPairAt 0 3 4).and (relAt 1 2 0)).exists_

@[simp] theorem realize_tripleFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E tripleFormula env ↔ TripleRel E (env 0) (env 1) (env 2) (env 3) := by
  simp only [tripleFormula, realize_exists, realize_and, realize_orderedPairAt,
    realize_relAt, TripleRel]
  rfl

def tripleAt {n : ℕ} (R p a b : Fin n) : Formula n :=
  tripleFormula.rename (fourVars R p a b)

@[simp] theorem realize_tripleAt (E : M → M → Prop) {n : ℕ}
    (R p a b : Fin n) (env : Fin n → M) :
    Realize E (tripleAt R p a b) env ↔ TripleRel E (env R) (env p) (env a) (env b) := by
  simp only [tripleAt, realize_rename, realize_tripleFormula]
  rfl

def IsTripleRelation (E : M → M → Prop) (R P A B : M) : Prop :=
  ∀ z : M, E z R → ∃ p : M, E p P ∧ ∃ a : M, E a A ∧
    ∃ b : M, E b B ∧ ∃ ab : M, IsOrderedPair E ab a b ∧ IsOrderedPair E z p ab

/-- Slots `[R,P,A,B]`. -/
def tripleRelationFormula : Formula 4 :=
  .all ((Formula.member 0 1).implies
    ((Formula.member 0 3).and
      ((Formula.member 0 5).and
        ((Formula.member 0 7).and
          ((orderedPairAt 0 2 1).and (orderedPairAt 4 3 0)).exists_).exists_).exists_).exists_)

@[simp] theorem realize_tripleRelationFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E tripleRelationFormula env ↔
      IsTripleRelation E (env 0) (env 1) (env 2) (env 3) := by
  simp only [tripleRelationFormula, Realize, realize_exists, realize_and,
    realize_orderedPairAt, IsTripleRelation]
  rfl

def tripleRelationAt {n : ℕ} (R P A B : Fin n) : Formula n :=
  tripleRelationFormula.rename (fourVars R P A B)

@[simp] theorem realize_tripleRelationAt (E : M → M → Prop) {n : ℕ}
    (R P A B : Fin n) (env : Fin n → M) :
    Realize E (tripleRelationAt R P A B) env ↔
      IsTripleRelation E (env R) (env P) (env A) (env B) := by
  simp only [tripleRelationAt, realize_rename, realize_tripleRelationFormula]
  rfl

theorem triple_iff_rel_pair (hZF : ZFModel E) (R p a b : M) :
    TripleRel E R p a b ↔ Rel E R p (orderedPair hZF a b) := by
  constructor
  · rintro ⟨ab, hab, hp⟩
    exact ((isOrderedPair_iff hZF ab a b).mp hab) ▸ hp
  · intro h
    exact ⟨orderedPair hZF a b, (isOrderedPair_iff hZF _ a b).mpr rfl, h⟩

theorem triple_iff_mem (hZF : ZFModel E) (R p a b : M) :
    TripleRel E R p a b ↔ E (orderedPair hZF p (orderedPair hZF a b)) R :=
  (triple_iff_rel_pair hZF R p a b).trans (rel_iff_mem_orderedPair hZF R p _)

theorem tripleRelation_iff (hZF : ZFModel E) (R P A B : M) :
    IsTripleRelation E R P A B ↔ IsRelation E R P (product hZF A B) := by
  constructor
  · intro h z hz
    obtain ⟨p, hp, a, ha, b, hb, ab, hab, hzp⟩ := h z hz
    exact ⟨p, hp, ab,
      (mem_product hZF ab A B).mpr ⟨a, ha, b, hb,
        (isOrderedPair_iff hZF ab a b).mp hab⟩, hzp⟩
  · intro h z hz
    obtain ⟨p, hp, ab, hab, hzp⟩ := h z hz
    obtain ⟨a, ha, b, hb, heq⟩ := (mem_product hZF ab A B).mp hab
    exact ⟨p, hp, a, ha, b, hb, ab, (isOrderedPair_iff hZF ab a b).mpr heq, hzp⟩

theorem triple_typed (hZF : ZFModel E) {R P A B p a b : M}
    (hR : IsTripleRelation E R P A B) (h : TripleRel E R p a b) :
    E p P ∧ E a A ∧ E b B := by
  obtain ⟨hp, hab⟩ := rel_typed hZF ((tripleRelation_iff hZF R P A B).mp hR)
    ((triple_iff_rel_pair hZF R p a b).mp h)
  obtain ⟨a', ha, b', hb, heq⟩ := (mem_product hZF _ A B).mp hab
  obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hZF a b a' b').mp heq
  exact ⟨hp, ha, hb⟩

theorem tripleRelation_mono {R P Q A B C D : M}
    (hR : IsTripleRelation E R P A B)
    (hPQ : Subset E P Q) (hAC : Subset E A C) (hBD : Subset E B D) :
    IsTripleRelation E R Q C D := by
  intro z hz
  obtain ⟨p, hp, a, ha, b, hb, ab, hab, hzp⟩ := hR z hz
  exact ⟨p, hPQ p hp, a, hAC a ha, b, hBD b hb, ab, hab, hzp⟩

theorem triple_mono {R S p a b : M} (hRS : Subset E R S)
    (h : TripleRel E R p a b) : TripleRel E S p a b := by
  obtain ⟨ab, hab, z, hzp, hz⟩ := h
  exact ⟨ab, hab, z, hzp, hRS z hz⟩

theorem triple_ext (hZF : ZFModel E) {R S P Q A B C D : M}
    (hR : IsTripleRelation E R P A B) (hS : IsTripleRelation E S Q C D)
    (h : ∀ p a b : M, TripleRel E R p a b ↔ TripleRel E S p a b) : R = S := by
  apply hZF.extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨p, _, a, _, b, _, ab, hab, hzp⟩ := hR z hz
    have hs := (triple_iff_mem hZF S p a b).mp ((h p a b).mp ⟨ab, hab, z, hzp, hz⟩)
    have hab' := (isOrderedPair_iff hZF ab a b).mp hab
    have hz' := (isOrderedPair_iff hZF z p ab).mp hzp
    rw [← hab', ← hz'] at hs
    exact hs
  · intro hz
    obtain ⟨p, _, a, _, b, _, ab, hab, hzp⟩ := hS z hz
    have hr := (triple_iff_mem hZF R p a b).mp ((h p a b).mpr ⟨ab, hab, z, hzp, hz⟩)
    have hab' := (isOrderedPair_iff hZF ab a b).mp hab
    have hz' := (isOrderedPair_iff hZF z p ab).mp hzp
    rw [← hab', ← hz'] at hr
    exact hr

/-- The context after unpacking the second coordinate is
`[b,a,p,ab,params]`; the defining ternary formula requires `[p,a,b,params]`. -/
def packedVariables (n : ℕ) : Fin (n + 3) → Fin (n + 4) :=
  Fin.cases 2 (Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ.succ.succ)))

def packedFormula {n : ℕ} (φ : Formula (n + 3)) : Formula (n + 2) :=
  ((orderedPairAt 3 1 0).and (φ.rename (packedVariables n))).exists_.exists_

theorem packed_valuation {n : ℕ} (p ab a b : M) (params : Fin n → M) :
    (fun i => extend b (extend a (extend p (extend ab params))) (packedVariables n i)) =
      extend p (extend a (extend b params)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) j <;> rfl

theorem realize_packedFormula (E : M → M → Prop) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) (p ab : M) :
    Realize E (packedFormula φ) (extend p (extend ab params)) ↔
      ∃ a b : M, IsOrderedPair E ab a b ∧
        Realize E φ (extend p (extend a (extend b params))) := by
  simp only [packedFormula, realize_exists, realize_and, realize_orderedPairAt,
    realize_rename, packed_valuation]
  rfl

noncomputable def tripleGraph (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) (P A B : M) : M :=
  graph hZF (packedFormula φ) params P (product hZF A B)

theorem tripleGraph_typed (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) (P A B : M) :
    IsTripleRelation E (tripleGraph hZF φ params P A B) P A B :=
  (tripleRelation_iff hZF _ P A B).mpr
    (graph_relation hZF (packedFormula φ) params P (product hZF A B))

theorem triple_tripleGraph (hZF : ZFModel E) {n : ℕ}
    (φ : Formula (n + 3)) (params : Fin n → M) (P A B p a b : M) :
    TripleRel E (tripleGraph hZF φ params P A B) p a b ↔
      E p P ∧ E a A ∧ E b B ∧ Realize E φ (extend p (extend a (extend b params))) := by
  rw [triple_iff_rel_pair hZF]
  change Rel E (graph hZF (packedFormula φ) params P (product hZF A B))
    p (orderedPair hZF a b) ↔ _
  rw [rel_graph hZF, realize_packedFormula]
  constructor
  · rintro ⟨hp, hab, a', b', hpair, hφ⟩
    obtain ⟨ha', hb'⟩ := (orderedPair_eq_iff hZF a b a' b').mp
      ((isOrderedPair_iff hZF _ a' b').mp hpair)
    subst a'
    subst b'
    obtain ⟨a', ha, b', hb, heq⟩ := (mem_product hZF _ A B).mp hab
    obtain ⟨rfl, rfl⟩ := (orderedPair_eq_iff hZF a b a' b').mp heq
    exact ⟨hp, ha, hb, hφ⟩
  · rintro ⟨hp, ha, hb, hφ⟩
    exact ⟨hp, (mem_product hZF _ A B).mpr ⟨a, ha, b, hb, rfl⟩,
      a, b, (isOrderedPair_iff hZF _ a b).mpr rfl, hφ⟩

noncomputable def diagonal (hZF : ZFModel E) (P A : M) : M :=
  tripleGraph hZF (n := 0) (.equal 1 2) Fin.elim0 P A A

theorem diagonal_typed (hZF : ZFModel E) (P A : M) :
    IsTripleRelation E (diagonal hZF P A) P A A :=
  tripleGraph_typed hZF _ _ _ _ _

theorem triple_diagonal (hZF : ZFModel E) (P A p a b : M) :
    TripleRel E (diagonal hZF P A) p a b ↔ E p P ∧ E a A ∧ a = b := by
  rw [diagonal, triple_tripleGraph]
  change (E p P ∧ E a A ∧ E b A ∧ a = b) ↔ _
  constructor
  · rintro ⟨hp, ha, _, heq⟩
    exact ⟨hp, ha, heq⟩
  · rintro ⟨hp, ha, rfl⟩
    exact ⟨hp, ha, ha, rfl⟩

/-- An actual relation with its two name coordinates exchanged. -/
noncomputable def transpose (hZF : ZFModel E) (R P A B : M) : M :=
  tripleGraph hZF (tripleAt 3 0 2 1) (fun _ : Fin 1 => R) P B A

theorem transpose_typed (hZF : ZFModel E) (R P A B : M) :
    IsTripleRelation E (transpose hZF R P A B) P B A :=
  tripleGraph_typed hZF _ _ _ _ _

theorem triple_transpose (hZF : ZFModel E) (R P A B p a b : M) :
    TripleRel E (transpose hZF R P A B) p a b ↔
      E p P ∧ E a B ∧ E b A ∧ TripleRel E R p b a := by
  rw [transpose, triple_tripleGraph, realize_tripleAt]
  rfl

theorem triple_transpose_iff (hZF : ZFModel E) {R P A B : M}
    (hR : IsTripleRelation E R P A B) (p a b : M) :
    TripleRel E (transpose hZF R P A B) p a b ↔ TripleRel E R p b a := by
  rw [triple_transpose hZF]
  exact ⟨fun h => h.2.2.2, fun h =>
    ⟨(triple_typed hZF hR h).1, (triple_typed hZF hR h).2.2,
      (triple_typed hZF hR h).2.1, h⟩⟩

/-- Slots `[p,a,c,R,S]`; composition keeps the condition coordinate. -/
def compositionFormula : Formula 5 :=
  ((tripleAt 4 1 2 0).and (tripleAt 5 1 0 3)).exists_

@[simp] theorem realize_compositionFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E compositionFormula env ↔ ∃ b : M,
      TripleRel E (env 3) (env 0) (env 1) b ∧
        TripleRel E (env 4) (env 0) b (env 2) := by
  simp only [compositionFormula, realize_exists, realize_and, realize_tripleAt]
  rfl

noncomputable def compose (hZF : ZFModel E) (R S P A C : M) : M :=
  tripleGraph hZF compositionFormula (params2 R S) P A C

theorem compose_typed (hZF : ZFModel E) (R S P A C : M) :
    IsTripleRelation E (compose hZF R S P A C) P A C :=
  tripleGraph_typed hZF _ _ _ _ _

theorem triple_compose (hZF : ZFModel E) (R S P A C p a c : M) :
    TripleRel E (compose hZF R S P A C) p a c ↔
      E p P ∧ E a A ∧ E c C ∧ ∃ b : M, TripleRel E R p a b ∧ TripleRel E S p b c := by
  rw [compose, triple_tripleGraph, realize_compositionFormula]
  rfl

theorem triple_compose_iff (hZF : ZFModel E) {R S P A B C : M}
    (hR : IsTripleRelation E R P A B) (hS : IsTripleRelation E S P B C) (p a c : M) :
    TripleRel E (compose hZF R S P A C) p a c ↔
      ∃ b : M, TripleRel E R p a b ∧ TripleRel E S p b c := by
  rw [triple_compose hZF]
  constructor
  · exact fun h => h.2.2.2
  · rintro ⟨b, hR', hS'⟩
    exact ⟨(triple_typed hZF hR hR').1, (triple_typed hZF hR hR').2.1,
      (triple_typed hZF hS hS').2.2, b, hR', hS'⟩

noncomputable def restrict (hZF : ZFModel E) (R P A B : M) : M :=
  tripleGraph hZF (tripleAt 3 0 1 2) (fun _ : Fin 1 => R) P A B

theorem restrict_typed (hZF : ZFModel E) (R P A B : M) :
    IsTripleRelation E (restrict hZF R P A B) P A B :=
  tripleGraph_typed hZF _ _ _ _ _

theorem triple_restrict (hZF : ZFModel E) (R P A B p a b : M) :
    TripleRel E (restrict hZF R P A B) p a b ↔
      E p P ∧ E a A ∧ E b B ∧ TripleRel E R p a b := by
  rw [restrict, triple_tripleGraph, realize_tripleAt]
  rfl

theorem restrict_subset (hZF : ZFModel E) (R P A B : M) :
    Subset E (restrict hZF R P A B) R := by
  intro z hz
  obtain ⟨p, _, a, _, b, _, ab, hab, hzp⟩ := restrict_typed hZF R P A B z hz
  have htr : TripleRel E (restrict hZF R P A B) p a b := ⟨ab, hab, z, hzp, hz⟩
  have hmem := (triple_iff_mem hZF R p a b).mp ((triple_restrict hZF R P A B p a b).mp htr).2.2.2
  have hab' := (isOrderedPair_iff hZF ab a b).mp hab
  have hz' := (isOrderedPair_iff hZF z p ab).mp hzp
  rw [← hab', ← hz'] at hmem
  exact hmem

theorem triple_union (hZF : ZFModel E) (S p a b : M) :
    TripleRel E (union hZF S) p a b ↔ ∃ R : M, E R S ∧ TripleRel E R p a b := by
  rw [triple_iff_mem hZF, mem_union hZF]
  exact exists_congr (fun R => and_congr_right
    (fun _ => (triple_iff_mem hZF R p a b).symm))

theorem tripleRelation_union (hZF : ZFModel E) {S P A B : M}
    (hS : ∀ R : M, E R S → IsTripleRelation E R P A B) :
    IsTripleRelation E (union hZF S) P A B := by
  intro z hz
  obtain ⟨R, hRS, hzR⟩ := (mem_union hZF z S).mp hz
  exact hS R hRS z hzR

theorem triple_binaryUnion (hZF : ZFModel E) (R S p a b : M) :
    TripleRel E (binaryUnion hZF R S) p a b ↔ TripleRel E R p a b ∨ TripleRel E S p a b := by
  simp only [triple_iff_mem hZF, mem_binaryUnion hZF]

theorem tripleRelation_binaryUnion (hZF : ZFModel E) {R S P A B : M}
    (hR : IsTripleRelation E R P A B) (hS : IsTripleRelation E S P A B) :
    IsTripleRelation E (binaryUnion hZF R S) P A B := by
  intro z hz
  rcases (mem_binaryUnion hZF z R S).mp hz with hz | hz
  · exact hR z hz
  · exact hS z hz

/-- Slots `[p,a,b,R,L]`: one R-related condition q is above p in L. -/
def lowerFormula : Formula 5 :=
  ((relAt 5 1 0).and (tripleAt 4 0 2 3)).exists_

@[simp] theorem realize_lowerFormula (E : M → M → Prop) (env : Fin 5 → M) :
    Realize E lowerFormula env ↔ ∃ q : M,
      Rel E (env 4) (env 0) q ∧ TripleRel E (env 3) q (env 1) (env 2) := by
  simp only [lowerFormula, realize_exists, realize_and, realize_relAt, realize_tripleAt]
  rfl

/-- Downward closure along an actual condition-order graph. This operation
does not assume that the supplied graph is an order; order laws can later
be used to prove its persistence properties. -/
noncomputable def lower (hZF : ZFModel E) (R L P A B : M) : M :=
  tripleGraph hZF lowerFormula (params2 R L) P A B

theorem lower_typed (hZF : ZFModel E) (R L P A B : M) :
    IsTripleRelation E (lower hZF R L P A B) P A B :=
  tripleGraph_typed hZF _ _ _ _ _

theorem triple_lower (hZF : ZFModel E) (R L P A B p a b : M) :
    TripleRel E (lower hZF R L P A B) p a b ↔
      E p P ∧ E a A ∧ E b B ∧ ∃ q : M, Rel E L p q ∧ TripleRel E R q a b := by
  rw [lower, triple_tripleGraph, realize_lowerFormula]
  rfl

theorem triple_lower_iff (hZF : ZFModel E) {R L P A B : M}
    (hR : IsTripleRelation E R P A B) (p a b : M) :
    TripleRel E (lower hZF R L P A B) p a b ↔
      E p P ∧ ∃ q : M, Rel E L p q ∧ TripleRel E R q a b := by
  rw [triple_lower hZF]
  constructor
  · exact fun h => ⟨h.1, h.2.2.2⟩
  · rintro ⟨hp, q, hpq, hq⟩
    exact ⟨hp, (triple_typed hZF hR hq).2.1, (triple_typed hZF hR hq).2.2, q, hpq, hq⟩

end Boffa.InternalNameRelations
