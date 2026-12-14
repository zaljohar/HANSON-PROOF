import Boffa.InternalTransfiniteRecursion
import Boffa.InternalRelationOperations

/-!
# Actual transitive closures inside arbitrary ground models

An actual recursion on internal omega repeatedly unfolds membership. Its
range union is the least transitive superset of the supplied ground set.
All induction predicates and recursion rules are fixed standard formulas;
neither external well-foundedness nor omega-standardness is required.
-/

namespace Boffa.InternalTransitiveClosure

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalFunctionRestrictions InternalUnboundedFunctions InternalOrdinals
  InternalOmega InternalBoundedRecursion InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop}

def Unfold (E : M → M → Prop) (A i g y : M) : Prop :=
  ∀ x : M, E x y ↔ E x A ∨
    ∃ j : M, E j i ∧ ∃ b : M, Rel E g j b ∧ ∃ z : M, E z b ∧ E x z

/-- Slots `[x,A,i,g]`. -/
def unfoldMemberFormula : Formula 4 :=
  (Formula.member 0 1).or
    (((Formula.member 0 3).and
      (((relAt 5 1 0).and
        (((Formula.member 0 1).and (Formula.member 3 0)).exists_)).exists_)).exists_)

@[simp] theorem realize_unfoldMemberFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E unfoldMemberFormula env ↔ E (env 0) (env 1) ∨
      ∃ j : M, E j (env 2) ∧ ∃ b : M, Rel E (env 3) j b ∧
        ∃ z : M, E z b ∧ E (env 0) z := by
  simp only [unfoldMemberFormula, realize_or, realize_exists, realize_and,
    Realize, realize_relAt]
  rfl

/-- Slots `[i,g,y,A]`, in the recursion convention. -/
def unfoldFormula : Formula 4 :=
  .all ((Formula.member 0 3).iff
    (unfoldMemberFormula.rename
      (Fin.cases 0 (Fin.cases 4 (Fin.cases 1 (fun _ => 2))))))

@[simp] theorem realize_unfoldFormula (E : M → M → Prop) (env : Fin 4 → M) :
    Realize E unfoldFormula env ↔ Unfold E (env 3) (env 0) (env 1) (env 2) := by
  simp only [unfoldFormula, Realize, realize_iff, realize_rename,
    realize_unfoldMemberFormula, Unfold]
  rfl

theorem unfold_unique (hZF : ZFModel E) {A i g y z : M}
    (hy : Unfold E A i g y) (hz : Unfold E A i g z) : y = z :=
  hZF.extensionality y z (fun x => (hy x).trans (hz x).symm)

theorem exists_unique_unfold (hZF : ZFModel E) (A : M) {i g : M}
    (hg : IsFunctionOn E g i) : ∃! y : M, Unfold E A i g y := by
  obtain ⟨R, hR⟩ := exists_fullRange hZF hg
  let y := binaryUnion hZF A (union hZF (union hZF R))
  have hy : Unfold E A i g y := by
    intro x
    rw [mem_binaryUnion hZF]
    apply or_congr Iff.rfl
    constructor
    · intro hx
      obtain ⟨z, hz, hxz⟩ := (mem_union hZF x (union hZF R)).mp hx
      obtain ⟨b, hb, hzb⟩ := (mem_union hZF z R).mp hz
      obtain ⟨j, hjb⟩ := (hR b).mp hb
      exact ⟨j, functionOn_typed hZF hg hjb, b, hjb, z, hzb, hxz⟩
    · rintro ⟨j, _, b, hjb, z, hzb, hxz⟩
      exact (mem_union hZF x (union hZF R)).mpr
        ⟨z, (mem_union hZF z R).mpr ⟨b, (hR b).mpr ⟨j, hjb⟩, hzb⟩, hxz⟩
  exact ⟨y, hy, fun z hz => unfold_unique hZF hz hy⟩

theorem unfold_restrict_iff (hZF : ZFModel E) (A i f y : M) :
    Unfold E A i (restrict hZF f i) y ↔ Unfold E A i f y := by
  constructor <;> intro h x <;> rw [h x] <;> apply or_congr Iff.rfl
  · constructor
    · rintro ⟨j, hj, b, hjb, z, hzb, hxz⟩
      exact ⟨j, hj, b, ((rel_restrict hZF f i j b).mp hjb).1, z, hzb, hxz⟩
    · rintro ⟨j, hj, b, hjb, z, hzb, hxz⟩
      exact ⟨j, hj, b, (rel_restrict hZF f i j b).mpr ⟨hjb, hj⟩, z, hzb, hxz⟩
  · constructor
    · rintro ⟨j, hj, b, hjb, z, hzb, hxz⟩
      exact ⟨j, hj, b, (rel_restrict hZF f i j b).mpr ⟨hjb, hj⟩, z, hzb, hxz⟩
    · rintro ⟨j, hj, b, hjb, z, hzb, hxz⟩
      exact ⟨j, hj, b, ((rel_restrict hZF f i j b).mp hjb).1, z, hzb, hxz⟩

theorem exists_unfolding (hZF : ZFModel E) (A : M) :
    ∃ f : M, IsFunctionOn E f (omega hZF) ∧
      ∀ i : M, E i (omega hZF) → ∀ y : M, Rel E f i y → Unfold E A i f y := by
  obtain ⟨f, hf⟩ := InternalTransfiniteRecursion.exists_recursion hZF
    (omega_isOrdinal hZF) unfoldFormula (fun _ : Fin 1 => A) (by
      intro i _ g hg
      obtain ⟨y, hy, hu⟩ := exists_unique_unfold hZF A hg
      refine ⟨y, (realize_unfoldFormula E _).mpr hy, ?_⟩
      intro z hz
      exact hu z ((realize_unfoldFormula E _).mp hz))
  refine ⟨f, hf.1, ?_⟩
  intro i hi y hiy
  exact (unfold_restrict_iff hZF A i f y).mp
    ((realize_unfoldFormula E _).mp
      ((recurrence_iff_restrict hZF unfoldFormula (fun _ : Fin 1 => A) _ f).mp
        hf.2 i y hi hiy))

/-- Slots `[i,f,B]`: every history value at i is contained in B. -/
def valueSubsetFormula : Formula 3 :=
  .all ((relAt 2 1 0).implies (subsetFormula.rename (binaryVars 0 3)))

@[simp] theorem realize_valueSubsetFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E valueSubsetFormula env ↔
      ∀ y : M, Rel E (env 1) (env 0) y → Subset E y (env 2) := by
  simp only [valueSubsetFormula, Realize, realize_relAt, realize_rename,
    realize_subsetFormula]
  rfl

def IsTransitiveClosure (E : M → M → Prop) (A T : M) : Prop :=
  Transitive E T ∧ Subset E A T ∧
    ∀ B : M, Transitive E B → Subset E A B → Subset E T B

/-- Slots `[A,T]`; least transitive superset, entirely in membership language. -/
def transitiveClosureFormula : Formula 2 :=
  (transitiveAt 1).and ((subsetFormula.rename (binaryVars 0 1)).and
    (.all ((transitiveAt 0).implies
      ((subsetFormula.rename (binaryVars 1 0)).implies
        (subsetFormula.rename (binaryVars 2 0))))))

@[simp] theorem realize_transitiveClosureFormula (E : M → M → Prop)
    (env : Fin 2 → M) :
    Realize E transitiveClosureFormula env ↔ IsTransitiveClosure E (env 0) (env 1) := by
  simp only [transitiveClosureFormula, realize_and, realize_transitiveAt,
    realize_rename, realize_subsetFormula, Realize, IsTransitiveClosure]
  rfl

def transitiveClosureAt {n : ℕ} (A T : Fin n) : Formula n :=
  transitiveClosureFormula.rename (binaryVars A T)

@[simp] theorem realize_transitiveClosureAt (E : M → M → Prop) {n : ℕ}
    (A T : Fin n) (env : Fin n → M) :
    Realize E (transitiveClosureAt A T) env ↔ IsTransitiveClosure E (env A) (env T) := by
  simp only [transitiveClosureAt, realize_rename, realize_transitiveClosureFormula]
  rfl

theorem transitiveClosure_unique (hZF : ZFModel E) {A T U : M}
    (hT : IsTransitiveClosure E A T) (hU : IsTransitiveClosure E A U) : T = U :=
  hZF.extensionality T U (fun x => ⟨hT.2.2 U hU.1 hU.2.1 x,
    hU.2.2 T hT.1 hT.2.1 x⟩)

theorem exists_unique_transitiveClosure (hZF : ZFModel E) (A : M) :
    ∃! T : M, IsTransitiveClosure E A T := by
  obtain ⟨f, hf, hr⟩ := exists_unfolding hZF A
  obtain ⟨R, hR⟩ := exists_fullRange hZF hf
  let T := union hZF R
  have htrans : Transitive E T := by
    intro x hx z hzx
    obtain ⟨a, ha, hxa⟩ := (mem_union hZF x R).mp hx
    obtain ⟨i, hia⟩ := (hR a).mp ha
    have hi := functionOn_typed hZF hf hia
    obtain ⟨b, hib⟩ := hf.2.2 (succ hZF i) (succ_mem_omega hZF hi)
    have hzb : E z b := (hr _ (succ_mem_omega hZF hi) b hib z).mpr
      (Or.inr ⟨i, (mem_succ hZF i i).mpr (Or.inr rfl), a, hia, x, hxa, hzx⟩)
    exact (mem_union hZF z R).mpr ⟨b, (hR b).mpr ⟨_, hib⟩, hzb⟩
  have hAT : Subset E A T := by
    obtain ⟨a, h0a⟩ := hf.2.2 (empty hZF) (empty_mem_omega hZF)
    intro x hx
    exact (mem_union hZF x R).mpr ⟨a, (hR a).mpr ⟨_, h0a⟩,
      (hr _ (empty_mem_omega hZF) a h0a x).mpr (Or.inl hx)⟩
  have hmin : ∀ B : M, Transitive E B → Subset E A B → Subset E T B := by
    intro B hB hAB
    have hind := InternalInduction.bounded_induction hZF (omega hZF)
      valueSubsetFormula (params2 f B) (by
        intro i hi ih
        apply (realize_valueSubsetFormula E _).mpr
        intro a hia x hxa
        rcases (hr i hi a hia x).mp hxa with hx | ⟨j, hj, b, hjb, z, hzb, hxz⟩
        · exact hAB x hx
        · have hbB := (realize_valueSubsetFormula E _).mp
            (ih j ((omega_transitive hZF) i hi j hj) hj) b hjb
          exact hB z (hbB z hzb) x hxz)
    intro x hx
    obtain ⟨a, ha, hxa⟩ := (mem_union hZF x R).mp hx
    obtain ⟨i, hia⟩ := (hR a).mp ha
    exact (realize_valueSubsetFormula E _).mp
      (hind i (functionOn_typed hZF hf hia)) a hia x hxa
  have hT : IsTransitiveClosure E A T := ⟨htrans, hAT, hmin⟩
  exact ⟨T, hT, fun U hU => transitiveClosure_unique hZF hU hT⟩

noncomputable def transitiveClosure (hZF : ZFModel E) (A : M) : M :=
  Classical.choose (exists_unique_transitiveClosure hZF A)

theorem isTransitiveClosure_transitiveClosure (hZF : ZFModel E) (A : M) :
    IsTransitiveClosure E A (transitiveClosure hZF A) :=
  (Classical.choose_spec (exists_unique_transitiveClosure hZF A)).1

theorem transitiveClosure_transitive (hZF : ZFModel E) (A : M) :
    Transitive E (transitiveClosure hZF A) :=
  (isTransitiveClosure_transitiveClosure hZF A).1

theorem subset_transitiveClosure (hZF : ZFModel E) (A : M) :
    Subset E A (transitiveClosure hZF A) :=
  (isTransitiveClosure_transitiveClosure hZF A).2.1

theorem transitiveClosure_minimal (hZF : ZFModel E) {A B : M}
    (hB : Transitive E B) (hAB : Subset E A B) :
    Subset E (transitiveClosure hZF A) B :=
  (isTransitiveClosure_transitiveClosure hZF A).2.2 B hB hAB

theorem mem_transitiveClosure_singleton (hZF : ZFModel E) (x : M) :
    E x (transitiveClosure hZF (singleton hZF x)) :=
  subset_transitiveClosure hZF _ x ((mem_singleton hZF x x).mpr rfl)

theorem isTransitiveClosure_iff_eq (hZF : ZFModel E) (A T : M) :
    IsTransitiveClosure E A T ↔ T = transitiveClosure hZF A :=
  ⟨fun h => transitiveClosure_unique hZF h (isTransitiveClosure_transitiveClosure hZF A),
    fun h => h.symm ▸ isTransitiveClosure_transitiveClosure hZF A⟩

theorem transitiveClosure_mono (hZF : ZFModel E) {A B : M} (hAB : Subset E A B) :
    Subset E (transitiveClosure hZF A) (transitiveClosure hZF B) :=
  transitiveClosure_minimal hZF (transitiveClosure_transitive hZF B)
    (fun x hx => subset_transitiveClosure hZF B x (hAB x hx))

theorem transitiveClosure_eq_of_transitive (hZF : ZFModel E) {A : M}
    (hA : Transitive E A) : transitiveClosure hZF A = A :=
  hZF.extensionality _ _ (fun x => ⟨transitiveClosure_minimal hZF hA (fun _ h => h) x,
    subset_transitiveClosure hZF A x⟩)

end Boffa.InternalTransitiveClosure
