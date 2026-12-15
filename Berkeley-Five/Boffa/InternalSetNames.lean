import Boffa.InternalFunctions

/-!
# Ground-coded hereditary set names

A set name is an actual ground object contained in an actual family closed
under all first coordinates of its name pairs. Every second coordinate is
an element of the supplied ground condition carrier. This is one fixed
first-order definition; it does not recurse along externally well-founded
membership or restrict names to externally finite codes.

Separation constructs the least closed family containing any name. Its
uniqueness permits functional Replacement to collect closures of any actual
ground family of names. Consequently the usual hereditary one-step name
criterion and ground set constructors require neither internal Choice nor a
supplied collection principle.
-/

namespace Boffa.InternalSetNames

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions

universe u
variable {M : Type u} {E : M → M → Prop}

/-- Every member of this actual family consists of pairs of a member of
the same family and a ground condition. -/
def ClosedNames (E : M → M → Prop) (P D : M) : Prop :=
  ∀ τ : M, E τ D → IsRelation E τ D P

/-- A name has an actual hereditary name family as witness. -/
def IsName (E : M → M → Prop) (P τ : M) : Prop :=
  ∃ D : M, E τ D ∧ ClosedNames E P D

def relationAt {n : ℕ} (f A B : Fin n) : Formula n :=
  relationFormula.rename (ternaryVars f A B)

@[simp] theorem realize_relationAt (E : M → M → Prop) {n : ℕ}
    (f A B : Fin n) (env : Fin n → M) :
    Realize E (relationAt f A B) env ↔ IsRelation E (env f) (env A) (env B) := by
  simp only [relationAt, realize_rename, realize_relationFormula]
  rfl

/-- Slots `[P,D]`. -/
def closedNamesFormula : Formula 2 :=
  .all ((Formula.member 0 2).implies (relationAt 0 2 1))

@[simp] theorem realize_closedNamesFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E closedNamesFormula env ↔ ClosedNames E (env 0) (env 1) := by
  simp only [closedNamesFormula, Realize, realize_relationAt, ClosedNames]
  rfl

def closedNamesAt {n : ℕ} (P D : Fin n) : Formula n :=
  closedNamesFormula.rename (binaryVars P D)

@[simp] theorem realize_closedNamesAt (E : M → M → Prop) {n : ℕ}
    (P D : Fin n) (env : Fin n → M) :
    Realize E (closedNamesAt P D) env ↔ ClosedNames E (env P) (env D) := by
  simp only [closedNamesAt, realize_rename, realize_closedNamesFormula]
  rfl

/-- Slots `[P,τ]`. -/
def nameFormula : Formula 2 :=
  ((Formula.member 2 0).and (closedNamesAt 1 0)).exists_

@[simp] theorem realize_nameFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E nameFormula env ↔ IsName E (env 0) (env 1) := by
  simp only [nameFormula, realize_exists, realize_and, realize_closedNamesAt,
    Realize, IsName]
  rfl

def nameAt {n : ℕ} (P τ : Fin n) : Formula n :=
  nameFormula.rename (binaryVars P τ)

@[simp] theorem realize_nameAt (E : M → M → Prop) {n : ℕ}
    (P τ : Fin n) (env : Fin n → M) :
    Realize E (nameAt P τ) env ↔ IsName E (env P) (env τ) := by
  simp only [nameAt, realize_rename, realize_nameFormula]
  rfl

theorem relation_mono {f A B C D : M} (hf : IsRelation E f A B)
    (hAC : Subset E A C) (hBD : Subset E B D) : IsRelation E f C D := by
  intro z hz
  obtain ⟨x, hx, y, hy, hxy⟩ := hf z hz
  exact ⟨x, hAC x hx, y, hBD y hy, hxy⟩

theorem closedNames_mono_conditions {P Q D : M}
    (hD : ClosedNames E P D) (hPQ : Subset E P Q) : ClosedNames E Q D := by
  intro τ hτ
  exact relation_mono (hD τ hτ) (fun _ h => h) hPQ

theorem name_mono_conditions {P Q τ : M}
    (hτ : IsName E P τ) (hPQ : Subset E P Q) : IsName E Q τ := by
  obtain ⟨D, hτD, hD⟩ := hτ
  exact ⟨D, hτD, closedNames_mono_conditions hD hPQ⟩

theorem name_of_mem_closed {P D τ : M} (hD : ClosedNames E P D)
    (hτ : E τ D) : IsName E P τ := ⟨D, hτ, hD⟩

theorem child_mem_closed (hZF : ZFModel E) {P D τ ρ p : M}
    (hD : ClosedNames E P D) (hτ : E τ D) (hρp : Rel E τ ρ p) :
    E ρ D ∧ E p P := rel_typed hZF (hD τ hτ) hρp

theorem name_child (hZF : ZFModel E) {P τ ρ p : M}
    (hτ : IsName E P τ) (hρp : Rel E τ ρ p) : IsName E P ρ ∧ E p P := by
  obtain ⟨D, hτD, hD⟩ := hτ
  obtain ⟨hρD, hpP⟩ := child_mem_closed hZF hD hτD hρp
  exact ⟨⟨D, hρD, hD⟩, hpP⟩

theorem closedNames_empty (hZF : ZFModel E) (P : M) :
    ClosedNames E P (empty hZF) := by
  intro τ hτ
  exact (mem_empty hZF τ hτ).elim

theorem closedNames_union (hZF : ZFModel E) {P S : M}
    (hS : ∀ D : M, E D S → ClosedNames E P D) :
    ClosedNames E P (union hZF S) := by
  intro τ hτ
  obtain ⟨D, hDS, hτD⟩ := (mem_union hZF τ S).mp hτ
  apply relation_mono (hS D hDS τ hτD) ?_ (fun _ h => h)
  intro x hx
  exact (mem_union hZF x S).mpr ⟨D, hDS, hx⟩

theorem closedNames_binaryUnion (hZF : ZFModel E) {P D C : M}
    (hD : ClosedNames E P D) (hC : ClosedNames E P C) :
    ClosedNames E P (binaryUnion hZF D C) := by
  apply closedNames_union hZF
  intro B hB
  rcases (mem_pair hZF B D C).mp hB with rfl | rfl
  · exact hD
  · exact hC

theorem closedNames_insert (hZF : ZFModel E) {P D τ : M}
    (hD : ClosedNames E P D) (hτ : IsRelation E τ D P) :
    ClosedNames E P (insert hZF τ D) := by
  intro σ hσ
  have hinc : Subset E D (insert hZF τ D) :=
    fun x hx => (mem_insert hZF x τ D).mpr (Or.inr hx)
  rcases (mem_insert hZF σ τ D).mp hσ with rfl | hσD
  · exact relation_mono hτ hinc (fun _ h => h)
  · exact relation_mono (hD σ hσD) hinc (fun _ h => h)

/-- An actual set of pairs whose child names lie in a common closed
family is itself a name. The family is extended by just this new name. -/
theorem name_of_relation (hZF : ZFModel E) {P D τ : M}
    (hD : ClosedNames E P D) (hτ : IsRelation E τ D P) : IsName E P τ :=
  ⟨insert hZF τ D, (mem_insert hZF τ τ D).mpr (Or.inl rfl),
    closedNames_insert hZF hD hτ⟩

theorem name_empty (hZF : ZFModel E) (P : M) : IsName E P (empty hZF) := by
  apply name_of_relation hZF (closedNames_empty hZF P)
  intro z hz
  exact (mem_empty hZF z hz).elim

/-- The least actual hereditary name family, including the root itself. -/
def IsNameClosure (E : M → M → Prop) (P τ C : M) : Prop :=
  E τ C ∧ ClosedNames E P C ∧
    ∀ D : M, E τ D → ClosedNames E P D → Subset E C D

def subsetAt {n : ℕ} (A B : Fin n) : Formula n :=
  subsetFormula.rename (binaryVars A B)

@[simp] theorem realize_subsetAt (E : M → M → Prop) {n : ℕ}
    (A B : Fin n) (env : Fin n → M) :
    Realize E (subsetAt A B) env ↔ Subset E (env A) (env B) := by
  simp only [subsetAt, realize_rename, realize_subsetFormula]
  rfl

/-- Slots `[P,τ,C]`. -/
def nameClosureFormula : Formula 3 :=
  (Formula.member 1 2).and ((closedNamesAt 0 2).and
    (.all ((Formula.member 2 0).implies
      ((closedNamesAt 1 0).implies (subsetAt 3 0)))))

@[simp] theorem realize_nameClosureFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E nameClosureFormula env ↔ IsNameClosure E (env 0) (env 1) (env 2) := by
  simp only [nameClosureFormula, realize_and, realize_closedNamesAt,
    realize_subsetAt, Realize, IsNameClosure]
  rfl

def nameClosureAt {n : ℕ} (P τ C : Fin n) : Formula n :=
  nameClosureFormula.rename (ternaryVars P τ C)

@[simp] theorem realize_nameClosureAt (E : M → M → Prop) {n : ℕ}
    (P τ C : Fin n) (env : Fin n → M) :
    Realize E (nameClosureAt P τ C) env ↔ IsNameClosure E (env P) (env τ) (env C) := by
  simp only [nameClosureAt, realize_rename, realize_nameClosureFormula]
  rfl

/-- Slots `[x,P,τ]`: x belongs to every closed name family containing τ. -/
def closureMemberFormula : Formula 3 :=
  .all ((Formula.member 3 0).implies
    ((closedNamesAt 2 0).implies (Formula.member 1 0)))

@[simp] theorem realize_closureMemberFormula (E : M → M → Prop) (env : Fin 3 → M) :
    Realize E closureMemberFormula env ↔
      ∀ D : M, E (env 2) D → ClosedNames E (env 1) D → E (env 0) D := by
  simp only [closureMemberFormula, Realize, realize_closedNamesAt]
  rfl

/-- A unique least name closure is obtained by Separation in any given
closed witness; uniqueness is independent of that witness. -/
theorem exists_nameClosure (hZF : ZFModel E) {P τ : M} (hτ : IsName E P τ) :
    ∃ C : M, IsNameClosure E P τ C := by
  obtain ⟨D, hτD, hD⟩ := hτ
  obtain ⟨C, hC⟩ := hZF.separation 2 closureMemberFormula (params2 P τ) D
  have hmem : ∀ x : M, E x C ↔ E x D ∧
      ∀ B : M, E τ B → ClosedNames E P B → E x B := by
    intro x
    exact (hC x).trans (and_congr_right (fun _ => realize_closureMemberFormula E _))
  refine ⟨C, (hmem τ).mpr ⟨hτD, fun _ h _ => h⟩, ?_, ?_⟩
  · intro σ hσ z hz
    have hσ' := (hmem σ).mp hσ
    obtain ⟨ρ, hρD, p, hpP, hpair⟩ := hD σ hσ'.1 z hz
    refine ⟨ρ, (hmem ρ).mpr ⟨hρD, ?_⟩, p, hpP, hpair⟩
    intro B hτB hB
    exact (child_mem_closed hZF hB (hσ'.2 B hτB hB) ⟨z, hpair, hz⟩).1
  · intro B hτB hB x hx
    exact ((hmem x).mp hx).2 B hτB hB

theorem nameClosure_unique (hZF : ZFModel E) {P τ C D : M}
    (hC : IsNameClosure E P τ C) (hD : IsNameClosure E P τ D) : C = D := by
  apply hZF.extensionality
  intro x
  exact ⟨hC.2.2 D hD.1 hD.2.1 x, hD.2.2 C hC.1 hC.2.1 x⟩

theorem exists_unique_nameClosure (hZF : ZFModel E) {P τ : M}
    (hτ : IsName E P τ) : ∃! C : M, IsNameClosure E P τ C := by
  obtain ⟨C, hC⟩ := exists_nameClosure hZF hτ
  exact ⟨C, hC, fun D hD => nameClosure_unique hZF hD hC⟩

noncomputable def nameClosure (hZF : ZFModel E) {P τ : M}
    (hτ : IsName E P τ) : M := Classical.choose (exists_nameClosure hZF hτ)

theorem isNameClosure_nameClosure (hZF : ZFModel E) {P τ : M}
    (hτ : IsName E P τ) : IsNameClosure E P τ (nameClosure hZF hτ) :=
  Classical.choose_spec (exists_nameClosure hZF hτ)

theorem nameClosure_mem_iff (hZF : ZFModel E) {P τ : M} (hτ : IsName E P τ) (x : M) :
    E x (nameClosure hZF hτ) ↔
      ∀ D : M, E τ D → ClosedNames E P D → E x D := by
  have hC := isNameClosure_nameClosure hZF hτ
  exact ⟨fun hx D hτD hD => hC.2.2 D hτD hD x hx,
    fun h => h _ hC.1 hC.2.1⟩

/-- Functional Replacement collects the unique closures of a represented
family. No choice of arbitrary witnesses is collected. -/
theorem exists_closureCollection (hZF : ZFModel E) {P A : M}
    (hA : ∀ τ : M, E τ A → IsName E P τ) :
    ∃ S : M, ∀ C : M, E C S ↔ ∃ τ : M, E τ A ∧ IsNameClosure E P τ C := by
  let φ : Formula 3 := nameClosureAt 2 0 1
  have htotal : ∀ τ : M, E τ A → ∃! C : M,
      Realize E φ (extend τ (extend C (fun _ : Fin 1 => P))) := by
    intro τ hτ
    obtain ⟨C, hC, huniq⟩ := exists_unique_nameClosure hZF (hA τ hτ)
    exact ⟨C, (realize_nameClosureAt E 2 0 1 _).mpr hC,
      fun B hB => huniq B ((realize_nameClosureAt E 2 0 1 _).mp hB)⟩
  obtain ⟨S, hS⟩ := hZF.replacement 1 φ (fun _ : Fin 1 => P) A htotal
  refine ⟨S, ?_⟩
  intro C
  rw [hS C]
  simp only [φ, realize_nameClosureAt]
  rfl

/-- Every actual ground family of names is contained in one actual closed
name family. The construction uses the preceding unique-closure collection. -/
theorem exists_common_closedNames (hZF : ZFModel E) {P A : M}
    (hA : ∀ τ : M, E τ A → IsName E P τ) :
    ∃ D : M, Subset E A D ∧ ClosedNames E P D := by
  obtain ⟨S, hS⟩ := exists_closureCollection hZF hA
  refine ⟨union hZF S, ?_, closedNames_union hZF ?_⟩
  · intro τ hτ
    obtain ⟨C, hC⟩ := exists_nameClosure hZF (hA τ hτ)
    exact (mem_union hZF τ S).mpr ⟨C, (hS C).mpr ⟨τ, hτ, hC⟩, hC.1⟩
  · intro C hC
    obtain ⟨_, _, hclosed⟩ := (hS C).mp hC
    exact hclosed.2.1

theorem name_of_relation_to_names (hZF : ZFModel E) {P A τ : M}
    (hA : ∀ ρ : M, E ρ A → IsName E P ρ) (hτ : IsRelation E τ A P) :
    IsName E P τ := by
  obtain ⟨D, hAD, hD⟩ := exists_common_closedNames hZF hA
  exact name_of_relation hZF hD (relation_mono hτ hAD (fun _ h => h))

/-- Any first coordinate of a pair belonging to a graph lies in its
actual double union, without a supplied coordinate bound. -/
theorem rel_first_mem_doubleUnion (hZF : ZFModel E) {τ ρ p : M}
    (hρp : Rel E τ ρ p) : E ρ (union hZF (union hZF τ)) := by
  have hp := (rel_iff_mem_orderedPair hZF τ ρ p).mp hρp
  apply (mem_union hZF ρ (union hZF τ)).mpr
  refine ⟨singleton hZF ρ, ?_, (mem_singleton hZF ρ ρ).mpr rfl⟩
  apply (mem_union hZF (singleton hZF ρ) τ).mpr
  exact ⟨orderedPair hZF ρ p, hp,
    (mem_orderedPair hZF (singleton hZF ρ) ρ p).mpr (Or.inl rfl)⟩

/-- The hereditary one-step criterion is an equivalence proved from ZF.
Its reverse implication constructs an actual common closed name family. -/
theorem name_iff_children (hZF : ZFModel E) (P τ : M) :
    IsName E P τ ↔ ∀ z : M, E z τ →
      ∃ ρ : M, IsName E P ρ ∧ ∃ p : M, E p P ∧ IsOrderedPair E z ρ p := by
  constructor
  · rintro ⟨D, hτD, hD⟩ z hz
    obtain ⟨ρ, hρD, p, hpP, hpair⟩ := hD τ hτD z hz
    exact ⟨ρ, ⟨D, hρD, hD⟩, p, hpP, hpair⟩
  · intro hτ
    let A := domain hZF τ (union hZF (union hZF τ))
    have hdom : IsDomain E A τ :=
      isDomain_domain_of_bound hZF τ _ (fun _ _ h => rel_first_mem_doubleUnion hZF h)
    apply name_of_relation_to_names hZF (A := A)
    · intro ρ hρ
      obtain ⟨p, z, hpair, hz⟩ := (hdom ρ).mp hρ
      obtain ⟨σ, hσ, q, _, hpair'⟩ := hτ z hz
      have heq : orderedPair hZF ρ p = orderedPair hZF σ q :=
        ((isOrderedPair_iff hZF z ρ p).mp hpair).symm.trans
          ((isOrderedPair_iff hZF z σ q).mp hpair')
      exact ((orderedPair_eq_iff hZF ρ p σ q).mp heq).1.symm ▸ hσ
    · intro z hz
      obtain ⟨ρ, _, p, hp, hpair⟩ := hτ z hz
      exact ⟨ρ, (hdom ρ).mpr ⟨p, z, hpair, hz⟩, p, hp, hpair⟩

/-- Every represented subset of a name is a name. -/
theorem name_subset (hZF : ZFModel E) {P σ τ : M}
    (hτ : IsName E P τ) (hστ : Subset E σ τ) : IsName E P σ := by
  obtain ⟨D, hτD, hD⟩ := hτ
  apply name_of_relation hZF hD
  exact fun z hz => hD τ hτD z (hστ z hz)

theorem name_binaryUnion (hZF : ZFModel E) {P σ τ : M}
    (hσ : IsName E P σ) (hτ : IsName E P τ) :
    IsName E P (binaryUnion hZF σ τ) := by
  apply (name_iff_children hZF P _).mpr
  intro z hz
  rcases (mem_binaryUnion hZF z σ τ).mp hz with hz | hz
  · exact (name_iff_children hZF P σ).mp hσ z hz
  · exact (name_iff_children hZF P τ).mp hτ z hz

theorem name_union (hZF : ZFModel E) {P A : M}
    (hA : ∀ τ : M, E τ A → IsName E P τ) : IsName E P (union hZF A) := by
  apply (name_iff_children hZF P _).mpr
  intro z hz
  obtain ⟨τ, hτA, hzτ⟩ := (mem_union hZF z A).mp hz
  exact (name_iff_children hZF P τ).mp (hA τ hτA) z hzτ

theorem name_singleton_pair (hZF : ZFModel E) {P ρ p : M}
    (hρ : IsName E P ρ) (hp : E p P) :
    IsName E P (singleton hZF (orderedPair hZF ρ p)) := by
  apply (name_iff_children hZF P _).mpr
  intro z hz
  have heq := (mem_singleton hZF z _).mp hz
  exact ⟨ρ, hρ, p, hp, (isOrderedPair_iff hZF z ρ p).mpr heq⟩

theorem name_insert_pair (hZF : ZFModel E) {P τ ρ p : M}
    (hτ : IsName E P τ) (hρ : IsName E P ρ) (hp : E p P) :
    IsName E P (insert hZF (orderedPair hZF ρ p) τ) :=
  name_binaryUnion hZF (name_singleton_pair hZF hρ hp) hτ

/-- The full product of an actual family of names and the condition set
is itself an actual name. Any represented subset is therefore a name too. -/
theorem name_product (hZF : ZFModel E) {P A : M}
    (hA : ∀ ρ : M, E ρ A → IsName E P ρ) :
    IsName E P (product hZF A P) := by
  apply name_of_relation_to_names hZF hA
  exact (relation_iff_subset_product hZF _ A P).mpr (fun _ h => h)

theorem name_of_subset_product (hZF : ZFModel E) {P A τ : M}
    (hA : ∀ ρ : M, E ρ A → IsName E P ρ)
    (hτ : Subset E τ (product hZF A P)) : IsName E P τ :=
  name_subset hZF (name_product hZF hA) hτ

theorem nameClosure_child_subset (hZF : ZFModel E) {P τ ρ : M}
    (hτ : IsName E P τ) (hρ : E ρ (nameClosure hZF hτ)) :
    ∃ hρname : IsName E P ρ,
      Subset E (nameClosure hZF hρname) (nameClosure hZF hτ) := by
  have hC := isNameClosure_nameClosure hZF hτ
  let hρname : IsName E P ρ := ⟨nameClosure hZF hτ, hρ, hC.2.1⟩
  exact ⟨hρname, (isNameClosure_nameClosure hZF hρname).2.2 _ hρ hC.2.1⟩

/-- Names in an arbitrary represented bound form an actual separated set. -/
theorem exists_namesIn (hZF : ZFModel E) (P A : M) :
    ∃ N : M, ∀ τ : M, E τ N ↔ E τ A ∧ IsName E P τ := by
  obtain ⟨N, hN⟩ := hZF.separation 1 (nameAt 1 0) (fun _ : Fin 1 => P) A
  refine ⟨N, ?_⟩
  intro τ
  exact (hN τ).trans (and_congr_right (fun _ => realize_nameAt E 1 0 _))

noncomputable def namesIn (hZF : ZFModel E) (P A : M) : M :=
  Classical.choose (exists_namesIn hZF P A)

theorem mem_namesIn (hZF : ZFModel E) (P A τ : M) :
    E τ (namesIn hZF P A) ↔ E τ A ∧ IsName E P τ :=
  Classical.choose_spec (exists_namesIn hZF P A) τ

/-- A subtype retains the actual ground code of every name. -/
abbrev Name (E : M → M → Prop) (P : M) := {τ : M // IsName E P τ}

noncomputable def emptyName (hZF : ZFModel E) (P : M) : Name E P :=
  ⟨empty hZF, name_empty hZF P⟩

theorem nameCode_injective (P : M) :
    Function.Injective (fun τ : Name E P => τ.val) := Subtype.val_injective

theorem nameCode_range (P τ : M) :
    (∃ σ : Name E P, σ.val = τ) ↔ IsName E P τ := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact σ.property
  · intro hτ
    exact ⟨⟨τ, hτ⟩, rfl⟩

theorem name_empty_conditions_iff (hZF : ZFModel E) (τ : M) :
    IsName E (empty hZF) τ ↔ τ = empty hZF := by
  constructor
  · intro hτ
    apply empty_unique hZF
    intro z hz
    obtain ⟨_, _, p, hp, _⟩ := (name_iff_children hZF _ τ).mp hτ z hz
    exact mem_empty hZF p hp
  · rintro rfl
    exact name_empty hZF _

end Boffa.InternalSetNames
