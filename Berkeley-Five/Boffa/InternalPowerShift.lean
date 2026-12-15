import Boffa.ScottCardinals

namespace Boffa.ScottCardinals
open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalRelationOperations InternalWellOrdering InternalCardinals InternalCantorBernstein
  BackAndForth MembershipUltraproduct
universe u
variable {M : Type u} {E : M → M → Prop}

def pairEnv (x y : M) : Fin 2 → M := fun i => if i.val = 0 then x else y
def tripleEnv (x y z : M) : Fin 3 → M := extend x (pairEnv y z)

def imageTest : Formula 3 := .exists_ (.and (.member 0 2) (relAt 3 0 1))

theorem test_spec (s f y : M) :
    Realize E imageTest (extend y (pairEnv s f)) ↔ ∃ x, E x s ∧ Rel E f x y := by
  simp only [imageTest,realize_exists,realize_and,Realize,realize_relAt]
  rfl

def imageFormula : Formula 4 := .all (.iff (.member 0 2)
  (.and (.member 0 4) (.exists_ (.and (.member 0 2) (relAt 4 0 1)))))

theorem image_spec (s t f B : M) :
    Realize E imageFormula (extend s (extend t (pairEnv f B))) ↔
      ∀ y, E y t ↔ E y B ∧ ∃ x, E x s ∧ Rel E f x y := by
  simp only [imageFormula,realize_iff,realize_and,realize_exists,Realize,realize_relAt]
  rfl

/-- Both direct image under an injection and inverse image under a surjection
are instances of this relation-image construction. -/
theorem lift (hz : ZFModel E) {A B f : M}
    (h : ∀ x, E x A → ∃ y, E y B ∧ Rel E f x y ∧ ∀ z, Rel E f z y → z = x) :
    Injects E (power hz A) (power hz B) := by
  refine ⟨_,graph_injection hz imageFormula (pairEnv f B) _ _ ?_ ?_ ?_⟩
  · intro s t u _ _ _ ht hu
    exact hz.extensionality _ _ fun y => ((image_spec _ _ _ _).mp ht y).trans
      ((image_spec _ _ _ _).mp hu y).symm
  · intro s _
    obtain ⟨t,ht⟩ := hz.separation 2 imageTest (pairEnv s f) B
    refine ⟨t,(mem_power hz _ _).mpr (fun y hy => ((ht y).mp hy).1),(image_spec _ _ _ _).mpr ?_⟩
    intro y
    rw [ht,test_spec]
  · intro s t u hs ht _ hsu htu
    rw [mem_power hz] at hs ht
    rw [image_spec] at hsu htu
    apply hz.extensionality
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,hr,hu⟩ := h x (hs x hx)
      obtain ⟨_,z,hz',hr'⟩ := (htu y).mp ((hsu y).mpr ⟨hy,x,hx,hr⟩)
      exact hu z hr' ▸ hz'
    · intro hx
      obtain ⟨y,hy,hr,hu⟩ := h x (ht x hx)
      obtain ⟨_,z,hz',hr'⟩ := (hsu y).mp ((htu y).mpr ⟨hy,x,hx,hr⟩)
      exact hu z hr' ▸ hz'

theorem power_equip (hz : ZFModel E) {A B f g : M} (hf : IsInjection E f A B)
    (hg : IsFunction E g A B) (onto : ∀ y, E y B → ∃ x, Rel E g x y) :
    Equip E (power hz A) (power hz B) := by
  apply exists_bijection_of_mutual hz
  · apply lift hz (f := f)
    intro x hx
    obtain ⟨y,hy⟩ := hf.1.2 x hx
    exact ⟨y,(rel_typed hz hf.1.1.1 hy).2,hy,fun z h => hf.2 z x y h hy⟩
  · apply lift hz (f := inverse hz g A B)
    intro y hy
    obtain ⟨x,hx⟩ := onto y hy
    exact ⟨x,(rel_typed hz hg.1.1 hx).1,(rel_inverse hz hg.1.1 y x).mpr hx,
      fun z h => hg.1.2 x z y ((rel_inverse hz hg.1.1 z x).mp h) hx⟩

def ShiftModel (F : M → M → Prop) (j : MembershipIso F F) : Prop :=
  ∃ x c p, Scott F x c ∧ IsPowerset F x p ∧ Scott F p (j.toEquiv c)

def powerFormula : Formula 2 :=
  .all (.iff (.member 0 2) (.all (.implies (.member 0 1) (.member 0 2))))

theorem power_spec (a : Fin 2 → M) :
    Realize E powerFormula a ↔ IsPowerset E (a 0) (a 1) := by
  simp only [powerFormula,Realize,realize_iff]
  rfl

/-- A single countable elementary extension, with the prescribed finite map,
the two powersets, and the Scott cardinal moved by its automorphism. -/
theorem shift [Countable M] (hz : ZFModel E) {n : ℕ} (a b : Fin n → M)
    (ht : Same E a b) (φ : Formula (n+1)) {X Y f g : M}
    (hx : Realize E φ (extend X a))
    (hy : ∀ z, Realize E φ (extend z b) ↔ z = Y)
    (hf : IsInjection E f Y (power hz X))
    (hg : IsFunction E g Y (power hz X))
    (onto : ∀ y, E y (power hz X) → ∃ x, Rel E g x y) :
    ∃ (K : Type u) (_ : Countable K) (F : K → K → Prop) (i : M → K)
      (j : MembershipIso F F), ZFModel F ∧ Embeds E F i ∧
      (∀ k, j.toEquiv (i (a k)) = i (b k)) ∧ ShiftModel F j := by
  letI : Nonempty M := ⟨X⟩
  obtain ⟨K,hK,F,i,j,hi,hj⟩ := extension E a b ht
  have hz' := ZFSentences.transfer hi hz
  refine ⟨K,hK,F,i,j,hz',hi,hj,?_⟩
  have hxy : j.toEquiv (i X) = i Y := by
    have h := (hi.2 φ (extend X a)).mpr hx
    rw [map_extend] at h
    have hh := (realize_iso j φ _).mpr h
    rw [map_extend,show (fun k => j.toEquiv (i (a k))) = _ from funext hj] at hh
    have hu := (hi.2 φ.existsUnique b).mpr ((realize_existsUnique _ _).mpr
      ⟨Y,(hy Y).mpr rfl,fun z h' => (hy z).mp h'⟩)
    have hv := (hi.2 φ (extend Y b)).mpr ((hy Y).mpr rfl)
    rw [map_extend] at hv
    exact ((realize_existsUnique _ _).mp hu).unique hh hv
  have hp (z : M) : IsPowerset F (i z) (i (power hz z)) :=
    (power_spec _).mp ((hi.2 powerFormula (pairEnv z (power hz z))).mpr
      ((power_spec _).mpr (fun w => mem_power hz w z)))
  obtain ⟨c,hc⟩ := exists_scott hz (power hz X)
  have hs : Scott F (i (power hz X)) (i c) :=
    (scott_spec _).mp ((hi.2 scottFormula (pairEnv (power hz X) c)).mpr ((scott_spec _).mpr hc))
  refine ⟨_,_,_,hs,hp (power hz X),?_⟩
  have hs' : Scott F (j.toEquiv (i (power hz X))) (j.toEquiv (i c)) :=
    (scott_spec _).mp ((realize_iso j scottFormula (pairEnv (i (power hz X)) (i c))).mpr
      ((scott_spec _).mpr hs))
  have hjp : IsPowerset F (j.toEquiv (i X)) (j.toEquiv (i (power hz X))) :=
    (power_spec _).mp ((realize_iso j powerFormula (pairEnv (i X) (i (power hz X)))).mpr
      ((power_spec _).mpr (hp X)))
  rw [hxy] at hjp
  rw [(power_unique hz' hjp).trans (power_unique hz' (hp Y)).symm] at hs'
  obtain ⟨q,hq⟩ := power_equip hz hf hg onto
  exact congr hz' ⟨i q,(realize_bijectionFormula F _).mp
    ((hi.2 bijectionFormula (tripleEnv q (power hz Y) (power hz (power hz X)))).mpr
      ((realize_bijectionFormula E _).mpr hq))⟩ hs'

end Boffa.ScottCardinals
