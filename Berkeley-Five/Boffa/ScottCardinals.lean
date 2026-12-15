import Boffa.InternalSetRanks
import Boffa.InternalCantorBernstein
import Boffa.InternalFamilyClosure
import Boffa.InternalOrdinalUnions
import Boffa.ZFSentences

namespace Boffa.ScottCardinals
open MembershipLanguage InternalSets InternalWellOrdering InternalSetRanks InternalOrdinals
  InternalCumulativeHierarchy InternalCantorBernstein InternalFamilyClosure
  InternalRelationOperations InternalFunctionFormulas
universe u
variable {M : Type u} {E : M → M → Prop}

def Equip (E : M → M → Prop) (x y : M) : Prop := ∃ f, IsBijection E f x y

def equipAt {n} (x y : Fin n) : Formula n := .exists_ (bijectionAt 0 x.succ y.succ)

@[simp] theorem equip_spec {n} (x y : Fin n) (a : Fin n → M) :
    Realize E (equipAt x y) a ↔ Equip E (a x) (a y) := by
  simp only [equipAt,realize_exists,realize_bijectionAt,extend,Fin.cases_succ]
  rfl

theorem refl (hz : ZFModel E) (x : M) : Equip E x x :=
  exists_bijection_of_mutual hz (exists_identity_injection hz x) (exists_identity_injection hz x)

theorem symm (hz : ZFModel E) {x y : M} (h : Equip E x y) : Equip E y x := by
  obtain ⟨f,hf⟩ := h
  exact ⟨_,inverse_bijection hz hf⟩

theorem trans (hz : ZFModel E) {x y z : M} (h : Equip E x y) (k : Equip E y z) :
    Equip E x z := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact exists_bijection_of_mutual hz ⟨_,injection_compose hz hf.1 hg.1⟩
    ⟨_,injection_compose hz (inverse_bijection hz hg).1 (inverse_bijection hz hf).1⟩

def HasRank (E : M → M → Prop) (x α : M) : Prop := ∃ y, Equip E x y ∧ IsRank E y α

def hasAt {n} (x α : Fin n) : Formula n := .exists_ (.and (equipAt x.succ 0) (rankAt 0 α.succ))

@[simp] theorem has_spec {n} (x α : Fin n) (a : Fin n → M) :
    Realize E (hasAt x α) a ↔ HasRank E (a x) (a α) := by
  simp only [hasAt,realize_exists,realize_and,equip_spec,realize_rankAt,extend,Fin.cases_succ]
  rfl

def Scott (E : M → M → Prop) (x c : M) : Prop :=
  ∃ α, HasRank E x α ∧ (∀ β, E β α → ¬ HasRank E x β) ∧
    ∀ y, E y c ↔ Equip E x y ∧ IsRank E y α

def scottFormula : Formula 2 := .exists_ (.and (hasAt 1 0)
  (.and (.all (.implies (.member 0 1) (.neg (hasAt 2 0))))
    (.all (.iff (.member 0 3) (.and (equipAt 2 0) (rankAt 0 1))))))

theorem scott_spec (a : Fin 2 → M) :
    Realize E scottFormula a ↔ Scott E (a 0) (a 1) := by
  simp only [scottFormula,realize_exists,realize_and,has_spec,Realize,realize_neg,
    realize_iff,equip_spec,realize_rankAt]
  rfl

theorem exists_scott (hz : ZFModel E) (x : M) : ∃ c, Scott E x c := by
  let a := rank hz x
  obtain ⟨S,hS⟩ := hz.separation 1 (hasAt 1 0) (fun _ => x) (succ hz a)
  have hs : ∀ β, E β S ↔ E β (succ hz a) ∧ HasRank E x β := by
    intro β
    rw [hS,has_spec]
    rfl
  have ha : E a S := (hs a).mpr ⟨(mem_succ hz _ _).mpr (.inr rfl),x,refl hz x,isRank_rank hz x⟩
  obtain ⟨α,hα,hm⟩ := hz.foundation S ⟨a,ha⟩
  obtain ⟨h1,h2⟩ := (hs α).mp hα
  have ho := isOrdinal_succ hz (rank_isOrdinal hz x)
  have ht := isOrdinal_of_mem ho h1
  let V := level hz α ht
  obtain ⟨c,hc⟩ := hz.separation 2 (.and (equipAt 1 0) (rankAt 0 2))
    (fun i => if i.val = 0 then x else α) (power hz V)
  refine ⟨c,α,h2,fun β hb hh => hm β hb ((hs β).mpr ⟨ho.1 _ h1 _ hb,hh⟩),?_⟩
  intro y
  rw [hc,realize_and,equip_spec,realize_rankAt]
  change (E y (power hz V) ∧ Equip E x y ∧ IsRank E y α) ↔ _
  refine ⟨And.right,fun hy => ⟨(mem_power hz _ _).mpr ?_,hy⟩⟩
  obtain ⟨W,hw,hsub⟩ := isRank_covered hz hy.2
  rw [level_unique hz hw (isLevel_level hz α ht)] at hsub
  exact hsub

theorem congr (hz : ZFModel E) {x y c : M} (h : Equip E x y) (hc : Scott E x c) :
    Scott E y c := by
  have he (z : M) : Equip E x z ↔ Equip E y z :=
    ⟨trans hz (symm hz h),trans hz h⟩
  unfold Scott HasRank at *
  simp only [he] at hc
  exact hc

theorem equip_of_same_scott (hz : ZFModel E) {x y c : M}
    (hx : Scott E x c) (hy : Scott E y c) : Equip E x y := by
  obtain ⟨α, ⟨z, hxz, hzα⟩, _, hxc⟩ := hx
  obtain ⟨_, _, _, hyc⟩ := hy
  have hzc := (hxc z).mpr ⟨hxz, hzα⟩
  exact trans hz hxz (symm hz ((hyc z).mp hzc).1)

theorem unique (hz : ZFModel E) {x c d : M} (hc : Scott E x c) (hd : Scott E x d) :
    c = d := by
  obtain ⟨α,ha,hma,ha'⟩ := hc
  obtain ⟨β,hb,hmb,hb'⟩ := hd
  have ord : ∀ z, HasRank E x z → IsOrdinal E z := by
    rintro z ⟨_,_,hr⟩
    exact isRank_isOrdinal hz hr
  rcases ordinal_trichotomy hz (ord _ ha) (ord _ hb) with h|h|h
  · exact (hmb α h ha).elim
  · subst β
    exact hz.extensionality _ _ fun z => (ha' z).trans (hb' z).symm
  · exact (hma β h hb).elim

end Boffa.ScottCardinals
