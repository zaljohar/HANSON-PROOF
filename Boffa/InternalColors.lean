import Boffa.InternalSequenceOrder
import Boffa.InternalColorBounds
import Boffa.InternalFormulaCodes

namespace Boffa.InternalColors

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOmega InternalOmegaSquared InternalOrderTypes InternalCardinalProducts
  InternalOrdinals InternalRankReservoir InternalCumulativeHierarchy
  InternalColorBounds SequenceCompactness InternalFormulaCodes

universe u
variable {M : Type u} {E : M → M → Prop}

def cutFormula : Formula 4 :=
  ((successorAt 2 4).and ((successorAt 1 2).and
    ((orderedPairAt 0 1 6).and (relAt 5 0 3)))).exists_.exists_.exists_

theorem cut_spec (hz : ZFModel E) (f n α : M) :
    Realize E cutFormula (extend α (extend n (extend f (extend (empty hz) Fin.elim0)))) ↔
      BlockCut E hz f n α := by
  simp only [cutFormula,realize_exists,realize_and,realize_successorAt,realize_orderedPairAt,
    realize_relAt,isSuccessor_iff hz,isOrderedPair_iff hz]
  change (∃ i j z, i = succ hz n ∧ j = succ hz i ∧ z = orderedPair hz j (empty hz) ∧
    Rel E f z α) ↔ _
  constructor
  · rintro ⟨i,j,z,rfl,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨_,_,_,rfl,rfl,rfl,h⟩

def Color (E : M → M → Prop) (hz : ZFModel E) (f z : M) : Prop :=
  ∃ s d n α V, IsOrderedPair E z s d ∧ IsFunction E s (omega hz) (omega hz) ∧
    Increasing E s ∧ Rel E s (empty hz) n ∧ BlockCut E hz f n α ∧ IsLevel E α V ∧ E d V

def colorFormula : Formula 4 :=
  let levelData : Formula 9 := (levelAt 1 0).and (.member 3 0)
  let boundData := (cutFormula.rename (fourVars 1 2 6 8)).and levelData
  let indexData := (inc.rename (unaryVars 4)).and ((relAt 4 8 2).and boundData)
  let body := (orderedPairAt 5 4 3).and ((functionFormula.rename (ternaryVars 4 7 7)).and indexData)
  body.exists_.exists_.exists_.exists_.exists_

theorem color_spec (hz : ZFModel E) (f z : M) :
    Realize E colorFormula (extend z (extend f (extend (omega hz) (extend (empty hz) Fin.elim0)))) ↔
      Color E hz f z := by
  simp only [colorFormula,realize_exists,realize_and,realize_orderedPairAt,realize_rename,
    realize_functionFormula,inc_spec,realize_relAt,realize_levelAt,Realize,Color]
  have h (V α n d s : M) :
      (fun i => extend V (extend α (extend n (extend d (extend s (extend z
        (extend f (extend (omega hz) (extend (empty hz) Fin.elim0)))))))) (fourVars 1 2 6 8 i)) =
        extend α (extend n (extend f (extend (empty hz) Fin.elim0))) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    exact Fin.cases rfl (fun i => Fin.elim0 i) l
  simp only [h,cut_spec hz]
  rfl

noncomputable def colors (hz : ZFModel E) (f : M) : M :=
  Classical.choose (hz.separation 3 colorFormula
    (extend f (extend (omega hz) (extend (empty hz) Fin.elim0))) (reservoir hz))

theorem mem_colors (hz : ZFModel E) {f : M}
    (hf : IsOrderIso E f (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz)) (omegaSquared hz))
    (z : M) : E z (colors hz f) ↔ Color E hz f z := by
  have h := Classical.choose_spec (hz.separation 3 colorFormula
    (extend f (extend (omega hz) (extend (empty hz) Fin.elim0))) (reservoir hz)) z
  rw [color_spec hz] at h
  change E z (colors hz f) ↔ E z (reservoir hz) ∧ Color E hz f z at h
  rw [h]
  refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
  obtain ⟨s,d,n,α,V,hpair,hs,_,_,hα,hV,hd⟩ := hc
  rw [(isOrderedPair_iff hz _ _ _).mp hpair]
  exact color_mem_reservoir hz hf hs hα hV hd

/-- The color set is unique, independently of the chosen witness for the
ordinal type. -/
theorem colors_unique (hz : ZFModel E) {f g : M}
    (hf : IsOrderIso E f (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz)) (omegaSquared hz))
    (hg : IsOrderIso E g (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz)) (omegaSquared hz)) :
    colors hz f = colors hz g := by
  rw [collapse_unique hz (lexOrder_wellOrder hz (omega_isOrdinal hz))
    (orderIso_collapse hz (omegaSquared_isOrdinal hz) hf)
    (orderIso_collapse hz (omegaSquared_isOrdinal hz) hg)]

/-- Parameter-free definition of the whole actual color set. -/
def colorSetFormula : Formula 1 :=
  let membership : Formula 7 := .all (.iff (.member 0 7) (colorFormula.rename (fourVars 0 6 1 2)))
  let order := (lexOrderFormula.rename (binaryVars 3 2)).and
    ((ordinalFormula.rename (unaryVars 4)).and ((orderIsoFormula.rename (fourVars 5 3 2 4)).and membership))
  let body := (omegaSetFormula.rename (unaryVars 0)).and ((emptyAt 1).and ((productAt 2 0 0).and order))
  body.exists_.exists_.exists_.exists_.exists_.exists_

theorem colorSet_spec (hz : ZFModel E) {f : M}
    (hf : IsOrderIso E f (lexOrder hz (omega hz)) (product hz (omega hz) (omega hz)) (omegaSquared hz))
    (C : M) : Realize E colorSetFormula (extend C Fin.elim0) ↔ C = colors hz f := by
  simp only [colorSetFormula,realize_exists,realize_and,realize_rename,realize_omegaSetFormula,
    realize_emptyAt,realize_productAt,realize_lexOrderFormula,realize_ordinalFormula,
    realize_orderIsoFormula,Realize,realize_iff]
  change (∃ g δ r P z w, IsOmegaSet E w ∧ InternalOmega.IsEmpty E z ∧ IsProduct E P w w ∧
    IsLexOrder E r P ∧ IsOrdinal E δ ∧ IsOrderIso E g r P δ ∧
    (∀ x, E x C ↔ Realize E colorFormula (fun i => extend x
      (extend w (extend z (extend P (extend r (extend δ (extend g (extend C Fin.elim0)))))))
        (fourVars 0 6 1 2 i)))) ↔ _
  have h (x g w z P r δ : M) :
      (fun i => extend x (extend w (extend z (extend P (extend r (extend δ (extend g (extend C Fin.elim0)))))))
        (fourVars 0 6 1 2 i)) = extend x (extend g (extend w (extend z Fin.elim0))) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    exact Fin.cases rfl (fun i => Fin.elim0 i) l
  simp only [h]
  constructor
  · rintro ⟨g,δ,r,P,z,w,hw,hz',hP,hr,hδ,hg,hC⟩
    have hw' := (omegaSet_iff_eq hz w).mp hw
    subst w
    have he : z = empty hz := hz.extensionality _ _ (fun x => iff_of_false (hz' x) (mem_empty hz x))
    subst z
    have eP := (isProduct_iff_eq hz P _ _).mp hP
    subst P
    have er := lexOrder_unique hz hr (isLexOrder_lexOrder hz (omega hz))
    subst r
    have eδ := (isOmegaSquared_iff_eq hz δ).mp ⟨hδ,g,hg⟩
    subst δ
    rw [← colors_unique hz hg hf]
    exact hz.extensionality _ _ (fun x => (hC x).trans ((color_spec hz g x).trans (mem_colors hz hg x).symm))
  · rintro rfl
    refine ⟨f,omegaSquared hz,lexOrder hz (omega hz),product hz (omega hz) (omega hz),
      empty hz,omega hz,(omegaSet_iff_eq hz _).mpr rfl,mem_empty hz,isProduct_product hz _ _,
      isLexOrder_lexOrder hz _,omegaSquared_isOrdinal hz,hf,?_⟩
    exact fun x => (mem_colors hz hf x).trans (color_spec hz f x).symm

theorem exists_unique_color_set (hz : ZFModel E) :
    ∃! C : M, Realize E colorSetFormula (extend C Fin.elim0) := by
  obtain ⟨_,f,hf⟩ := isOmegaSquared_omegaSquared hz
  exact ⟨colors hz f,(colorSet_spec hz hf _).mpr rfl,fun x hx => (colorSet_spec hz hf x).mp hx⟩

end Boffa.InternalColors
