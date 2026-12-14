import Boffa.InternalReflectionBounds
import Boffa.InternalOrdinalUnions
import Boffa.InternalRelationOperations

namespace Boffa.InternalReflection

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalOmega InternalUnboundedFunctions InternalRelationOperations
  InternalSatisfactionHierarchy InternalConstructibleClass InternalClassRelativization
  InternalTransfiniteRecursion InternalBoundedRecursion InternalFunctionRestrictions

universe u
variable {M : Type u} {E : M → M → Prop}

theorem least_ordinal (hz : ZFModel E) {n} (φ : Formula (n+1)) (v : Fin n → M)
    (h : ∃ β, IsOrdinal E β ∧ Realize E φ (extend β v)) :
    ∃! β, (IsOrdinal E β ∧ Realize E φ (extend β v)) ∧
      ∀ γ, E γ β → ¬ Realize E φ (extend γ v) := by
  obtain ⟨b,hb,hbφ⟩ := h
  have hor := isOrdinal_succ hz hb
  obtain ⟨δ,hd,_⟩ := definable_min hz (succ hz b) hor φ v
    ⟨b,(mem_succ hz _ _).mpr (Or.inr rfl),hbφ⟩
  have hδ := isOrdinal_of_mem hor hd.1
  refine ⟨δ,⟨⟨hδ,hd.2.1⟩,fun γ hγ hφ => hd.2.2 γ (hor.1 δ hd.1 _ hγ) hφ hγ⟩,?_⟩
  intro γ hγ
  rcases ordinal_trichotomy hz hδ hγ.1.1 with hlt|he|hgt
  · exact (hγ.2 δ hlt hd.2.1).elim
  · exact he.symm
  · exact (hd.2.2 γ (hor.1 δ hd.1 _ hgt) hγ.1.2 hgt).elim

def FromBound {n} (φ : Formula n) (A β δ W : M) : Prop :=
  ∀ V, IsLevel E A β V → E β δ ∧ ClosedThrough E φ A V W

def fromAt {n k} (φ : Formula n) (A β δ W : Fin k) : Formula k :=
  .all (.implies (levelAt β.succ 0 A.succ)
    ((Formula.member β.succ δ.succ).and
      ((closedFormula φ).rename (ternaryVars A.succ 0 W.succ))))

theorem from_spec {n k} (φ : Formula n) (A β δ W : Fin k) (v : Fin k → M) :
    Realize E (fromAt φ A β δ W) v ↔ FromBound (E := E) φ (v A) (v β) (v δ) (v W) := by
  simp only [fromAt,Realize,realize_and,realize_levelAt,realize_rename]
  have h (V : M) : (fun i => extend V v (ternaryVars A.succ 0 W.succ i)) =
      extend (v A) (extend V (extend (v W) Fin.elim0)) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    exact Fin.cases rfl (fun i => Fin.elim0 i) k
  change (∀ V, IsLevel E (v A) (v β) V → E (v β) (v δ) ∧
    Realize E (closedFormula φ) (fun i => extend V v (ternaryVars A.succ 0 W.succ i))) ↔ _
  simp only [h,realize_closed,FromBound]

def AboveHistory {n} (φ : Formula n) (A α g δ : M) : Prop :=
  ∃ W, IsLevel E A δ W ∧ FromBound (E := E) φ A α δ W ∧
    ∀ i β, Rel E g i β → FromBound (E := E) φ A β δ W

def nextFormula {n} (φ : Formula n) : Formula 4 :=
  ((levelAt 1 0 4).and ((fromAt φ 4 3 1 0).and
    (.all (.all (.implies (relAt 4 1 0) (fromAt φ 6 0 3 2)))))).exists_

theorem next_spec {n} (φ : Formula n) (δ g α A : M) :
    Realize E (nextFormula φ) (extend δ (extend g (extend α (extend A Fin.elim0)))) ↔
      AboveHistory (E := E) φ A α g δ := by
  simp only [nextFormula,realize_exists,realize_and,realize_levelAt,from_spec,Realize,realize_relAt]
  rfl

def nextMinimal {n} (φ : Formula n) : Formula 4 :=
  (nextFormula φ).and (.all (.implies (.member 0 1)
    ((nextFormula φ).rename (extend 0 (ternaryVars 2 3 4))).neg))

theorem nextMinimal_spec {n} (φ : Formula n) (δ g α A : M) :
    Realize E (nextMinimal φ) (extend δ (extend g (extend α (extend A Fin.elim0)))) ↔
      AboveHistory (E := E) φ A α g δ ∧
        ∀ γ, E γ δ → ¬ AboveHistory (E := E) φ A α g γ := by
  simp only [nextMinimal,realize_and,next_spec,Realize,realize_rename,realize_neg]
  refine and_congr_right (fun _ => forall_congr' (fun γ => imp_congr_right (fun _ => ?_)))
  have h : (fun i => extend γ (extend δ (extend g (extend α (extend A Fin.elim0))))
      (extend 0 (ternaryVars 2 3 4) i)) = extend γ (extend g (extend α (extend A Fin.elim0))) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    exact Fin.cases rfl (fun i => Fin.elim0 i) l
  rw [h,next_spec]

theorem exists_above_history (hz : ZFModel E) {n} (φ : Formula n) (A α i g : M)
    (hα : IsOrdinal E α) (hg : IsFunctionOn E g i) :
    ∃ δ, IsOrdinal E δ ∧ AboveHistory (E := E) φ A α g δ := by
  obtain ⟨D,hD⟩ := functionOn_bound hz hg
  let S := range hz g D
  obtain ⟨T,hT⟩ := hz.separation 0 ordinalFormula Fin.elim0 S
  have spec β : E β T ↔ E β S ∧ IsOrdinal E β := by rw [hT,realize_ordinalFormula]; rfl
  obtain ⟨γ,hγ,hgt⟩ := exists_ordinal_strict_bound hz
    (S := insert hz α T) (by
      intro β hβ
      rcases (mem_insert hz _ _ _).mp hβ with h|h
      · exact h ▸ hα
      · exact ((spec β).mp h).2)
  let V := level hz A γ hγ
  have hV : IsLevel E A γ V := isLevel_level hz A γ hγ
  obtain ⟨ζ,U,hU,hclosure⟩ := exists_closed_bound hz φ A V
  have hex : ∃ δ W, IsLevel E A δ W ∧ Subset E γ δ ∧ Subset E U W := by
    rcases ordinal_trichotomy hz hγ (isOrdinal_of_isLevel hU) with h|h|h
    · exact ⟨ζ,U,hU,(isOrdinal_of_isLevel hU).1 _ h,fun _ hx => hx⟩
    · exact ⟨ζ,U,hU,fun _ hx => h ▸ hx,fun _ hx => hx⟩
    · exact ⟨γ,V,hV,fun _ hx => hx,levels_subset_of_mem hz hU hV h⟩
  obtain ⟨δ,W,hW,hγδ,hUW⟩ := hex
  have hd := isOrdinal_of_isLevel hW
  refine ⟨δ,hd,W,hW,?_,?_⟩
  · intro X hX
    have hαγ := hgt α ((mem_insert hz _ _ _).mpr (Or.inl rfl))
    exact ⟨hγδ _ hαγ,closed_mono φ (levels_subset_of_mem hz hX hV hαγ) hUW hclosure⟩
  · intro k β hk X hX
    have hβγ := hgt β ((mem_insert hz _ _ _).mpr
      (Or.inr ((spec β).mpr ⟨rel_mem_range hz hD.1.1 hk,isOrdinal_of_isLevel hX⟩)))
    exact ⟨hγδ _ hβγ,closed_mono φ (levels_subset_of_mem hz hX hV hβγ) hUW hclosure⟩

def stepFormula {n} (φ : Formula n) : Formula 5 :=
  (nextMinimal φ).rename (extend 2 (ternaryVars 1 3 4))

theorem step_spec {n} (φ : Formula n) (A α i g δ : M) :
    Step E (stepFormula φ) (extend α (extend A Fin.elim0)) i g δ ↔
      AboveHistory (E := E) φ A α g δ ∧
        ∀ β, E β δ → ¬ AboveHistory (E := E) φ A α g β := by
  unfold Step stepFormula
  rw [realize_rename]
  have h : (fun j => extend i (extend g (extend δ (extend α (extend A Fin.elim0))))
      (extend 2 (ternaryVars 1 3 4) j)) = extend δ (extend g (extend α (extend A Fin.elim0))) := by
    funext j
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun l => ?_) k
    refine Fin.cases rfl (fun m => ?_) l
    exact Fin.cases rfl (fun i => Fin.elim0 i) m
  rw [h,nextMinimal_spec]

theorem step_total (hz : ZFModel E) {n} (φ : Formula n) (A α i g : M)
    (hα : IsOrdinal E α) (hg : IsFunctionOn E g i) :
    ∃! δ, Step E (stepFormula φ) (extend α (extend A Fin.elim0)) i g δ := by
  let v := extend g (extend α (extend A Fin.elim0))
  obtain ⟨δ,hδ,huniq⟩ := least_ordinal hz (nextFormula φ) v (by
    obtain ⟨β,hβ,h⟩ := exists_above_history hz φ A α i g hα hg
    exact ⟨β,hβ,(next_spec φ β g α A).mpr h⟩)
  refine ⟨δ,(step_spec φ A α i g δ).mpr
    ⟨(next_spec φ δ g α A).mp hδ.1.2,fun β hb h => hδ.2 β hb ((next_spec φ β g α A).mpr h)⟩,?_⟩
  intro β hb
  have h := (step_spec φ A α i g β).mp hb
  obtain ⟨W,hW,_,_⟩ := h.1
  exact huniq β ⟨⟨isOrdinal_of_isLevel hW,(next_spec φ β g α A).mpr h.1⟩,
    fun γ hγ hφ => h.2 γ hγ ((next_spec φ γ g α A).mp hφ)⟩

theorem closure_from_covers {n} (φ : Formula n) (A V : M)
    (cover : ∀ (k : ℕ) (b : Fin k → M), (∀ i, E (b i) V) →
      ∃ X, ClosedThrough E φ A X V ∧ ∀ i, E (b i) X) :
    ClosedThrough E φ A V V := by
  induction φ with
  | falsum | equal | member => trivial
  | implies p q hp hq =>
    exact ⟨hp (fun k b hb => by obtain ⟨X,hX,hb'⟩ := cover k b hb; exact ⟨X,hX.1,hb'⟩),
      hq (fun k b hb => by obtain ⟨X,hX,hb'⟩ := cover k b hb; exact ⟨X,hX.2,hb'⟩)⟩
  | all p hp =>
    refine ⟨fun b hb he => ?_,hp (fun k b hb => ?_)⟩
    · obtain ⟨X,hX,hb'⟩ := cover _ b hb
      exact hX.1 b hb' he
    · obtain ⟨X,hX,hb'⟩ := cover k b hb
      exact ⟨X,hX.2,hb'⟩

theorem finite_in_one_level (hz : ZFModel E) {A α δ : M}
    (hα : IsOrdinal E α) (hαδ : E α δ) {k} (b : Fin k → M)
    (h : ∀ i, ∃ β W, E β δ ∧ IsLevel E A β W ∧ E (b i) W) :
    ∃ β W, E β δ ∧ IsLevel E A β W ∧ ∀ i, E (b i) W := by
  induction k with
  | zero => exact ⟨α,_,hαδ,isLevel_level hz A α hα,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨β,X,hβ,hX,hx⟩ := h 0
    obtain ⟨γ,Y,hγ,hY,hy⟩ := ih (fun i => b i.succ) (fun i => h i.succ)
    rcases ordinal_trichotomy hz (isOrdinal_of_isLevel hX) (isOrdinal_of_isLevel hY) with hlt|he|hgt
    · exact ⟨γ,Y,hγ,hY,Fin.cases (levels_subset_of_mem hz hX hY hlt _ hx) hy⟩
    · subst γ
      have eq := level_unique hz hX hY
      exact ⟨β,Y,hβ,hY,Fin.cases (eq ▸ hx) hy⟩
    · exact ⟨β,X,hβ,hX,Fin.cases hx (fun i => levels_subset_of_mem hz hY hX hgt _ (hy i))⟩

/-- Reflect any one standard formula above any specified internal stage.
The entire closure sequence and its supremum are constructed inside the
ambient model, so the proof applies to an omega-nonstandard model. -/
theorem exists_reflecting_stage (hz : ZFModel E) {n} (φ : Formula n)
    (A α : M) (hα : IsOrdinal E α) :
    ∃ δ V, E α δ ∧ IsLevel E A δ V ∧ ClosedThrough E φ A V V := by
  let args := extend α (extend A Fin.elim0)
  obtain ⟨f,hf⟩ := exists_recursion hz (omega_isOrdinal hz) (stepFormula φ) args
    (fun i _ g hg => step_total hz φ A α i g hα hg)
  obtain ⟨B,hB⟩ := functionOn_bound hz hf.1
  let S := range hz f B
  have vals β := mem_range_typed hz hB.1.1 β
  have rangeSpec (i β : M) (h : Rel E f i β) :
      ∃ g W, IsRestriction E g f i ∧ IsLevel E A β W ∧
        FromBound (E := E) φ A α β W ∧ ∀ j γ, Rel E g j γ → FromBound (E := E) φ A γ β W := by
    obtain ⟨g,hg,hstep⟩ := hf.2 i (functionOn_typed hz hf.1 h) β h
    obtain ⟨W,hW,hαW,hgW⟩ := ((step_spec φ A α i g β).mp hstep).1
    exact ⟨g,W,hg,hW,hαW,hgW⟩
  have allOrd β (hβ : E β S) : IsOrdinal E β := by
    obtain ⟨i,_,hi⟩ := (vals β).mp hβ
    obtain ⟨_,W,_,hW,_,_⟩ := rangeSpec i β hi
    exact isOrdinal_of_isLevel hW
  let δ := union hz S
  have hδ : IsOrdinal E δ := isOrdinal_union hz allOrd
  have next (i β : M) (h : Rel E f i β) :
      ∃ γ W, Rel E f (succ hz i) γ ∧ IsLevel E A γ W ∧
        FromBound (E := E) φ A β γ W := by
    obtain ⟨γ,hγ⟩ := hf.1.2.2 (succ hz i) (succ_mem_omega hz (functionOn_typed hz hf.1 h))
    obtain ⟨g,W,hg,hW,_,hclose⟩ := rangeSpec _ _ hγ
    exact ⟨γ,W,hγ,hW,hclose i β ((rel_of_isRestriction hz hg _ _).mpr
      ⟨h,(mem_succ hz _ _).mpr (Or.inr rfl)⟩)⟩
  have below (i β : M) (h : Rel E f i β) : E β δ := by
    obtain ⟨γ,W,hγ,_,hBW⟩ := next i β h
    obtain ⟨_,X,_,hX,_,_⟩ := rangeSpec i β h
    exact (mem_union hz β S).mpr ⟨γ,rel_mem_range hz hB.1.1 hγ,(hBW X hX).1⟩
  have hαδ : E α δ := by
    obtain ⟨β,hβ⟩ := hf.1.2.2 _ (empty_mem_omega hz)
    obtain ⟨_,_,_,_,hαβ,_⟩ := rangeSpec _ _ hβ
    exact hδ.1 β (below _ _ hβ) α ((hαβ _ (isLevel_level hz A α hα)).1)
  have limit : InternalDefinabilityHierarchy.IsLimit E δ := by
    refine ⟨hδ,fun h => h α hαδ,?_⟩
    rintro ⟨x,hx⟩
    have hxδ := (hx x).mpr (Or.inr rfl)
    obtain ⟨β,hβS,hxβ⟩ := (mem_union hz x S).mp hxδ
    obtain ⟨i,_,hi⟩ := (vals β).mp hβS
    rcases (hx β).mp (below i β hi) with hβx|he
    · exact not_mem_self hz _ ((allOrd β hβS).1 x hxβ β hβx)
    · exact not_mem_self hz _ (he ▸ hxβ)
  let V := level hz A δ hδ
  have hV := isLevel_level hz A δ hδ
  use δ,V,hαδ,hV
  apply closure_from_covers
  intro k b hb
  have smaller i := (isLevel_limit_mem_iff hz limit hV (b i)).mp (hb i)
  obtain ⟨γ,X,hγ,hX,hbX⟩ := finite_in_one_level hz hα hαδ b
    (fun i => by
      obtain ⟨β,hβ,W,hW,hx⟩ := smaller i
      exact ⟨β,W,hβ,hW,hx⟩)
  obtain ⟨β,hβS,hγβ⟩ := (mem_union hz γ S).mp hγ
  obtain ⟨i,_,hi⟩ := (vals β).mp hβS
  obtain ⟨_,Y,_,hY,_,_⟩ := rangeSpec i β hi
  obtain ⟨ζ,W,hζ,hW,hBW⟩ := next i β hi
  have sub : Subset E W V := levels_subset_of_mem hz hW hV (below _ _ hζ)
  refine ⟨Y,closed_mono φ (fun _ hy => hy) sub (hBW Y hY).2,?_⟩
  exact fun j => levels_subset_of_mem hz hX hY hγβ _ (hbX j)

end Boffa.InternalReflection
