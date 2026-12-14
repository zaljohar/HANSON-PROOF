import Boffa.InternalGraphNeighborhoods

/-! The neighborhood code is an actual injection in any ZF model whose
edge relation has the indicated internally quantified neighbors. -/
namespace Boffa.InternalNeighborhoodCode

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalInfiniteCardinals

universe u
variable {M : Type u} {E : M → M → Prop}

def Constant (E : M → M → Prop) (s n U x : M) : Prop :=
  IsFunction E s n U ∧ ∀ j y, Rel E s j y → y = x

def constantAt {k} (s n U x : Fin k) : Formula k :=
  (functionFormula.rename (ternaryVars s n U)).and
    (.all (.all ((relAt s.succ.succ 1 0).implies (Formula.equal 0 x.succ.succ))))

theorem realize_constantAt {k} (s n U x : Fin k) (e : Fin k → M) :
    Realize E (constantAt s n U x) e ↔ Constant E (e s) (e n) (e U) (e x) := by
  simp only [constantAt,Constant,realize_and,realize_rename,realize_functionFormula,
    Realize,realize_relAt]
  rfl

def Mark (E : M → M → Prop) (R U b s : M) : Prop :=
  ∃ i x y n, Rel E b i y ∧ Rel E R x y ∧ IsSuccessor E n i ∧ Constant E s n U x

def markAt {k} (R U b s : Fin k) : Formula k :=
  let R' := R.succ.succ.succ.succ
  let U' := U.succ.succ.succ.succ
  let b' := b.succ.succ.succ.succ
  let s' := s.succ.succ.succ.succ
  ((relAt b' 3 1).and ((relAt R' 2 1).and
    ((successorAt 0 3).and (constantAt s' 0 U' 2)))).exists_.exists_.exists_.exists_

theorem realize_markAt {k} (R U b s : Fin k) (e : Fin k → M) :
    Realize E (markAt R U b s) e ↔ Mark E (e R) (e U) (e b) (e s) := by
  simp only [markAt,Mark,realize_exists,realize_and,realize_relAt,realize_successorAt,realize_constantAt]
  rfl

theorem exists_constant (hz : ZFModel E) {U n x : M} (hx : E x U) :
    ∃ s, Constant E s n U x := by
  let phi : Formula 3 := Formula.equal 1 2
  let a : Fin 1 → M := fun _ => x
  let s := graph hz phi a n U
  have spec (i y : M) : Rel E s i y ↔ E i n ∧ E y U ∧ y = x :=
    rel_graph hz phi a n U i y
  refine ⟨s,graph_function hz phi a n U ?_ ?_,?_⟩
  · intro i y z hi hy hz' hy' hz''
    exact (show y = x from hy').trans (show z = x from hz'').symm
  · exact fun i hi => ⟨x,hx,rfl⟩
  · exact fun j y hy => ((spec j y).mp hy).2.2

theorem read_mark (hz : ZFModel E) {R U b s i x : M} (hi : E i (omega hz))
    (hs : Constant E s (succ hz i) U x) :
    Mark E R U b s ↔ ∃ y, Rel E b i y ∧ Rel E R x y := by
  constructor
  · rintro ⟨j,z,y,n,hb,hr,hn,hc⟩
    have dom {k : M} (h : IsFunction E s k U) : IsDomain E k s :=
      fun q => ⟨h.2 q, fun ⟨a,ha⟩ => (rel_typed hz h.1.1 ha).1⟩
    have eq := (domain_unique hz (dom hs.1) (dom hc.1)).trans
      ((isSuccessor_iff hz n j).mp hn)
    have ej := ordinal_succ_injective hz (natural_isOrdinal hz hi) eq
    obtain ⟨a,ha⟩ := hs.1.2 i ((mem_succ hz i i).mpr (Or.inr rfl))
    have ez := (hs.2 i a ha).symm.trans (hc.2 i a ha)
    exact ⟨y,ej.symm ▸ hb,ez.symm ▸ hr⟩
  · rintro ⟨y,hb,hr⟩
    exact ⟨i,x,y,succ hz i,hb,hr,(isSuccessor_iff hz _ _).mpr rfl,hs⟩

def Code (E : M → M → Prop) (R U X b Y : M) : Prop :=
  ∀ s, E s Y ↔ E s X ∧ Mark E R U b s

def codeFormula : Formula 5 :=
  .all ((Formula.member 0 2).iff ((Formula.member 0 5).and (markAt 3 4 1 0)))

theorem realize_codeFormula (e : Fin 5 → M) :
    Realize E codeFormula e ↔ Code E (e 2) (e 3) (e 4) (e 0) (e 1) := by
  simp only [codeFormula,Code,Realize,realize_iff,realize_and,realize_markAt]
  rfl

def Separates (E : M → M → Prop) (R U V : M) : Prop :=
  ∀ y z, E y V → E z V → ∃ x, E x U ∧ Rel E R x y ∧ (z ≠ y → ¬ Rel E R x z)

theorem code_injective (hz : ZFModel E) {R U V b c Y : M}
    (sep : Separates E R U V) (hb : IsFiniteSequence E b V) (hc : IsFiniteSequence E c V)
    (hY : Code E R U (finiteSequences hz U) b Y)
    (hY' : Code E R U (finiteSequences hz U) c Y) : b = c := by
  have rel_inclusion (b c : M) (hb : IsFiniteSequence E b V) (hc : IsFiniteSequence E c V)
      (h₁ : Code E R U (finiteSequences hz U) b Y)
      (h₂ : Code E R U (finiteSequences hz U) c Y) :
      ∀ i y, Rel E b i y → Rel E c i y := by
    obtain ⟨n,hn,hbn⟩ := (finiteSequence_iff hz _ _).mp hb
    obtain ⟨m,_,hcm⟩ := (finiteSequence_iff hz _ _).mp hc
    intro i y hiy
    have ⟨hin,hy⟩ := rel_typed hz hbn.1.1 hiy
    have hi := omega_transitive hz n hn i hin
    have find (x : M) (hx : E x U) (hxy : Rel E R x y) : ∃ z, Rel E c i z ∧ Rel E R x z := by
      obtain ⟨s,hs⟩ := exists_constant hz (n := succ hz i) hx
      have hseq := (mem_finiteSequences hz U s).mpr
        ((finiteSequence_iff hz s U).mpr ⟨succ hz i,succ_mem_omega hz hi,hs.1⟩)
      have hms := (read_mark hz hi hs).mpr ⟨y,hiy,hxy⟩
      exact (read_mark hz hi hs).mp ((h₂ s).mp ((h₁ s).mpr ⟨hseq,hms⟩)).2
    obtain ⟨x,hx,hxy,_⟩ := sep y y hy hy
    obtain ⟨z,hiz,_⟩ := find x hx hxy
    have hzV := (rel_typed hz hcm.1.1 hiz).2
    obtain ⟨x',hx',hxy',hdis⟩ := sep y z hy hzV
    obtain ⟨z',hiz',hxz'⟩ := find x' hx' hxy'
    have eq := hcm.1.2 i z' z hiz' hiz
    have ey : z = y := Classical.byContradiction (fun hne => hdis hne (eq ▸ hxz'))
    exact ey ▸ hiz
  obtain ⟨_,_,hb'⟩ := (finiteSequence_iff hz _ _).mp hb
  obtain ⟨_,_,hc'⟩ := (finiteSequence_iff hz _ _).mp hc
  exact graph_ext hz hb'.1.1 hc'.1.1 (fun i y =>
    ⟨rel_inclusion b c hb hc hY hY' i y,rel_inclusion c b hc hb hY' hY i y⟩)

theorem exists_neighborhood_injection (hz : ZFModel E) {R U V : M}
    (sep : Separates E R U V) :
    ∃ f, IsInjection E f (finiteSequences hz V) (power hz (finiteSequences hz U)) := by
  let X := finiteSequences hz U
  let Vstar := finiteSequences hz V
  let P := power hz X
  let params : Fin 3 → M := extend R (extend U (extend X Fin.elim0))
  let f := graph hz codeFormula params Vstar P
  have hr (b Y : M) : Rel E f b Y ↔ E b Vstar ∧ E Y P ∧ Code E R U X b Y := by
    rw [rel_graph hz,realize_codeFormula]
    rfl
  have hf := graph_function hz codeFormula params Vstar P (by
    intro b Y Z hb hY hZ h₁ h₂
    exact hz.extensionality Y Z (fun s =>
      (((realize_codeFormula _).mp h₁) s).trans (((realize_codeFormula _).mp h₂) s).symm)) (by
    intro b hb
    obtain ⟨Y,hY⟩ := hz.separation 3 (markAt 1 2 3 0)
      (extend R (extend U (extend b Fin.elim0))) X
    have hcode : Code E R U X b Y := by
      intro s
      exact (hY s).trans (and_congr_right (fun _ => realize_markAt 1 2 3 0 _))
    exact ⟨Y,(mem_power hz Y X).mpr (fun s h => ((hcode s).mp h).1),
      (realize_codeFormula _).mpr hcode⟩)
  refine ⟨f,hf,?_⟩
  intro b c Y hb hc
  obtain ⟨hb',_,h₁⟩ := (hr b Y).mp hb
  obtain ⟨hc',_,h₂⟩ := (hr c Y).mp hc
  exact code_injective hz sep ((mem_finiteSequences hz _ _).mp hb')
    ((mem_finiteSequences hz _ _).mp hc') h₁ h₂

end Boffa.InternalNeighborhoodCode
