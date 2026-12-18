import Boffa.BoffaConsistency

/-! Model expansion from a Scott shift. All quantifiers over sets range over M.
The only Separation calls below take pure MembershipLanguage formulas. -/
namespace ZFBridge
open Boffa Boffa.MembershipLanguage Boffa.InternalSets Boffa.InternalFunctions
  Boffa.InternalFunctionFormulas Boffa.InternalWellOrdering Boffa.ScottCardinals

universe u
variable {M : Type u} {E : M → M → Prop}

def Chain (E : M → M → Prop) (p q r : M) : Prop :=
  ∃ x y z, IsPair E p x y ∧ IsPair E q y z ∧ IsPair E r x z

def Meet (E F : M → M → Prop) (p : M) : Prop :=
  ∃ a b, IsPair E p a b ∧ ∃ u v, F a u ∧ F b v ∧ ∃ c, E c u ∧ E c v

/-- The seven clauses of the exposition, with pure ZF supplied separately. -/
def Clauses (E F : M → M → Prop) (S : M) : Prop :=
  (∀ x, (∃ y, F x y) ↔ E x S) ∧
  (∀ x y, F x y → Subset E y S) ∧
  (∀ a b c d, F a b → F c d → (a = c ↔ b = d)) ∧
  (∀ y, Subset E y S → ∃ x, F x y) ∧
  (∀ A, Subset E A S → ∃ B, ∀ y, E y B ↔ ∃ x z, E x A ∧ F x z ∧ E y z) ∧
  (∀ A B, Subset E A S → Subset E B S → ∃ C, ∀ c, E c C ↔
    ∃ a b p q r, E a A ∧ E b B ∧ F a p ∧ F b q ∧ F c r ∧ Chain E p q r) ∧
  (∃ I, ∀ x, E x I ↔ ∃ p, F x p ∧ Meet E F p)

def graph (j : MembershipIso E E) (f x y : M) := Rel E f (j.toEquiv x) y

def Images (E F : M → M → Prop) : Prop :=
  (∀ A, ∃ B, ∀ y, E y B ↔ ∃ x, E x A ∧ F x y) ∧
  (∀ B, ∃ A, ∀ x, E x A ↔ ∃ y, F x y ∧ E y B)

private def preTest : Formula 3 :=
  .exists_ (.and (relAt 3 1 0) (.member 0 2))

theorem images (hz : ZFModel E) (j : MembershipIso E E) {S P f : M}
    (hf : IsBijection E f (j.toEquiv S) P) : Images E (graph j f) := by
  constructor
  · intro A
    obtain ⟨B,hB⟩ := hz.separation 2 imageTest (pairEnv (j.toEquiv A) f) P
    refine ⟨B, fun y => (hB y).trans ?_⟩
    rw [test_spec]
    constructor
    · rintro ⟨_,u,hu,hr⟩
      obtain ⟨x,rfl⟩ := j.toEquiv.surjective u
      exact ⟨x,(j.map_mem x A).mp hu,hr⟩
    · rintro ⟨x,hx,hr⟩
      exact ⟨(rel_typed hz hf.1.1.1.1 hr).2,j.toEquiv x,(j.map_mem x A).mpr hx,hr⟩
  · intro B
    obtain ⟨D,hD⟩ := hz.separation 2 preTest (params2 B f) (j.toEquiv S)
    obtain ⟨A,rfl⟩ := j.toEquiv.surjective D
    refine ⟨A, fun x => (j.map_mem x A).symm.trans ((hD _).trans ?_)⟩
    simp only [preTest,realize_exists,realize_and,realize_relAt,Realize]
    change (E (j.toEquiv x) (j.toEquiv S) ∧ ∃ y, graph j f x y ∧ E y B) ↔ _
    exact ⟨And.right,fun h => ⟨by
      obtain ⟨y,hr,_⟩ := h
      exact (rel_typed hz hf.1.1.1.1 hr).1,h⟩⟩

def upair {n} (p a b : Fin n) : Formula n := pairFormula.rename (ternaryVars p a b)

theorem upair_spec {n} (p a b : Fin n) (v : Fin n → M) :
    Realize E (upair p a b) v ↔ IsPair E (v p) (v a) (v b) :=
  (realize_rename E pairFormula (ternaryVars p a b) v).trans
    (realize_pairFormula E (fun i => v (ternaryVars p a b i)))

-- Free slots r, A', B'. Bound slots z, y, x, q, p (innermost first).
private def compTest : Formula 3 :=
  .exists_ (.exists_ (.and (.member 1 3) (.and (.member 0 4)
    (.exists_ (.exists_ (.exists_ (.and (upair 4 2 1)
      (.and (upair 3 1 0) (upair 5 2 0)))))))))

theorem composition (hz : ZFModel E) {F : M → M → Prop} {S P : M}
    (hp : IsPowerset E S P) (cd : ∀ x y, F x y → Subset E y S)
    (im : Images E F) (A B : M) :
    ∃ C, ∀ c, E c C ↔
      ∃ a b p q r, E a A ∧ E b B ∧ F a p ∧ F b q ∧ F c r ∧ Chain E p q r := by
  obtain ⟨U,hU⟩ := im.1 A
  obtain ⟨V,hV⟩ := im.1 B
  obtain ⟨D,hD⟩ := hz.separation 2 compTest (params2 U V) P
  have spec (r : M) : E r D ↔ E r P ∧ ∃ p q, E p U ∧ E q V ∧ Chain E p q r := by
    rw [hD]
    simp only [compTest,realize_exists,realize_and,Realize,upair_spec,Chain]
    rfl
  obtain ⟨C,hC⟩ := im.2 D
  refine ⟨C,fun c => (hC c).trans ?_⟩
  constructor
  · rintro ⟨r,hr,hd⟩
    obtain ⟨_,p,q,hu,hv,h⟩ := (spec r).mp hd
    obtain ⟨a,ha,hp'⟩ := (hU p).mp hu
    obtain ⟨b,hb,hq⟩ := (hV q).mp hv
    exact ⟨a,b,p,q,r,ha,hb,hp',hq,hr,h⟩
  · rintro ⟨a,b,p,q,r,ha,hb,hp',hq,hr,h⟩
    exact ⟨r,hr,(spec r).mpr ⟨(hp r).mpr (cd c r hr),p,q,
      (hU p).mpr ⟨a,ha,hp'⟩,(hV q).mpr ⟨b,hb,hq⟩,h⟩⟩

-- Free slots p, f. Only the two inputs and the unordered pair are shifted.
private def meetTest : Formula 2 :=
  .exists_ (.exists_ (.and (upair 2 1 0)
    (.exists_ (.exists_ (.and (relAt 5 3 1) (.and (relAt 5 2 0)
      (.exists_ (.and (.member 0 2) (.member 0 1)))))))))

theorem meet_transport (j : MembershipIso E E) (f p : M) :
    Meet E (Rel E f) (j.toEquiv p) ↔ Meet E (graph j f) p := by
  have pp (a b : M) : IsPair E (j.toEquiv p) (j.toEquiv a) (j.toEquiv b) ↔
      IsPair E p a b := by
    have t := realize_iso j pairFormula (extend p (params2 a b))
    rw [realize_pairFormula,realize_pairFormula] at t
    exact t
  constructor
  · rintro ⟨u,v,h,k⟩
    obtain ⟨a,rfl⟩ := j.toEquiv.surjective u
    obtain ⟨b,rfl⟩ := j.toEquiv.surjective v
    exact ⟨a,b,(pp a b).mp h,k⟩
  · rintro ⟨a,b,h,k⟩
    exact ⟨j.toEquiv a,j.toEquiv b,(pp a b).mpr h,k⟩

theorem intersection (hz : ZFModel E) (j : MembershipIso E E) {S P f : M}
    (hp : IsPowerset E S P) (cd : ∀ x y, graph j f x y → Subset E y S)
    (im : Images E (graph j f)) :
    ∃ I, ∀ x, E x I ↔ ∃ p, graph j f x p ∧ Meet E (graph j f) p := by
  obtain ⟨R,hR⟩ := hz.separation 1 meetTest (fun _ => f) (j.toEquiv P)
  obtain ⟨D,rfl⟩ := j.toEquiv.surjective R
  have spec (p : M) : E p D ↔ E p P ∧ Meet E (graph j f) p := by
    rw [← j.map_mem p D,hR,j.map_mem,← meet_transport]
    simp only [meetTest,realize_exists,realize_and,Realize,upair_spec,realize_relAt,Meet]
    rfl
  obtain ⟨I,hI⟩ := im.2 D
  refine ⟨I,fun x => (hI x).trans ?_⟩
  exact ⟨fun ⟨p,h,k⟩ => ⟨p,h,((spec p).mp k).2⟩,
    fun ⟨p,h,k⟩ => ⟨p,h,(spec p).mpr ⟨(hp p).mpr (cd x p h),k⟩⟩⟩

theorem from_bijection (hz : ZFModel E) (j : MembershipIso E E) {S P f : M}
    (hp : IsPowerset E S P) (hf : IsBijection E f (j.toEquiv S) P) :
    Clauses E (graph j f) S := by
  have im := images hz j hf
  have cd (x y : M) (h : graph j f x y) : Subset E y S :=
    (hp y).mp (rel_typed hz hf.1.1.1.1 h).2
  refine ⟨?_,cd,?_,?_,?_,fun A B _ _ => composition hz hp cd im A B,
    intersection hz j hp cd im⟩
  · intro x
    exact ⟨fun ⟨_,h⟩ => (j.map_mem x S).mp (rel_typed hz hf.1.1.1.1 h).1,
      fun h => hf.1.1.2 _ ((j.map_mem x S).mpr h)⟩
  · intro a b c d hab hcd
    constructor
    · rintro rfl
      exact hf.1.1.1.2 _ _ _ hab hcd
    · rintro rfl
      exact j.toEquiv.injective (hf.1.2 _ _ _ hab hcd)
  · intro y hy
    obtain ⟨u,hu⟩ := hf.2 y ((hp y).mpr hy)
    obtain ⟨x,rfl⟩ := j.toEquiv.surjective u
    exact ⟨x,hu⟩
  · intro A _
    obtain ⟨D,hD⟩ := im.1 A
    obtain ⟨B,hB⟩ := hz.union D
    refine ⟨B,fun y => (hB y).trans ?_⟩
    constructor
    · rintro ⟨z,hz',hy⟩
      obtain ⟨x,hx,h⟩ := (hD z).mp hz'
      exact ⟨x,z,hx,h,hy⟩
    · rintro ⟨x,z,hx,h,hy⟩
      exact ⟨z,(hD z).mpr ⟨x,hx,h⟩,hy⟩

/-- The Scott argument uses the same transport as BoffaDiagonal. -/
theorem expansion (hz : ZFModel E) (j : MembershipIso E E) (hs : ShiftModel E j) :
    ∃ (S : M) (F : M → M → Prop), Clauses E F S ∧ Images E F := by
  obtain ⟨S,k,P,hk,hp,hjk⟩ := hs
  have t := realize_iso j scottFormula (params2 S k)
  have he : (fun i => j.toEquiv (params2 S k i)) =
      params2 (j.toEquiv S) (j.toEquiv k) := by
    funext i
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun z => z.elim0) i) i
  rw [he] at t
  have hj : Scott E (j.toEquiv S) (j.toEquiv k) :=
    (scott_spec _).mp (t.mpr ((scott_spec _).mpr hk))
  obtain ⟨f,hf⟩ := equip_of_same_scott hz hj hjk
  exact ⟨S,graph j f,from_bijection hz j hp hf,images hz j hf⟩

/-- Why the scheme restriction matters, using the clauses alone. -/
theorem no_diagonal {F : M → M → Prop} {S : M} (h : Clauses E F S) :
    ¬ ∃ d, ∀ x, E x d ↔ E x S ∧ ∃ y, F x y ∧ ¬ E x y := by
  rintro ⟨d,hd⟩
  have sub : Subset E d S := fun x hx => ((hd x).mp hx).1
  obtain ⟨a,ha⟩ := h.2.2.2.1 d sub
  have mem := (h.1 a).mp ⟨d,ha⟩
  have hn : ¬ E a d := by
    intro had
    obtain ⟨_,y,hy,hny⟩ := (hd a).mp had
    have he := (h.2.2.1 a d a y ha hy).mp rfl
    exact hny (he ▸ had)
  exact hn ((hd a).mpr ⟨mem,d,ha,hn⟩)

end ZFBridge
