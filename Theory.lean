import Bridge

/-! First-order presentation. Constant zero names S throughout the finite conjunction. The ZF schemata have arbitrary parameters. -/
namespace ZFBridge
open Boffa Boffa.RelationalLogic Boffa.BoffaTheory Boffa.InternalFunctionFormulas
open Boffa.MembershipLanguage (ZFModel Subset extend)
open Boffa.InternalSets (IsPair)

variable {M : Type*}

def sub {n} (x y : Fin n) : Formula Bool n :=
  pure false (subsetFormula.rename (binaryVars x y))

def duo {n} (p a b : Fin n) : Formula Bool n := pure false (upair p a b)

theorem sub_spec {n} (D : Bool → M → M → Prop) (c : ℕ → M) (v : Fin n → M)
    (x y : Fin n) : Realize D c (sub x y) v ↔ Subset (D false) (v x) (v y) := by
  rw [sub,pure_spec,MembershipLanguage.realize_rename,realize_subsetFormula]
  rfl

theorem duo_spec {n} (D : Bool → M → M → Prop) (c : ℕ → M) (v : Fin n → M)
    (p x y : Fin n) : Realize D c (duo p x y) v ↔ IsPair (D false) (v p) (v x) (v y) :=
  (pure_spec false c _ v).trans (upair_spec p x y v)

-- In every clause the outer free slot is S. Each binder pushes a new slot 0.
def domainAx : Formula Bool 1 :=
  .all (.iff (.ex (edge true 1 0)) (edge false 0 1))

def codomainAx : Formula Bool 1 :=
  .all (.all (.imp (edge true 1 0) (sub 0 2)))

def injectiveAx : Formula Bool 1 :=
  .all (.all (.all (.all (.imp (edge true 3 2) (.imp (edge true 1 0)
    (.iff (equal 3 1) (equal 2 0)))))))

def ontoAx : Formula Bool 1 :=
  .all (.imp (sub 0 1) (.ex (edge true 0 1)))

-- z, x, y, B, A, S
def unionAx : Formula Bool 1 :=
  .all (.imp (sub 0 1) (.ex (.all (.iff (edge false 0 1)
    (.ex (.ex (.and (edge false 1 4) (.and (edge true 1 0) (edge false 2 0)))))))))

-- r, q, p, b, a, c, C, B, A, S. Then z, y, x are pushed.
def composeAx : Formula Bool 1 :=
  .all (.all (.imp (sub 1 2) (.imp (sub 0 2) (.ex (.all (.iff (edge false 0 1)
    (.ex (.ex (.ex (.ex (.ex (
      .and (edge false 4 8) (.and (edge false 3 7)
      (.and (edge true 4 2) (.and (edge true 3 1) (.and (edge true 5 0)
      (.ex (.ex (.ex (.and (duo 5 2 1) (.and (duo 4 1 0) (duo 3 2 0))))))))
    ))))))))))))))

-- b, a, p, x, I, S. Then v, u are pushed, then the common member.
def intersectAx : Formula Bool 1 :=
  .ex (.all (.iff (edge false 0 1)
    (.ex (.and (edge true 1 0) (.ex (.ex (.and (duo 2 1 0)
      (.ex (.ex (.and (edge true 3 1) (.and (edge true 2 0)
        (.ex (.and (edge false 0 2) (edge false 0 1))))))))))))))

def bodyF : Formula Bool 1 :=
  .and domainAx (.and codomainAx (.and injectiveAx (.and ontoAx
    (.and unionAx (.and composeAx intersectAx)))))

set_option maxHeartbeats 2000000 in
theorem body_spec (D : Bool → M → M → Prop) (c : ℕ → M) (S : M) :
    Realize D c bodyF (extend S Fin.elim0) ↔ Clauses (D false) (D true) S := by
  simp only [bodyF,domainAx,codomainAx,injectiveAx,ontoAx,unionAx,composeAx,
    intersectAx,realize_ex,realize_and,realize_iff,sub_spec,duo_spec,edge,equal,
    Realize,termValue,Clauses,Chain,Meet]
  rfl

def axiomsF : Sentence Bool := inst bodyF (.inl 0)

theorem axioms_spec (D : Bool → M → M → Prop) (c : ℕ → M) :
    Holds D c axiomsF ↔ Clauses (D false) (D true) (c 0) := by
  rw [Holds,axiomsF,realize_inst]
  exact body_spec D c (c 0)

theorem forget_name (D : Bool → M → M → Prop) (c : ℕ → M) :
    Holds D c bodyF.ex ↔ ∃ d : ℕ → M, Holds D d axiomsF := by
  rw [Holds,realize_ex]
  constructor
  · rintro ⟨S,h⟩
    exact ⟨fun _ => S,(axioms_spec D _).mpr ((body_spec D c S).mp h)⟩
  · rintro ⟨d,h⟩
    exact ⟨d 0,(body_spec D c _).mpr ((axioms_spec D d).mp h)⟩

def theoryF : Theory Bool := zf false ∪ {axiomsF}
def ConZFF : Prop := Consistent theoryF

theorem modelsF (D : Bool → M → M → Prop) (c : ℕ → M) :
    (∀ p ∈ theoryF, Holds D c p) ↔
      ZFModel (D false) ∧ Clauses (D false) (D true) (c 0) := by
  constructor
  · intro h
    exact ⟨(zf_spec D c).mp (fun p hp => h p (Or.inl hp)),
      (axioms_spec D c).mp (h _ (Or.inr rfl))⟩
  · rintro ⟨z,a⟩ p (hp|hp)
    · exact (zf_spec D c).mpr z p hp
    · cases hp
      exact (axioms_spec D c).mpr a

def interp (E F : M → M → Prop) : Bool → M → M → Prop
  | false => E
  | true => F

theorem same_carrier (D : Bool → M → M → Prop) (c : ℕ → M)
    (h : ∀ p ∈ BoffaTheory.theory, Holds D c p) :
    ∃ F S, ∀ p ∈ theoryF, Holds (interp (D false) F) (fun _ => S) p := by
  obtain ⟨z,j,_,hs⟩ := (BoffaTheory.models D c).mp h
  obtain ⟨S,F,hF,_⟩ := expansion z j hs
  exact ⟨F,S,(modelsF _ _).mpr ⟨z,hF⟩⟩

theorem conZFF_of_conBoffa (h : ConBoffa) : ConZFF := by
  obtain ⟨M,_,D,c,hD⟩ := countable_model theory_constant_free h
  obtain ⟨F,S,hF⟩ := same_carrier D c hD
  exact consistent_of_model _ _ hF

theorem conZF_of_conZFF (h : ConZFF) : ConZF := by
  intro contra
  apply h
  apply (contra.map (fun _ => false)).mono
  rintro p ⟨q,⟨s,hs,rfl⟩,rfl⟩
  exact Or.inl ⟨s,hs,(map_pure (fun _ => false) () s).symm⟩

end ZFBridge
