import Boffa.BerkeleyTensor

/-!
# Internal finite tensor iteration

Index zero is the one-coordinate measure. Each successor adjoins a new
outermost coordinate. Both the carriers and the measures are recorded in
function graphs belonging to the ground model. Induction is on an explicit
first-order formula, so the result covers every internally finite length.
-/
namespace Berkeley.Tensor
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalFunctionUpdates InternalHistoryInvariant InternalFiniteSequences InternalOmega
  InternalOrdinals InternalFreeUltrafilter InternalCardinalProducts
  InternalRelationOperations InternalUltrafilterTrees InternalTreePureDecision
  InternalFormulaCodes

universe u
variable {M : Type u} {E : M → M → Prop} (hz : ZFModel E)

/-- The three slots hold the carrier, measure and power set of D. -/
private def goodFormula : Formula 3 :=
  .and (properAt 0 1) (.all (.implies (functionFormula.rename (ternaryVars 0 1 3))
    (.exists_ (.exists_ (.and (.member 1 5) (.and (.member 0 4)
      (.all (.implies (.member 0 1) (relAt 3 0 2)))))))))

private def Qualifies (E : M → M → Prop) (A U P : M) : Prop :=
  Proper E A (fun a => E a U) ∧ ∀ f, IsFunction E f A P →
    ∃ c a, E c P ∧ E a U ∧ ∀ x, E x a → Rel E f x c

private theorem good_spec (a : Fin 3 → M) :
    Realize E goodFormula a ↔ Qualifies E (a 0) (a 1) (a 2) := by
  simp only [goodFormula,Qualifies,realize_and,realize_properAt,Realize,realize_rename,
    realize_functionFormula,realize_exists,realize_relAt]
  rfl

/-- Context [product, U, V, W]. -/
private def nested : Formula 4 :=
  .all (.iff (.member 0 4) (.and (subsetAt 0 1)
    (.exists_ (.and (.member 0 3) (.all (.implies (.member 0 1)
      (.exists_ (.and (.member 0 6) (.all (.implies (.member 0 1) (relAt 4 2 0)))))))))))

private def fourVars {k} (a b c d : Fin k) : Fin 4 → Fin k :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

private def tensorAt {k} (A X Y U V W : Fin k) : Formula k :=
  .and (productAt Y A X) (nested.rename (fourVars Y U V W))

private theorem tensor_spec {k} (A X Y U V W : Fin k) (p : Fin k → M) :
    Realize E (tensorAt A X Y U V W) p ↔
      p Y = product hz (p A) (p X) ∧ IsTensor hz (p A) (p X) (p U) (p V) (p W) := by
  rw [tensorAt,realize_and,realize_productAt,isProduct_iff_eq hz,realize_rename]
  apply and_congr_right
  intro he
  simp only [nested,IsTensor,Realize,realize_iff,realize_and,realize_subsetAt,
    realize_exists,realize_relAt]
  change (∀ R, E R (p W) ↔ Subset E R (p Y) ∧ _) ↔ _
  rw [he]
  rfl

def Steps (hz : ZFModel E) (n F G A U : M) : Prop :=
  ∀ i, E i n → ∃ X V Y W, Rel E F i X ∧ Rel E G i V ∧
    Rel E F (succ hz i) Y ∧ Rel E G (succ hz i) W ∧
    Y = product hz A X ∧ IsTensor hz A X U V W

/-- Context after binders [W,Y,V,X,j,i,n,F,G,A,U]. -/
private def stepsFormula : Formula 5 :=
  .all (.implies (.member 0 1) (.exists_ (.and (successorAt 0 1)
    (.exists_ (.exists_ (.exists_ (.exists_
      (.and (relAt 7 5 3) (.and (relAt 8 5 2)
        (.and (relAt 7 4 1) (.and (relAt 8 4 0) (tensorAt 9 3 1 10 2 0 ))) )))))))))

private theorem steps_spec (a : Fin 5 → M) :
    Realize E stepsFormula a ↔ Steps hz (a 0) (a 1) (a 2) (a 3) (a 4) := by
  simp only [stepsFormula,Steps,Realize,realize_exists,realize_and,realize_successorAt,
    isSuccessor_iff hz,realize_relAt,tensor_spec hz]
  constructor
  · intro h i hi
    obtain ⟨j,hj,r⟩ := h i hi
    change j = succ hz i at hj
    subst j
    exact r
  · exact fun h i hi => ⟨succ hz i,rfl,h i hi⟩

def Iteration (hz : ZFModel E) (A U n X V : M) : Prop :=
  ∃ F G R S, IsFunction E F (succ hz n) R ∧ IsFunction E G (succ hz n) S ∧
    Rel E F (empty hz) A ∧ Rel E G (empty hz) U ∧ Steps hz n F G A U ∧ Rel E F n X ∧ Rel E G n V

/-- Context [S,R,G,F,V,X,j,n,A,U,0,P]. -/
private def iterBody : Formula 12 :=
  .and (functionFormula.rename (ternaryVars 3 6 1))
    (.and (functionFormula.rename (ternaryVars 2 6 0))
      (.and (relAt 3 10 8) (.and (relAt 2 10 9)
        (.and (stepsFormula.rename (Fin.cases 7 (fourVars 3 2 8 9)))
          (.and (relAt 3 7 5) (.and (relAt 2 7 4)
            (goodFormula.rename (ternaryVars 5 4 11))))))))

private def iterFormula : Formula 5 :=
  .exists_ (.and (successorAt 0 1)
    (.exists_ (.exists_ (.exists_ (.exists_ (.exists_ (.exists_ iterBody)))))))

private theorem iter_spec (n A U D : M) :
    Realize E iterFormula (extend n (extend A (extend U (params2 (empty hz) (power hz D))))) ↔
      ∃ X V, Iteration hz A U n X V ∧ Good hz D X V := by
  simp only [iterFormula,iterBody,realize_exists,realize_and,realize_successorAt,isSuccessor_iff hz,
    realize_rename,realize_functionFormula,realize_relAt,steps_spec hz,good_spec]
  constructor
  · rintro ⟨j,hj,X,V,F,G,R,S,hF,hG,hA,hU,hsteps,hX,hV,hgood⟩
    change j = succ hz n at hj
    subst j
    exact ⟨X,V,⟨F,G,R,S,hF,hG,hA,hU,hsteps,hX,hV⟩,hgood.1,hgood.2⟩
  · rintro ⟨X,V,⟨F,G,R,S,hF,hG,hA,hU,hsteps,hX,hV⟩,hgood⟩
    exact ⟨succ hz n,rfl,X,V,F,G,R,S,hF,hG,hA,hU,hsteps,hX,hV,hgood.proper,hgood.homogeneous⟩

private theorem append_value {n F R : M} (hF : IsFunction E F n R) (x : M) :
    IsFunction E (update hz F n x) (succ hz n) (insert hz x R) := by
  have hd := function_domain hz hF
  have hsub : Subset E n (succ hz n) := fun i hi => (mem_succ hz i n).mpr (Or.inl hi)
  have hsub' : Subset E R (insert hz x R) := fun i hi => (mem_insert hz i x R).mpr (Or.inr hi)
  exact ⟨partialFunction_update hz (partialFunction_mono hF.1 hsub hsub')
      ((mem_succ hz _ _).mpr (Or.inr rfl)) ((mem_insert hz _ _ _).mpr (Or.inl rfl))
      (fun h => not_mem_self hz n ((hd n).mpr h)),
    fun i hi => (isDomain_update hz hd n x i).mp hi⟩

private theorem empty_fn : IsFunction E (empty hz) (empty hz) (empty hz) := by
  refine ⟨⟨fun x h => (mem_empty hz x h).elim,?_⟩,fun x h => (mem_empty hz x h).elim⟩
  rintro x y z ⟨p,_,hp⟩
  exact (mem_empty hz _ hp).elim

private theorem initial (A U : M) : Iteration hz A U (empty hz) A U := by
  exact ⟨_,_,_,_,append_value hz (empty_fn hz) A,append_value hz (empty_fn hz) U,
    rel_update_at hz _ _ _,rel_update_at hz _ _ _,fun i h => (mem_empty hz i h).elim,
    rel_update_at hz _ _ _,rel_update_at hz _ _ _⟩

private theorem advance {A U n X V W : M} (h : Iteration hz A U n X V)
    (hw : IsTensor hz A X U V W) : Iteration hz A U (succ hz n) (product hz A X) W := by
  obtain ⟨F,G,R,S,hF,hG,hA,hU,hs,hX,hV⟩ := h
  let Y := product hz A X
  have lift {L i v j z : M} (h : Rel E L i v) : Rel E (update hz L j z) i v :=
    (rel_update hz _ _ _ _ _).mpr (Or.inl h)
  refine ⟨_,_,_,_,append_value hz hF Y,append_value hz hG W,
    lift hA,lift hU,?_,rel_update_at hz _ _ _,rel_update_at hz _ _ _⟩
  intro i hi
  rcases (mem_succ hz _ _).mp hi with h'|rfl
  · obtain ⟨x,v,y,w,hx,hv,hy,hw',hk⟩ := hs i h'
    exact ⟨x,v,y,w,lift hx,lift hv,lift hy,lift hw',hk⟩
  · exact ⟨X,V,Y,W,lift hX,lift hV,rel_update_at hz _ _ _,rel_update_at hz _ _ _,rfl,hw⟩

/-- The internally finite (n+1)-fold ordered tensor exists with its
full history and the closure properties used in the tree proof. -/
theorem iterate {A U D n : M} (hu : Good hz D A U) (hn : E n (omega hz)) :
    ∃ X V, Iteration hz A U n X V ∧ Good hz D X V := by
  apply (iter_spec hz n A U D).mp
  refine omega_induction hz iterFormula (extend A (extend U (params2 (empty hz) (power hz D))))
    ((iter_spec hz _ _ _ _).mpr ⟨A,U,initial hz A U,hu⟩) ?_ n hn
  intro i _ ih
  obtain ⟨X,V,h,hv⟩ := (iter_spec hz i A U D).mp ih
  obtain ⟨W,hw⟩ := exists_tensor hz A X U V
  exact (iter_spec hz _ _ _ _).mpr ⟨_,W,advance hz h hw,good_tensor hz hu hv hw⟩

/-- Lemma 6 in regular-open form for every nonempty internally finite
ordered block. The vectors are represented by nested ordered pairs. -/
theorem block_decision {κ U D C n : M}
    (hC : ∀ f, E f C ↔ IsFunction E f D (numeral hz 3))
    (hu : Derived E hz κ C U) (hD : Subset E (omega hz) D) (hn : E n (omega hz)) :
    ∃ X V, Iteration hz κ U n X V ∧ Good hz D X V ∧
      ∀ t T f B, IsTree E X V (finiteSequences hz X) t T → IsFunction E f D B →
        (∀ d r, E d D → Rel E f d r → RegularCode hz X V (finiteSequences hz X) r) →
        ∃ Q Y, IsTree E X V (finiteSequences hz X) t Q ∧ Subset E Q T ∧
          Decides hz X V (finiteSequences hz X) D f t Q Y := by
  obtain ⟨X,V,h,hv⟩ := iterate hz (good_seed hz hC hu) hn
  exact ⟨X,V,h,hv,fun _ _ _ _ ht hf hr => decide hz hv hD ht hf hr⟩

end Berkeley.Tensor
