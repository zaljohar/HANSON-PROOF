import Boffa.InternalTypeTransfer
import Boffa.InternalTupleCollection

namespace Boffa.InternalGenericInvariance

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOrdinals InternalOmega InternalChoice InternalFormulaCodes
  InternalFullNameDecisions InternalRankReservoir InternalCardinalProducts
  InternalCheckNames InternalCopiedGraph InternalTripleForcing InternalBitNames
  InternalBinaryClosure InternalNameEvaluation InternalGenericVertices
  InternalSetNames GroundNameMap InternalTupleCollection InternalRelationOperations

universe u
variable {M : Type u} {E : M → M → Prop}

def familyFormula {k} (φ : Formula (k+2)) : Formula (k+3) :=
  .all (.iff (.member 0 1)
    (((orderedPairAt 3 2 1).and ((Formula.member 1 6).and ((Formula.member 0 5).and
      (φ.rename (Fin.cases 0 (Fin.cases 2
        (fun i => i.succ.succ.succ.succ.succ.succ.succ))))))).exists_.exists_.exists_))

theorem family_spec {k} (φ : Formula (k+2)) (z D P : M) (v : Fin k → M) :
    Realize E (familyFormula φ) (extend z (extend D (extend P v))) ↔
      ∀ a, E a z ↔ ∃ y q x, IsOrderedPair E a y q ∧ E q P ∧ E x D ∧
        Realize E φ (extend x (extend y v)) := by
  simp only [familyFormula,Realize,realize_iff,realize_exists,realize_and,realize_rename,realize_orderedPairAt]
  have h (x q y a : M) :
      (fun i => extend x (extend q (extend y (extend a (extend z (extend D (extend P v))))))
        (Fin.cases 0 (Fin.cases 2 (fun i => i.succ.succ.succ.succ.succ.succ.succ)) i)) =
        extend x (extend y v) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun k => rfl) j
  simp only [h]
  rfl

theorem family_eq (hz : ZFModel E) {P D : M} {τ : Domain E D → InternalSetNames.Name E P}
    (dτ : DefinableNames Subtype.val τ) (z : M) :
    Realize E (familyFormula dτ.graph) (extend z (extend D (extend P dτ.params))) ↔
      z = (familyName hz dτ).val := by
  rw [family_spec]
  have h (a : M) : E a (familyName hz dτ).val ↔
      ∃ y q x, IsOrderedPair E a y q ∧ E q P ∧ E x D ∧
        Realize E dτ.graph (extend x (extend y dτ.params)) := by
    change E a (product hz (nameImage hz dτ) P) ↔ _
    rw [mem_product hz]
    constructor
    · rintro ⟨y,hy,q,hq,rfl⟩
      obtain ⟨x,hx⟩ := (mem_nameImage hz dτ y).mp hy
      exact ⟨y,q,x.val,(isOrderedPair_iff hz _ _ _).mpr rfl,hq,x.property,(dτ.graph_iff x y).mpr hx.symm⟩
    · rintro ⟨y,q,x,ha,hq,hx,hφ⟩
      exact ⟨y,(mem_nameImage hz dτ y).mpr ⟨⟨x,hx⟩,((dτ.graph_iff ⟨x,hx⟩ y).mp hφ).symm⟩,
        q,hq,(isOrderedPair_iff hz _ _ _).mp ha⟩
  exact ⟨fun hz' => hz.extensionality _ _ (fun a => (hz' a).trans (h a).symm),
    fun eq => eq.symm ▸ h⟩

def familyAt {n k} (φ : Formula (k+2)) (z D P : Fin n) (v : Fin k → Fin n) : Formula n :=
  (familyFormula φ).rename (extend z (extend D (extend P v)))

theorem familyAt_eq (hz : ZFModel E) {P D : M} {τ : Domain E D → InternalSetNames.Name E P}
    (dτ : DefinableNames Subtype.val τ) {n} (z d p : Fin n) (v : Fin dτ.arity → Fin n)
    (a : Fin n → M) (hd : a d = D) (hp : a p = P)
    (hv : (fun i => a (v i)) = dτ.params) :
    Realize E (familyAt dτ.graph z d p v) a ↔ a z = (familyName hz dτ).val := by
  rw [familyAt,realize_rename,map_extend,map_extend,map_extend,hd,hp,hv]
  exact family_eq hz dτ _

def conditionSetAt {n} (p D two κ : Fin n) : Formula n :=
  .all (.iff (.member 0 p.succ) (smallPartialFunctionFormula.rename
    (fourVars 0 D.succ two.succ κ.succ)))

theorem conditionSet_spec {n} (p D two κ : Fin n) (v : Fin n → M) :
    Realize E (conditionSetAt p D two κ) v ↔
      ∀ q, E q (v p) ↔ IsSmallPartialFunction E q (v D) (v two) (v κ) := by
  simp only [conditionSetAt,Realize,realize_iff,realize_rename,realize_smallPartialFunctionFormula]
  rfl

def orderAt {n} (r P : Fin n) : Formula n :=
  (relationAt r P P).and (.all (.all ((relAt r.succ.succ 1 0).iff
    ((Formula.member 1 P.succ.succ).and ((Formula.member 0 P.succ.succ).and
      (subsetFormula.rename (binaryVars 0 1)))))))

theorem orderAt_spec (hz : ZFModel E) {n} (r P : Fin n) (v : Fin n → M) :
    Realize E (orderAt r P) v ↔ v r = InternalSetNameRepresentation.inclusionOrder hz (v P) := by
  simp only [orderAt,realize_and,realize_relationAt,Realize,realize_iff,realize_relAt,
    realize_rename,realize_subsetFormula]
  change (IsRelation E (v r) (v P) (v P) ∧
    (∀ q p, Rel E (v r) q p ↔ E q (v P) ∧ E p (v P) ∧ Subset E p q)) ↔ _
  constructor
  · rintro ⟨hr,h⟩
    exact graph_ext hz hr (graph_relation hz _ _ _ _) (fun q p =>
      (h q p).trans (InternalSetNameRepresentation.rel_inclusionOrder hz _ _ _).symm)
  · rintro h
    rw [h]
    exact ⟨graph_relation hz _ _ _ _,InternalSetNameRepresentation.rel_inclusionOrder hz _⟩

def vertexGraph : Formula 6 := vertexCodeAt 1 0 2 3 4 5

/-- Inputs are `[I,R,B,L,κ,one,two,κ×κ,I×(κ×κ)]` followed by the
eight forcing parameters. -/
def recipeBody (graphDefinition : Formula 4) : Formula 17 :=
  (graphDefinition.rename (fourVars 0 1 2 3)).and
  ((manuscriptKappaFormula.rename (unaryVars 4)).and ((numeralAt 1 5).and
    ((successorAt 6 5).and ((productAt 7 4 4).and ((productAt 8 0 7).and
    ((emptyAt 9).and ((conditionSetAt 10 8 6 4).and ((orderAt 11 10).and
    ((familyAt vertexGraph 12 0 10 (fourVars 4 10 9 5)).and
    ((familyAt (entryFormula vertexGraph) 13 0 10 (extend 9 (extend 10 (fourVars 4 10 9 5)))).and
    ((checkAt 1 14 9).and ((checkAt 2 15 9).and (checkAt 3 16 9)))))))))))))

def recipe (graphDefinition : Formula 4) : Formula 8 := existsInputs 9 (recipeBody graphDefinition)

def canonicalGraphEnv (I R B L : M) : Fin 4 → M :=
  extend I (extend R (extend B (extend L Fin.elim0)))

theorem recipe_spec (hz : ZFModel E) (hc : Choice E) (I R B L : M) (d : Formula 4)
    (hd : ∀ a, Realize E d a ↔ a = canonicalGraphEnv I R B L) (v : Fin 8 → M) :
    Realize E (recipe d) v ↔ v = testParameters hz hc I R B L := by
  let P := (InternalManuscriptDecisions.forcing hz hc I).carrier
  let K := kappa hz hc
  let t := empty hz
  let o := one hz
  let g := vertexDefinable hz hc I
  let d' := entryDefinable hz (empty_condition hz hc I) g
  have empty_eq (x : M) : InternalOmega.IsEmpty E x ↔ x = t := by
    constructor
    · exact fun h => hz.extensionality _ _ (fun y => iff_of_false (h y) (mem_empty hz y))
    · rintro rfl
      exact mem_empty hz
  have body (a : Fin 17 → M) : Realize E (recipeBody d) a ↔
      (fun i => a (fourVars 0 1 2 3 i)) = canonicalGraphEnv I R B L ∧
      a 4 = K ∧ a 5 = o ∧ a 6 = succ hz (a 5) ∧ a 7 = product hz (a 4) (a 4) ∧
      a 8 = product hz (a 0) (a 7) ∧ a 9 = t ∧
      (∀ q, E q (a 10) ↔ IsSmallPartialFunction E q (a 8) (a 6) (a 4)) ∧
      a 11 = InternalSetNameRepresentation.inclusionOrder hz (a 10) ∧
      Realize E (familyAt vertexGraph 12 0 10 (fourVars 4 10 9 5)) a ∧
      Realize E (familyAt (entryFormula vertexGraph) 13 0 10 (extend 9 (extend 10 (fourVars 4 10 9 5)))) a ∧
      a 14 = check hz (a 9) (a 1) ∧ a 15 = check hz (a 9) (a 2) ∧ a 16 = check hz (a 9) (a 3) := by
    simp only [recipeBody,realize_and,realize_rename,hd,realize_manuscriptKappaFormula,
      isManuscriptKappa_iff_eq hz hc,realize_numeralAt,numeral_iff_eq hz,
      realize_successorAt,isSuccessor_iff hz,realize_productAt,isProduct_iff_eq hz,
      realize_emptyAt,empty_eq,conditionSet_spec,orderAt_spec hz,
      realize_checkAt,isCheck_iff_eq hz]
    have eq : numeral hz 1 = o := (one_eq_succ_zero hz).symm
    rw [eq]
    rfl
  rw [recipe,realize_existsInputs]
  constructor
  · rintro ⟨b,hb⟩
    let a := prependValues 9 b v
    obtain ⟨hGraph,hK,ho,h2,h7,h8,h9,hP,hr,hV,hf,hR,hB,hL⟩ := (body a).mp hb
    have hI : a 0 = I := congrFun hGraph 0
    have hR' : a 1 = R := congrFun hGraph 1
    have hB' : a 2 = B := congrFun hGraph 2
    have hL' : a 3 = L := congrFun hGraph 3
    have hPe : a 10 = P := by
      apply hz.extensionality
      intro q
      rw [hP,InternalManuscriptDecisions.condition_iff hz hc I q,h8,hI,h7,hK,h2,ho,booleans_eq_succ_one]
      rfl
    have params_eq : (fun i => a (fourVars 4 10 9 5 i)) = g.params := by
      funext i
      fin_cases i <;> assumption
    have entry_eq : (fun i : Fin 6 => a (extend 9 (extend 10 (fourVars 4 10 9 5)) i)) = d'.params := by
      rw [map_extend,map_extend,h9,hPe,params_eq]
      rfl
    have hV' := (familyAt_eq hz g 12 0 10 (fourVars 4 10 9 5) a hI hPe params_eq).mp hV
    have hf' := (familyAt_eq hz d' 13 0 10 (extend 9 (extend 10 (fourVars 4 10 9 5))) a hI hPe entry_eq).mp hf
    rw [hPe] at hr
    rw [h9,hR'] at hR
    rw [h9,hB'] at hB
    rw [h9,hL'] at hL
    funext i
    have eq := prepend_param b v i
    fin_cases i <;> exact eq.symm.trans (by assumption)
  · intro h
    subst v
    let b : Fin 9 → M := extend I (extend R (extend B (extend L
      (extend K (extend o (extend (booleans hz) (extend (product hz K K)
        (extend (coordinates hz I K) Fin.elim0))))))))
    refine ⟨b,(body _).mpr ?_⟩
    let a := prependValues 9 b (testParameters hz hc I R B L)
    have hGraph : (fun i => a (fourVars 0 1 2 3 i)) = canonicalGraphEnv I R B L := by
      funext i
      fin_cases i <;> rfl
    refine ⟨hGraph,rfl,rfl,booleans_eq_succ_one hz,rfl,rfl,rfl,?_,rfl,?_,?_,rfl,rfl,rfl⟩
    · exact InternalManuscriptDecisions.condition_iff hz hc I
    · exact (familyAt_eq hz g 12 0 10 (fourVars 4 10 9 5) a rfl rfl (by funext i; fin_cases i <;> rfl)).mpr rfl
    · exact (familyAt_eq hz d' 13 0 10 (extend 9 (extend 10 (fourVars 4 10 9 5))) a rfl rfl
        (by funext i; fin_cases i <;> rfl)).mpr rfl

end Boffa.InternalGenericInvariance
