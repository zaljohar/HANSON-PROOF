import Boffa.InternalNeighborhoodCode
import Boffa.InternalHierarchyZF
import Boffa.InitialEmbeddingTermCodes
import Boffa.InternalPowerShift

namespace Boffa.InternalTupleDomains

open MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalOrdinals InternalRelationOperations InternalFiniteSequences
  InternalGraphNeighborhoods InternalSequenceOrder InternalGraphCopy
  InternalHierarchyZF InternalConstructibleClass

universe u v
variable {M : Type u} {N : Type v} {E : M → M → Prop} {F : N → N → Prop}

def domainAt {k} (U I T s : Fin k) : Formula k :=
  .all ((Formula.member 0 U.succ).iff
    ((Formula.member 0 I.succ).and (inDomainAt T.succ 0 s.succ)))

theorem realize_domainAt {k} (U I T s : Fin k) (e : Fin k → M) :
    Realize E (domainAt U I T s) e ↔
      ∀ x, E x (e U) ↔ E x (e I) ∧ InDomain E (e T) x (e s) := by
  simp only [domainAt,Realize,realize_iff,realize_and,realize_inDomainAt]
  rfl

def sequencesAt {k} (X U : Fin k) : Formula k :=
  .all ((Formula.member 0 X.succ).iff (finiteSequenceFormula.rename (binaryVars 0 U.succ)))

theorem realize_sequencesAt {k} (X U : Fin k) (e : Fin k → M) :
    Realize E (sequencesAt X U) e ↔ ∀ b, E b (e X) ↔ IsFiniteSequence E b (e U) := by
  simp only [sequencesAt,Realize,realize_iff,realize_rename,realize_finiteSequenceFormula]
  rfl

/-- Slots `[X,s,A]`. Project the graph, select the vertices with color
index at most s, and form all of their internally finite tuples. -/
def tupleDomainFormula : Formula 3 :=
  ((orderedPairAt 7 4 3).and ((orderedPairAt 3 2 1).and
    ((domainAt 0 4 1 6).and (sequencesAt 5 0)))).exists_.exists_.exists_.exists_.exists_

theorem realize_tupleDomain (hz : ZFModel E) (X s A : M) :
    Realize E tupleDomainFormula (extend X (ScottCardinals.pairEnv s A)) ↔
      ∃ I R T, A = graphCode hz I R T ∧ X = finiteSequences hz (vertexDomain hz I T s) := by
  simp only [tupleDomainFormula,realize_exists,realize_and,realize_orderedPairAt,
    isOrderedPair_iff hz,realize_domainAt,realize_sequencesAt]
  change (∃ I P R T U, A = orderedPair hz I P ∧ P = orderedPair hz R T ∧
    (∀ x, E x U ↔ E x I ∧ InDomain E T x s) ∧
    (∀ b, E b X ↔ IsFiniteSequence E b U)) ↔ _
  constructor
  · rintro ⟨I,_,R,T,U,hA,rfl,hU,hX⟩
    have eU := hz.extensionality U (vertexDomain hz I T s)
      (fun x => (hU x).trans (mem_vertexDomain hz I T s x).symm)
    subst U
    exact ⟨I,R,T,hA,hz.extensionality X _ (fun b => (hX b).trans (mem_finiteSequences hz _ b).symm)⟩
  · rintro ⟨I,R,T,hA,rfl⟩
    exact ⟨I,orderedPair hz R T,R,T,vertexDomain hz I T s,hA,rfl,
      mem_vertexDomain hz I T s,mem_finiteSequences hz _⟩

theorem tupleDomain_unique (hz : ZFModel E) (I R T s X : M) :
    Realize E tupleDomainFormula (extend X (ScottCardinals.pairEnv s (graphCode hz I R T))) ↔
      X = finiteSequences hz (vertexDomain hz I T s) := by
  rw [realize_tupleDomain]
  constructor
  · rintro ⟨I',R',T',h,hX⟩
    obtain ⟨rfl,rfl,rfl⟩ := (graphCode_eq_iff hz _ _ _ _ _ _).mp h
    exact hX
  · exact fun h => ⟨I,R,T,rfl,h⟩

theorem pointwise_iff (j : InitialEmbedding E F) (hz : ZFModel E) (hF : ZFModel F) (s u : M) :
    PointwiseLE F (j s) (j u) ↔ PointwiseLE E s u := by
  constructor
  · intro h i x y hx hy
    rcases h (j i) (j x) (j y) ((j.rel_iff hz hF s i x).mpr hx)
      ((j.rel_iff hz hF u i y).mpr hy) with he | he
    · exact Or.inl (j.injective he)
    · exact Or.inr ((j.mem_iff x y).mp he)
  · intro h i x y hx hy
    obtain ⟨k,a,rfl,rfl,ha⟩ := j.rel_components_preimage hz hF hx
    obtain ⟨l,b,el,rfl,hb⟩ := j.rel_components_preimage hz hF hy
    have el' := j.injective el
    subst l
    rcases h k a b ha hb with he | he
    · exact Or.inl (congrArg j he)
    · exact Or.inr ((j.mem_iff a b).mpr he)

theorem inDomain_iff (j : InitialEmbedding E F) (hz : ZFModel E) (hF : ZFModel F) (T x s : M) :
    InDomain F (j T) (j x) (j s) ↔ InDomain E T x s := by
  constructor
  · rintro ⟨u,⟨c,d,hc,hp⟩,hle⟩
    obtain ⟨a,b,ea,rfl,hab⟩ := j.rel_components_preimage hz hF hc
    have ea' := j.injective ea
    subst a
    obtain ⟨r,p,rfl,rfl,hpair⟩ := j.orderedPair_components_preimage hz hF hp
    exact ⟨r,⟨b,p,hab,hpair⟩,(pointwise_iff j hz hF r s).mp hle⟩
  · rintro ⟨u,⟨c,d,hc,hp⟩,hle⟩
    exact ⟨j u,⟨j c,j d,(j.rel_iff hz hF T x c).mpr hc,
      (j.orderedPair_iff hz hF c u d).mpr hp⟩,(pointwise_iff j hz hF u s).mpr hle⟩

def hierarchyInclusion (hz : ZFModel E) (A : M) : InitialEmbedding (innerMem E A) E where
  toFun := Subtype.val
  injective := Subtype.val_injective
  mem_iff := fun _ _ => Iff.rfl
  members x y h := ⟨⟨y,mem_of_mem hz x.property h⟩,h,rfl⟩

theorem pair_components (hz : ZFModel E) {A p x y : M}
    (hp : InHierarchy E A p) (hxy : IsOrderedPair E p x y) :
    InHierarchy E A x ∧ InHierarchy E A y := by
  obtain ⟨a,b,ea,eb,_⟩ :=
    (hierarchyInclusion hz A).orderedPair_components_preimage (zfModel hz A) hz (p := ⟨p,hp⟩) hxy
  exact ⟨ea.symm ▸ a.property,eb.symm ▸ b.property⟩

theorem rel_components (hz : ZFModel E) {A p x y : M}
    (hp : InHierarchy E A p) (hxy : Rel E p x y) :
    InHierarchy E A x ∧ InHierarchy E A y := by
  obtain ⟨a,b,ea,eb,_⟩ :=
    (hierarchyInclusion hz A).rel_components_preimage (zfModel hz A) hz (p := ⟨p,hp⟩) hxy
  exact ⟨ea.symm ▸ a.property,eb.symm ▸ b.property⟩

theorem graph_components (hz : ZFModel E) (I R T : M) :
    let A := graphCode hz I R T
    InHierarchy E A I ∧ InHierarchy E A R ∧ InHierarchy E A T := by
  let A := graphCode hz I R T
  have hp := pair_components hz (seed_mem hz A)
    ((isOrderedPair_iff hz A I (orderedPair hz R T)).mpr rfl)
  exact ⟨hp.1,pair_components hz hp.2 ((isOrderedPair_iff hz _ R T).mpr rfl)⟩

end Boffa.InternalTupleDomains
