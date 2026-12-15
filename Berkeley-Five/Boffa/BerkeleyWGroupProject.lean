import Boffa.BerkeleyWGroupLift
import Boffa.BerkeleyWForceGraph
import Boffa.BerkeleyWGroup

/-! A permutation fixing the projected coordinates preserves the entire
projection, including its order, stem and tree. -/
namespace Berkeley.WGroup
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalRelationOperations InternalWellOrdering InternalFiniteSets
  InternalFiniteSequences WForce WMarginal

universe u
variable {M : Type u} {E : M → M → Prop}

theorem Move.proj {hz : ZFModel E} {d : Diagram hz} {J C κ p p' q b : M}
    (o : Orders hz J d) (v : Properties hz κ d) (hc : IsBijection E C J J)
    (hf : Fix E C b) (hm : Move hz d C p p') (hp' : E p' d.poset.carrier)
    (h : Rel E (d.projGraph b) p q) : Rel E (d.projGraph b) p' q := by
  obtain ⟨hp,hq,a,t,T,c,s,S,rfl,rfl,rfl,hab,hstem,htree⟩ := (d.projGraph_spec _ _ _).mp h
  obtain ⟨a',t',T',rfl,ha',hr⟩ := hm.view
  have ha := ((d.mem_code _ _ _).mp hp).1
  obtain ⟨hcO,hS⟩ := (d.mem_code _ _ _).mp hq
  have left {i j : M} (hij : Rel E C i j) (hi : E i (d.Dom c)) : i = j :=
    hc.1.1.1.2 i i j (hf _ hi) hij
  have right {i j : M} (hij : Rel E C i j) (hj : E j (d.Dom c)) : i = j :=
    hc.1.2 i j j hij (hf _ hj)
  have k : Rename hz C c c := by
    obtain ⟨X,r,rfl,hX⟩ := (o.code _).mp hcO
    rw [o.dom _ _ hX] at left right
    apply rename_pair.mpr
    constructor
    · intro i j hij
      exact ⟨fun hi => (left hij hi) ▸ hi,fun hj => (right hij hj).symm ▸ hj⟩
    · intro i j m n hij hmn
      constructor
      · intro he
        obtain ⟨hi,hm⟩ := rel_typed hz hX.2.2.1 he
        rw [← left hij hi,← left hmn hm]
        exact he
      · intro he
        obtain ⟨hj,hn⟩ := rel_typed hz hX.2.2.1 he
        rw [right hij hj,right hmn hn]
        exact he
  have same (u : M) (hu : E u S) : SeqMap E (rowMap d C c c) u u := by
    apply SeqMap.identity hz (seq_of_mem hz hS hu)
    intro y hy
    refine (rowMap_spec _ _ _ _ _ _).mpr ⟨hy,hy,?_⟩
    have ty := ((v.vector c hcO y).mp hy).1.1
    intro i j z hij
    exact ⟨fun he => (left hij (rel_typed hz ty he).1) ▸ he,
      fun he => (right hij (rel_typed hz ty he).1).symm ▸ he⟩
  obtain ⟨_,ht,hT⟩ := hm.decode hp hp'
  have hcomm := commute o v hc ha ha' hcO hcO hr k hab
  refine (d.projGraph_spec _ _ _).mpr
    ⟨hp',hq,a',t',T',c,s,S,rfl,rfl,rfl,hr.sub o hc ha ha' hcO hcO k hab,
      ht.square hz (same s hS.stem) hstem hcomm,?_,?_⟩
  · intro x' hx'
    obtain ⟨x,hx,hmap⟩ := hT.2 _ hx'
    obtain ⟨y,hy,hxy⟩ := htree.1 _ hx
    exact ⟨y,hy,hmap.square hz (same _ hy) hxy hcomm⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := htree.2 _ hy
    obtain ⟨x',hx',hmap⟩ := hT.1 _ hx
    exact ⟨x',hx',hmap.square hz (same _ hy) hxy hcomm⟩

end Berkeley.WGroup
