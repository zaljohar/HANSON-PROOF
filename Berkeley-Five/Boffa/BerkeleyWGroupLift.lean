import Boffa.BerkeleyWGroupRows
import Boffa.BerkeleyWForceTree
import Boffa.InternalGraphNeighborhoods

/-! The action on conditions induced by the action on coordinates.
Uniqueness and the group laws concern actual ground graphs. -/
namespace Berkeley.WGroup
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalRelationOperations InternalWellOrdering InternalFiniteSets
  InternalFiniteSequences WForce WMarginal

universe u
variable {M : Type u} {E : M → M → Prop} {hz : ZFModel E}
  {J C D a b c f t T s S u U p q r κ : M} {d : Diagram hz}

private theorem seq_val {K x i : M} (hz : ZFModel E) (ht : IsFiniteSequence E t K)
    (h : Rel E t i x) : E x K := by
  obtain ⟨_,_,h⟩ := ht
  exact (rel_typed hz h.1.1 ‹Rel E t i x›).2

private theorem normSeq (ht : IsFiniteSequence E t (d.K a)) (hs : IsFiniteSequence E s (d.K b))
    (h : Rows E C f) (m : SeqMap E f t s) : SeqMap E (rowMap d C a b) t s := by
  obtain ⟨n,dt,ds,hf⟩ := m
  exact ⟨n,dt,ds,fun i x y hx hy => (rowMap_spec _ _ _ _ _ _).mpr
    ⟨seq_val hz ht hx,seq_val hz hs hy,h x y (hf i x y hx hy)⟩⟩

theorem Move.decode (hp : E (code hz a t T) d.poset.carrier)
    (hq : E (code hz b s S) d.poset.carrier) (h : Move hz d C (code hz a t T) (code hz b s S)) :
    Rename hz C a b ∧ SeqMap E (rowMap d C a b) t s ∧ ImageTree E (rowMap d C a b) T S := by
  rcases h with h|⟨a',t',T',b',s',S',f,e,e',_,_,hr,hf,ht,hT⟩
  · exact (code_ne hz _ _ _ h.1).elim
  obtain ⟨rfl,rfl,rfl⟩ := (code_eq hz _ _ _ _ _ _).mp e
  obtain ⟨rfl,rfl,rfl⟩ := (code_eq hz _ _ _ _ _ _).mp e'
  have tt := ((d.mem_code _ _ _).mp hp).2
  have ss := ((d.mem_code _ _ _).mp hq).2
  refine ⟨hr,normSeq (seq_of_mem hz tt tt.stem) (seq_of_mem hz ss ss.stem) hf ht,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,m⟩ := hT.1 _ hx
    exact ⟨y,hy,normSeq (seq_of_mem hz tt hx) (seq_of_mem hz ss hy) hf m⟩
  · intro y hy
    obtain ⟨x,hx,m⟩ := hT.2 _ hy
    exact ⟨x,hx,normSeq (seq_of_mem hz tt hx) (seq_of_mem hz ss hy) hf m⟩

theorem Move.pair (ha : E a d.O) (hb : E b d.O) (hr : Rename hz C a b)
    (ht : SeqMap E (rowMap d C a b) t s) (hT : ImageTree E (rowMap d C a b) T S) :
    Move hz d C (WForce.code hz a t T) (WForce.code hz b s S) :=
  Or.inr ⟨a,t,T,b,s,S,_,rfl,rfl,ha,hb,hr,rowMap_rows _ _ _ _,ht,hT⟩

theorem Move.top (h : Move hz d C (empty hz) q) : q = empty hz := by
  rcases h with h|⟨a,t,T,_,_,_,_,e,_⟩
  · exact h.2
  · exact (code_ne hz _ _ _ e.symm).elim

theorem Move.view (h : Move hz d C (code hz a t T) q) :
    ∃ b s S, q = code hz b s S ∧ E b d.O ∧ Rename hz C a b := by
  rcases h with h|⟨a',t',T',b,s,S,_,e,e',_,hb,hr,_⟩
  · exact (code_ne hz _ _ _ h.1).elim
  obtain ⟨rfl,rfl,rfl⟩ := (code_eq hz _ _ _ _ _ _).mp e
  exact ⟨b,s,S,e',hb,hr⟩

private theorem invSeq (hc : IsBijection E C J J)
    (m : SeqMap E (rowMap d C a b) t s) :
    SeqMap E (rowMap d (inverse hz C J J) b a) s t := by
  obtain ⟨n,dt,ds,h⟩ := m
  refine ⟨n,ds,dt,?_⟩
  intro i y x hy hx
  obtain ⟨hx',hy',r⟩ := (rowMap_spec _ _ _ _ _ _).mp (h i x y hx hy)
  exact (rowMap_spec _ _ _ _ _ _).mpr ⟨hy',hx',r.inv hz hc⟩

theorem Move.inv (hc : IsBijection E C J J) (hp : E p d.poset.carrier)
    (hq : E q d.poset.carrier) (h : Move hz d C p q) : Move hz d (inverse hz C J J) q p := by
  rcases (d.mem_poset _).mp hp with rfl|⟨a,t,T,rfl,ha,_⟩
  · exact Or.inl ⟨h.top,rfl⟩
  obtain ⟨b,s,S,rfl,hb,hr⟩ := h.view
  obtain ⟨_,ht,hT⟩ := h.decode hp hq
  apply Move.pair hb ha (hr.inv hc) (invSeq hc ht)
  constructor
  · intro y hy
    obtain ⟨x,hx,m⟩ := hT.2 _ hy
    exact ⟨x,hx,invSeq hc m⟩
  · intro x hx
    obtain ⟨y,hy,m⟩ := hT.1 _ hx
    exact ⟨y,hy,invSeq hc m⟩

private theorem compSeq (m : SeqMap E (rowMap d C a b) t s)
    (n : SeqMap E (rowMap d D b c) s u) :
    SeqMap E (rowMap d (compose hz C D J J) a c) t u := by
  apply m.comp hz n
  intro x y z h k
  obtain ⟨hx,_,r⟩ := (rowMap_spec _ _ _ _ _ _).mp h
  obtain ⟨_,hz',r'⟩ := (rowMap_spec _ _ _ _ _ _).mp k
  exact (rowMap_spec _ _ _ _ _ _).mpr ⟨hx,hz',r.comp hz r'⟩

theorem Move.comp (hp : E p d.poset.carrier) (hq : E q d.poset.carrier)
    (hr : E r d.poset.carrier) (h : Move hz d C p q) (k : Move hz d D q r) :
    Move hz d (compose hz C D J J) p r := by
  rcases (d.mem_poset _).mp hp with rfl|⟨a,t,T,rfl,ha,_⟩
  · exact Or.inl ⟨rfl,(show Move hz d D (empty hz) r from h.top ▸ k).top⟩
  obtain ⟨b,s,S,rfl,hb,h1⟩ := h.view
  obtain ⟨c,u,U,rfl,hc,h2⟩ := k.view
  obtain ⟨_,ht,hT⟩ := h.decode hp hq
  obtain ⟨_,hs,hS⟩ := k.decode hq hr
  apply Move.pair ha hc (h1.comp h2) (compSeq ht hs)
  constructor
  · intro x hx
    obtain ⟨y,hy,m⟩ := hT.1 _ hx
    obtain ⟨z,hz',n⟩ := hS.1 _ hy
    exact ⟨z,hz',compSeq m n⟩
  · intro z hz'
    obtain ⟨y,hy,n⟩ := hS.2 _ hz'
    obtain ⟨x,hx,m⟩ := hT.2 _ hy
    exact ⟨x,hx,compSeq m n⟩

theorem Move.id (o : Orders hz J d) (h : ∀ i j, Rel E C i j → i = j) (hp : E p d.poset.carrier) :
    Move hz d C p p := by
  rcases (d.mem_poset _).mp hp with rfl|⟨a,t,T,rfl,ha,ht⟩
  · exact Or.inl ⟨rfl,rfl⟩
  have hs (x) (hx : E x T) : SeqMap E (rowMap d C a a) x x := by
    apply SeqMap.identity hz (seq_of_mem hz ht hx)
    intro y hy
    refine (rowMap_spec _ _ _ _ _ _).mpr ⟨hy,hy,?_⟩
    intro i j z ij
    rw [h _ _ ij]
  refine Move.pair ha ha ?_ (hs _ ht.stem) ?_
  swap
  · exact ⟨fun x hx => ⟨x,hx,hs _ hx⟩,fun x hx => ⟨x,hx,hs _ hx⟩⟩
  · obtain ⟨X,r,rfl,_⟩ := (o.code _).mp ha
    apply rename_pair.mpr
    constructor
    · intro i j ij
      rw [h _ _ ij]
    · intro i j k l ij kl
      rw [h _ _ ij,h _ _ kl]

theorem Move.unique (o : Orders hz J d) (v : Properties hz κ d) (hc : IsBijection E C J J)
    (hp : E p d.poset.carrier) (hq : E q d.poset.carrier) (hr : E r d.poset.carrier)
    (h : Move hz d C p q) (k : Move hz d C p r) : q = r := by
  rcases (d.mem_poset _).mp hp with rfl|⟨a,t,T,rfl,ha,_⟩
  · exact h.top.trans k.top.symm
  obtain ⟨b,s,S,rfl,hb,h1⟩ := h.view
  obtain ⟨c,u,U,rfl,hc',h2⟩ := k.view
  obtain rfl := h1.unique o hc ha hb hc' h2
  obtain ⟨_,ht,hT⟩ := h.decode hp hq
  obtain ⟨_,hs,hS⟩ := k.decode hp hr
  have hm := (rowMap_map o v hc ha hb h1).fn
  have ts := ((d.mem_code _ _ _).mp hq).2
  have tu := ((d.mem_code _ _ _).mp hr).2
  exact (code_eq hz _ _ _ _ _ _).mpr ⟨rfl,
    ht.unique hz hm hs (seq_of_mem hz ts ts.stem) (seq_of_mem hz tu tu.stem),
    hT.unique hz hm ts tu hS⟩

theorem move_exists (o : Orders hz J d) (v : Properties hz κ d) (hc : IsBijection E C J J)
    (hp : E p d.poset.carrier) : ∃ q, E q d.poset.carrier ∧ Move hz d C p q := by
  rcases (d.mem_poset _).mp hp with rfl|⟨a,t,T,rfl,ha,hT⟩
  · exact ⟨_,hp,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨b,hb,hr⟩ := rename_exists o hc ha
  obtain ⟨s,S,hS,ht,h⟩ := map_image hz (d.proper _ ha) (rowMap_map o v hc ha hb hr) hT
  exact ⟨_,(d.mem_code _ _ _).mpr ⟨hb,hS⟩,Move.pair ha hb hr ht h⟩

theorem Move.mono (o : Orders hz J d) (v : Properties hz κ d) (hc : IsBijection E C J J)
    {p' q' : M} (hp : E p d.poset.carrier) (hq : E q d.poset.carrier)
    (hp' : E p' d.poset.carrier) (hq' : E q' d.poset.carrier)
    (h : Move hz d C p p') (k : Move hz d C q q') (le : d.poset.below p q) :
    d.poset.below p' q' := by
  rcases le with rfl|⟨a,t,T,b,s,S,rfl,rfl,hab⟩
  · exact Or.inl k.top
  obtain ⟨a',t',T',rfl,ha',h1⟩ := h.view
  obtain ⟨b',s',S',rfl,hb',h2⟩ := k.view
  have ha := ((d.mem_code _ _ _).mp hp).1
  have hb := ((d.mem_code _ _ _).mp hq).1
  obtain ⟨_,ht,hT⟩ := h.decode hp hp'
  obtain ⟨_,hs,hS⟩ := k.decode hq hq'
  exact (d.below_code _ _ _ _ _ _).mpr (d.ext_map (h1.sub o hc ha ha' hb hb' h2 hab.1)
    ((d.mem_code _ _ _).mp hq').2 hab ht hT hs hS (rowMap_map o v hc hb hb' h2).fn
      (commute o v hc ha ha' hb hb' h1 h2 hab.1))

end Berkeley.WGroup
