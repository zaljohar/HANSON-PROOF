import Boffa.BerkeleyWGroupProject
import Boffa.BerkeleyWGroupDisplace
import Boffa.BerkeleyWForceProjection
import Boffa.BerkeleyWForcePresented
import Boffa.BerkeleyWBoard

/-! Lemma 8. Displace one condition while preserving its whole restriction.
The intersection of its new support with the other condition is exactly b. -/
namespace Berkeley.WGroup
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalOmega InternalDisplacement WForce WMarginal GroundPoset
variable {M : Type} {E : M → M → Prop} {hz : ZFModel E}
  {I R T b κ : M} {d : Diagram hz}

theorem separate (o : Orders hz (product hz I (omega hz)) d)
    (v : Properties hz κ d) (hb : d.Supported b) (hs : Small hz I b)
    {g : M} (hg : Automorphism E I R T g)
    (fix : ∀ x i, E (orderedPair hz x i) b → Rel E g x x)
    (p r : Condition d.poset) (hp : (d.projection hb).active p)
    (hr : (d.projection hb).active r) :
    ∃ C, Over hz I R T C g ∧ Fix E C b ∧ ∀ q : Condition d.poset,
      Move hz d C p.val q.val →
      (d.projection hb).active q ∧ (d.projection hb).project p = (d.projection hb).project q ∧
      ∀ a t U e s V, q.val = code hz a t U → r.val = code hz e s V →
        ∀ i, E i (d.Dom a) → E i (d.Dom e) → E i b := by
  have hp' := (d.projGraph_iff hb p _).mpr ⟨hp,rfl⟩
  obtain ⟨a,t,U,ep,hba⟩ := hp
  obtain ⟨e,s,V,er,_⟩ := hr
  have ha := ((d.mem_code _ _ _).mp (ep ▸ p.property)).1
  have he := ((d.mem_code _ _ _).mp (er ▸ r.property)).1
  obtain ⟨C,hC,hf,h⟩ := displace hz hg (dom_small o ha) (dom_small o he) hs hba fix
  refine ⟨C,hC,hf,?_⟩
  intro q hq
  have hx := Move.proj o v hC.2.1 hf hq q.property hp'
  obtain ⟨active,proj⟩ := (d.projGraph_iff hb q _).mp hx
  refine ⟨active,Subtype.ext (Subtype.ext proj),?_⟩
  intro a' t' U' e' s' V' eq er' i hi hi'
  obtain ⟨rfl,rfl,rfl⟩ := (code_eq hz _ _ _ _ _ _).mp (er.symm.trans er')
  rw [ep,eq] at hq
  have hq' := (d.mem_code _ _ _).mp (eq ▸ q.property)
  have ren := (Move.decode (ep ▸ p.property) (eq ▸ q.property) hq).1
  obtain ⟨j,hj⟩ := hC.2.1.2 i ((dom_small o he).2 i hi')
  obtain ⟨inb,ej⟩ := h j i ((ren.dom o ha hq'.1 hj).mpr hi) hi' hj
  exact ej ▸ inb

end Berkeley.WGroup
