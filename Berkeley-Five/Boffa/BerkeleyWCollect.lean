import Boffa.BerkeleySymmetric
import Boffa.InternalNameOperations

/-! Collecting a ground family of HS names at the greatest condition.
We use codes, so even internally finite families of nonstandard length are allowed. -/
namespace Berkeley.Symmetric.System
open Boffa MembershipLanguage InternalSets InternalFunctions InternalFunctionFormulas
  InternalSetNames InternalSetNameQuotient InternalNameOperations GroundPoset ForcingSymmetry

noncomputable section
variable {M : Type} {E : M → M → Prop} (d : System E)

theorem code_inj : Function.Injective d.code :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

def Admitted (L : M) : Prop := ∀ x, E x L → ∃ a : d.A, x = d.code a

def Stabilized (L : M) : Prop := ∃ b, d.small b ∧ ∀ g ∈ d.group, d.fixes g b →
  ∀ a : d.All, E a.val L ↔ E (g.names a).val L

def bucket (L : M) (h : d.Admitted L) : d.All :=
  ⟨product d.zf L (singleton d.zf d.top.val),
    name_of_relation_to_names d.zf (A := L) (by
      intro x hx
      obtain ⟨a,rfl⟩ := h x hx
      exact a.val.property) (by
        intro z hz
        obtain ⟨x,hx,p,hp,e⟩ := (mem_product d.zf _ _ _).mp hz
        obtain rfl := (mem_singleton d.zf _ _).mp hp
        exact ⟨x,hx,_,d.top.property,(isOrderedPair_iff d.zf _ _ _).mpr e⟩)⟩

theorem bucket_rel (L : M) (h : d.Admitted L) (a : d.All) (p : Condition d.S) :
    Rel E (d.bucket L h).val a.val p.val ↔ E a.val L ∧ p = d.top := by
  simp only [bucket,rel_product_iff,mem_singleton,Subtype.val_inj]

theorem bucket_action (L : M) (h : d.Admitted L) (K : M) (k : d.Admitted K)
    (g) (hg : g ∈ d.group) (he : ∀ x : d.All, E x.val L ↔ E (g.names x).val K) :
    g.names (d.bucket L h) = d.bucket K k := by
  apply d.names_ext
  intro x q
  obtain ⟨a,rfl⟩ := g.names.surjective x
  obtain ⟨p,rfl⟩ := g.condition.surjective q
  rw [d.action g hg,d.bucket_rel,d.bucket_rel,he,← d.top_fixed g hg,g.condition.injective.eq_iff]
  rw [d.top_fixed g hg]

def gather (L : M) (h : d.Admitted L) (hs : d.Stabilized L) : d.A :=
  ⟨d.bucket L h,(d.hereditary _).mpr (by
    obtain ⟨b,hb,hs⟩ := hs
    refine ⟨?_,b,hb,fun g hg hf => d.bucket_action L h L h g hg (hs g hg hf)⟩
    intro a p ha
    obtain ⟨x,hx⟩ := h _ ((d.bucket_rel L h a p).mp ha).1
    exact (show x.val = a from Subtype.ext hx.symm) ▸ x.property)⟩

theorem gather_code (L : M) (h : d.Admitted L) (hs : d.Stabilized L) :
    d.code (d.gather L h hs) = product d.zf L (singleton d.zf d.top.val) := rfl

theorem gather_action (L : M) (h : d.Admitted L) (hs : d.Stabilized L)
    (K : M) (k : d.Admitted K) (ks : d.Stabilized K)
    (g) (hg : g ∈ d.group) (he : ∀ x : d.All, E x.val L ↔ E (g.names x).val K) :
    g.names (d.gather L h hs).val = (d.gather K k ks).val :=
  d.bucket_action L h K k g hg he

theorem gather_mem (L : M) (h : d.Admitted L) (hs : d.Stabilized L) (y : d.Q) :
    d.R y (d.cl (d.gather L h hs)) ↔ ∃ a : d.A, E (d.code a) L ∧ y = d.cl a := by
  rw [d.mem_cl]
  constructor
  · rintro ⟨a,p,hp,_,e⟩
    exact ⟨a,((d.bucket_rel L h a.val p).mp hp).1,e⟩
  · rintro ⟨a,ha,e⟩
    obtain ⟨p,hp⟩ := d.gen.filter.nonempty
    exact ⟨a,d.top,(d.bucket_rel L h a.val d.top).mpr ⟨ha,rfl⟩,
      d.gen.filter.upward p hp _ (d.greatest p),e⟩

theorem pair_adm (a b : d.A) : d.Admitted (pair d.zf (d.code a) (d.code b)) := by
  intro x hx
  rcases (mem_pair d.zf _ _ _).mp hx with h | h
  · exact ⟨a,h⟩
  · exact ⟨b,h⟩

theorem pair_transport (a b : d.A) (g) (hg : g ∈ d.group) (x : d.All) :
    E x.val (pair d.zf (d.code a) (d.code b)) ↔
      E (g.names x).val (pair d.zf (d.code ((d.perm g hg).names a))
        (d.code ((d.perm g hg).names b))) := by
  rw [mem_pair d.zf,mem_pair d.zf]
  change x.val = a.val.val ∨ x.val = b.val.val ↔
    (g.names x).val = (g.names a.val).val ∨ (g.names x).val = (g.names b.val).val
  simp only [Subtype.val_inj,g.names.injective.eq_iff]

theorem pair_stable (a b : d.A) : d.Stabilized (pair d.zf (d.code a) (d.code b)) := by
  obtain ⟨s,hs,f⟩ := d.common_support (extend a (extend b Fin.elim0))
  refine ⟨s,hs,?_⟩
  intro g hg hf x
  have fa : (d.perm g hg).names a = a := f g hg hf 0
  have fb : (d.perm g hg).names b = b := f g hg hf 1
  simpa only [fa,fb] using d.pair_transport a b g hg x

def double (a b : d.A) : d.A := d.gather _ (d.pair_adm a b) (d.pair_stable a b)

theorem double_action (g) (hg : g ∈ d.group) (a b : d.A) :
    (d.perm g hg).names (d.double a b) =
      d.double ((d.perm g hg).names a) ((d.perm g hg).names b) :=
  Subtype.ext (d.gather_action _ _ _ _ _ _ g hg (d.pair_transport a b g hg))

theorem double_value (a b : d.A) :
    d.cl (d.double a b) = pair d.zfModel (d.cl a) (d.cl b) := by
  apply d.ext
  intro y
  rw [double,d.gather_mem,mem_pair d.zfModel]
  simp only [mem_pair d.zf,d.code_inj.eq_iff]
  constructor
  · rintro ⟨c,(rfl|rfl),e⟩
    · exact .inl e
    · exact .inr e
  · rintro (e|e)
    · exact ⟨a,.inl rfl,e⟩
    · exact ⟨b,.inr rfl,e⟩

def opName (a b : d.A) : d.A := d.double (d.double a a) (d.double a b)

theorem opName_code (a b : d.A) : d.code (d.opName a b) =
    orderedPairCode d.zf (singleton d.zf d.top.val) (d.code a) (d.code b) := rfl

theorem opName_action (g) (hg : g ∈ d.group) (a b : d.A) :
    g.names (d.opName a b).val =
      (d.opName ((d.perm g hg).names a) ((d.perm g hg).names b)).val := by
  change ((d.perm g hg).names (d.opName a b)).val = _
  simp only [opName,d.double_action]

theorem opName_value (a b : d.A) :
    d.cl (d.opName a b) = orderedPair d.zfModel (d.cl a) (d.cl b) := by
  simp only [opName,d.double_value]
  rfl

end
end Berkeley.Symmetric.System
