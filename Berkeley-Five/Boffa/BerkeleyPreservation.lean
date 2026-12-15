import Boffa.BerkeleyAgreement
import Boffa.InitialEmbeddingTermCodes

/-! Section 8, preservation of (i). Only subsets of the two indicated
products matter. Finiteness, functions and tails are internal throughout. -/
namespace Berkeley
open Boffa MembershipLanguage InternalFunctionFormulas InternalFunctions
  InternalSets InternalOmega InternalSequenceOrder SequenceCompactness
variable {W N : Type} {E : W → W → Prop} {R : N → N → Prop}

def Sequences (E : W → W → Prop) (hz : ZFModel E) (δ S : W) : Prop :=
  ∀ s, E s S ↔ IsFunction E s (omega hz) δ ∧ Increasing E s

theorem sequences_exist (hz : ZFModel E) (δ : W) : ∃ S, Sequences E hz δ S := by
  let φ : Formula 3 := .and functionFormula (inc.rename (unaryVars 0))
  obtain ⟨S,hS⟩ := hz.separation 2 φ (params2 (omega hz) δ)
    (power hz (product hz (omega hz) δ))
  refine ⟨S,fun s => ?_⟩
  rw [hS s,mem_power hz,← relation_iff_subset_product hz]
  simp only [φ, realize_and, realize_functionFormula, realize_rename, inc_spec]
  exact ⟨And.right,fun h => ⟨h.1.1.1,h⟩⟩

/-- No quantified restriction on which elements of the power set in N
must be old. This is stronger than preserving the size of the set. -/
def NoNew (j : InitialEmbedding E R) (D : W) : Prop :=
  ∀ Z, Subset R Z (j D) → ∃ Y, Z = j Y

variable (hz : ZFModel E) (hn : ZFModel R) (j : InitialEmbedding E R)
include hz hn

theorem old_function {A B : W} (h : NoNew j (product hz A B))
    {f : N} (hf : IsFunction R f (j A) (j B)) :
    ∃ g, f = j g ∧ IsFunction E g A B := by
  have hs := (relation_iff_subset_product hn f _ _).mp hf.1.1
  rw [← j.map_product hz hn] at hs
  obtain ⟨g,rfl⟩ := h f hs
  exact ⟨g,rfl,(j.function_iff hz hn _ _ _).mp hf⟩

theorem increasing_iff (s : W) : Increasing R (j s) ↔ Increasing E s := by
  constructor
  · intro hs i k x y hi hk hik
    exact (j.mem_iff x y).mp (hs _ _ _ _ ((j.rel_iff hz hn _ _ _).mpr hi)
      ((j.rel_iff hz hn _ _ _).mpr hk) ((j.mem_iff i k).mpr hik))
  · intro hs i k x y hi hk hik
    obtain ⟨a,b,rfl,rfl,hab⟩ := j.rel_components_preimage hz hn hi
    obtain ⟨c,d,rfl,rfl,hcd⟩ := j.rel_components_preimage hz hn hk
    exact (j.mem_iff _ _).mpr (hs _ _ _ _ hab hcd ((j.mem_iff _ _).mp hik))

theorem same_sequences {δ S : W} (hs : Sequences E hz δ S)
    (h : NoNew j (product hz (omega hz) δ)) : Sequences R hn (j δ) (j S) := by
  intro s
  rw [← j.map_omega hz hn]
  constructor
  · intro h'
    obtain ⟨u,hu,rfl⟩ := j.members S s h'
    obtain ⟨hf,hi⟩ := (hs u).mp hu
    exact ⟨j.map_function hz hn hf,(increasing_iff hz hn j _).mpr hi⟩
  · rintro ⟨hf,hi⟩
    obtain ⟨u,rfl,hu⟩ := old_function hz hn j h hf
    exact (j.mem_iff u S).mpr ((hs u).mpr ⟨hu,(increasing_iff hz hn j _).mp hi⟩)

theorem map_tail {s t : W} (ht : Tail E hz s t) : Tail R hn (j s) (j t) := by
  intro i y hi
  rw [← j.map_omega hz hn] at hi
  obtain ⟨a,ha,rfl⟩ := j.members _ _ hi
  rw [← j.map_succ hz hn]
  constructor
  · intro h
    obtain ⟨_,b,_,rfl,_⟩ := j.rel_components_preimage hz hn h
    exact (j.rel_iff hz hn _ _ _).mpr ((ht a b ha).mp ((j.rel_iff hz hn _ _ _).mp h))
  · intro h
    obtain ⟨_,b,_,rfl,_⟩ := j.rel_components_preimage hz hn h
    exact (j.rel_iff hz hn _ _ _).mpr ((ht a b ha).mpr ((j.rel_iff hz hn _ _ _).mp h))

omit hz hn in
theorem widen {f A B C : W} (hf : IsFunction E f A B) (hs : Subset E B C) :
    IsFunction E f A C := by
  refine ⟨⟨?_,hf.1.2⟩,hf.2⟩
  intro z hz'
  obtain ⟨x,hx,y,hy,hp⟩ := hf.1.1 z hz'
  exact ⟨x,hx,y,hs y hy,hp⟩

theorem preserve_colors {S : W} (h : NoNew j (product hz S (omega hz)))
    (hm : Monochrome E hz S) : Monochrome R hn (j S) := by
  intro f m hM hf
  rw [← j.map_omega hz hn] at hM
  obtain ⟨n,hn',rfl⟩ := j.members _ _ hM
  have hw := widen hf ((j.subset_iff n (omega hz)).mpr (omega_transitive hz n hn'))
  obtain ⟨g,rfl,_⟩ := old_function hz hn j h hw
  obtain ⟨s,t,c,hs,ht,hst,hc,hd⟩ := hm g n hn' ((j.function_iff hz hn _ _ _).mp hf)
  exact ⟨j s,j t,j c,(j.mem_iff _ _).mpr hs,(j.mem_iff _ _).mpr ht,
    map_tail hz hn j hst,(j.rel_iff hz hn _ _ _).mpr hc,(j.rel_iff hz hn _ _ _).mpr hd⟩

omit hz hn in
theorem noNew_of_subset {D A : W} (h : NoNew j D) (ha : Subset E A D) : NoNew j A :=
  fun Z hZ => h Z (fun z h' => (j.subset_iff A D).mpr ha z (hZ z h'))

end Berkeley
