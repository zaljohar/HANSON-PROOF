import Boffa.BerkeleyPreservation
import Boffa.BerkeleyCopied
import Boffa.BerkeleyLocalDecision
import Boffa.BerkeleySymmetric

/-! Interface between the forcing and the two combinatorial conditions.
BerkeleyWBoard constructs the two inputs together in the same system. -/

namespace Berkeley
open Boffa MembershipLanguage InternalFunctionFormulas InternalFunctions InternalSets
  InternalUnboundedFunctions InternalSequenceOrder InternalOmega
  GroundPoset GroundNameMap Symmetric Support

noncomputable section
variable {W : Type} {E : W → W → Prop} (d : System E)

def inclusion : InitialEmbedding E d.R :=
  ⟨d.old,d.old_injective,d.old_mem,fun a z => (d.mem_old z a).mp⟩

def checkPoint (D : W) (x : Domain E D) : d.A := ⟨_,d.checks x.val⟩

def checkGraph (D : W) : DefinableNames d.code (checkPoint d D) where
  arity := 1
  graph := InternalCheckNames.checkFormula
  params := fun _ => d.top.val
  graph_iff := fun x y => (InternalCheckNames.realize_checkFormula E _).trans
    (InternalCheckNames.isCheck_iff_eq d.zf d.top.val x.val y)

/-- A projected decision problem for one name: the projection may vary
with its support. Uniform concerns only the indicated ground family. -/
structure Local {D : W} (τ : Domain E D → d.A) (z : d.A) where
  P : Type
  [order : Preorder P]
  π : Support.Projection (Condition d.S) P
  moves : π.CanMove d.restricted τ z id
  presentation : Presented d.zf (π.test d.restricted τ z)

attribute [instance] Local.order

theorem Local.decides {D : W} {τ : Domain E D → d.A} {z : d.A}
    (l : Local d τ z) : Uniform (l.π.test d.restricted τ z) :=
  uniform_of_presented d.zf l.π d.restricted τ z l.presentation

theorem no_new_of_local (D : W) (h : ∀ z, Nonempty (Local d (checkPoint d D) z)) :
    NoNew (inclusion d) D := by
  intro Z hZ
  obtain ⟨z,rfl⟩ := d.onto Z
  obtain ⟨l⟩ := h z
  obtain ⟨Y,hY,readY,_⟩ :=
    ground_pullback d.zf d.representation (checkGraph d D) d.gen l.moves l.decides
  refine ⟨Y,d.ext _ _ ?_⟩
  intro a
  change d.R a (d.cl z) ↔ d.R a (d.old Y)
  rw [d.mem_old]
  constructor
  · intro ha
    obtain ⟨x,hx,rfl⟩ := (d.mem_old a D).mp (hZ _ ha)
    exact ⟨x,(readY ⟨x,hx⟩).mpr ha,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (readY ⟨x,hY x hx⟩).mp hx

/-- A ground presentation of one arrow. The two incidence relations
belong to N. The last field only asks the decoder to represent *ground*
sets invariant under the available displacements. In particular it does
not quantify over arbitrary subsets of A in the quotient. -/
structure Board (A B : d.Q) where
  D : W
  τ : Domain E D → d.A
  names : DefinableNames d.code τ
  cover : ∀ a, d.R a A ↔ ∃ x, a = d.cl (τ x)
  encode : d.Q
  decode : d.Q
  separate : ∀ b c, d.R b B → d.R c B →
    (∀ x, Rel d.R encode b (d.cl (τ x)) ↔ Rel d.R encode c (d.cl (τ x))) → b = c
  localize : ∀ z : d.A, Local d τ z
  records : ∀ z Y, Subset E Y D →
    (∀ g, (localize z).π.CanMove d.restricted τ z g →
      ∀ x, E x.val Y → E (g x).val Y) →
    ∃ b, d.R b B ∧ ∀ x, Rel d.R decode b (d.cl (τ x)) ↔ E x.val Y

theorem code_arrow {A B : d.Q} (b : Board d A B) : Codes d.R d.zfModel A B := by
  apply codes_of_relations d.zfModel (r := b.encode) (q := b.decode)
  · intro x y hx hy hh
    exact b.separate x y hx hy (fun a => hh _ ((b.cover _).mpr ⟨a,rfl⟩))
  · intro Z _
    obtain ⟨z,rfl⟩ := d.onto Z
    obtain ⟨Y,hY,readY,inv⟩ :=
      ground_pullback d.zf d.representation b.names d.gen
        (b.localize z).moves (b.localize z).decides
    obtain ⟨x,hx,h⟩ := b.records z Y hY inv
    refine ⟨x,hx,?_⟩
    intro a ha
    obtain ⟨i,rfl⟩ := (b.cover a).mp ha
    exact (h i).trans (readY i)

/-- The data produced by the forcing construction. X is a single family in the
hereditarily symmetric quotient. The checked and copied tests share the
same forcing, interpretation, and generic filter. -/
structure Realization (S D : W) where
  X : d.Q
  family : IsFunctionOn d.R X (d.old S)
  checked : ∀ z, Nonempty (Local d (checkPoint d D) z)
  boards : ∀ s t A B, E s S → E t S → Tail E d.zf s t →
    Rel d.R X (d.old s) A → Rel d.R X (d.old t) B → Nonempty (Board d A B)

theorem reflect_tail {s t : W} (h : Tail d.R d.zfModel (d.old s) (d.old t)) :
    Tail E d.zf s t := by
  let j := inclusion d
  intro i y hi
  have hi' := (j.mem_iff _ _).mpr hi
  rw [j.map_omega d.zf d.zfModel] at hi'
  have r := h (j i) (j y) hi'
  rw [← j.map_succ d.zf d.zfModel] at r
  exact (j.rel_iff d.zf d.zfModel t i y).symm.trans
    (r.trans (j.rel_iff d.zf d.zfModel _ _ _))

theorem conclude {S D : W} (m : Monochrome E d.zf S)
    (hsd : Subset E (product d.zf S (omega d.zf)) D) (r : Realization d S D) :
    BoffaTheory.CountableShift := by
  have hc := preserve_colors d.zf d.zfModel (inclusion d)
    (noNew_of_subset (inclusion d) (no_new_of_local d _ r.checked) hsd) m
  apply shift_of_codes d.zfModel hc r.family
  intro s t A B hs ht hst ha hb
  obtain ⟨s',hs',rfl⟩ := (d.mem_old s S).mp hs
  obtain ⟨t',ht',rfl⟩ := (d.mem_old t S).mp ht
  obtain ⟨b⟩ := r.boards s' t' A B hs' ht' (reflect_tail d hst) ha hb
  exact code_arrow d b

end
end Berkeley
