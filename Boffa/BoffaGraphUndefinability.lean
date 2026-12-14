import Boffa.BoffaDiagonal

namespace Boffa.BoffaTheory

open MembershipLanguage (MembershipIso ZFModel extend)
open InternalFunctionFormulas (Rel realize_relAt relAt)
open InternalFunctions (params2)
open ScottCardinals (ShiftModel)

universe u
variable {M : Type u} {E : M → M → Prop}

/-- In the diagonal formula, replace the automorphism atom with a pure
formula whose first two free slots specify its graph. The remaining slots
are parameters for that graph formula. -/
private def diagonalWithGraph {n : ℕ} (graph : MembershipLanguage.Formula ((n + 1) + 1)) :
    MembershipLanguage.Formula ((n + 1) + 1) :=
  ((graph.rename (Fin.cases 2 (Fin.cases 1 (fun i => i.succ.succ.succ.succ)))).and
    ((relAt 3 1 0).and (MembershipLanguage.Formula.member 2 0).neg)).exists_.exists_

private theorem diagonalWithGraph_spec {n : ℕ}
    (graph : MembershipLanguage.Formula ((n + 1) + 1)) (env : Fin n → M) (a f : M) :
    MembershipLanguage.Realize E (diagonalWithGraph graph) (extend a (extend f env)) ↔
      ∃ b y, MembershipLanguage.Realize E graph (extend a (extend b env)) ∧
        Rel E f b y ∧ ¬ E a y := by
  simp only [diagonalWithGraph, MembershipLanguage.realize_exists, MembershipLanguage.realize_and,
    MembershipLanguage.realize_rename, realize_relAt, MembershipLanguage.realize_neg,
    MembershipLanguage.Realize]
  refine exists_congr fun b => exists_congr fun y => ?_
  have hv :
      (fun i : Fin ((n + 1) + 1) =>
        extend y (extend b (extend a (extend f env)))
          (Fin.cases 2 (Fin.cases 1 (fun k => k.succ.succ.succ.succ)) i)) =
        extend a (extend b env) := by
    funext i
    refine Fin.cases rfl (fun k => ?_) i
    exact Fin.cases rfl (fun _ => rfl) k
  rw [hv]
  rfl

/-- There is an internal set on which the shifting automorphism's graph
cannot be defined by any pure membership formula, even with parameters. -/
theorem exists_graph_undefinability_domain (hz : ZFModel E) (j : MembershipIso E E)
    (hshift : ShiftModel E j) :
    ∃ x : M, ∀ (n : ℕ) (graph : MembershipLanguage.Formula ((n + 1) + 1)) (env : Fin n → M),
      ¬ (∀ a : M, E a x → ∀ b : M,
        MembershipLanguage.Realize E graph (extend a (extend b env)) ↔ j.toEquiv a = b) := by
  obtain ⟨e, _⟩ := hz.empty_set
  obtain ⟨x, f, hno⟩ := diagonal_separation_fails hz j hshift (fun _ => e)
  refine ⟨x, fun n graph env hgraph => hno ?_⟩
  obtain ⟨d, hd⟩ := hz.separation (n + 1) (diagonalWithGraph graph) (extend f env) x
  refine ⟨d, fun a => (hd a).trans ?_⟩
  apply and_congr_right
  intro ha
  rw [diagonalWithGraph_spec, diagonalFormula_spec]
  constructor
  · rintro ⟨b, y, hb, hrel, hny⟩
    have hab := (hgraph a ha b).mp hb
    exact ⟨y, hab.symm ▸ hrel, hny⟩
  · rintro ⟨y, hrel, hny⟩
    exact ⟨j.toEquiv a, y, (hgraph a ha _).mpr rfl, hrel, hny⟩

/-- The graph restriction to some internal set is absent from the model. -/
theorem exists_unrepresented_graph_restriction (hz : ZFModel E) (j : MembershipIso E E)
    (hshift : ShiftModel E j) :
    ∃ x : M, ¬ ∃ g : M, ∀ a : M, E a x → ∀ b : M, Rel E g a b ↔ j.toEquiv a = b := by
  obtain ⟨x, hx⟩ := exists_graph_undefinability_domain hz j hshift
  refine ⟨x, ?_⟩
  rintro ⟨g, hg⟩
  apply hx 1 (relAt 2 0 1) (extend g Fin.elim0)
  intro a ha b
  exact (realize_relAt E 2 0 1 _).trans (hg a ha b)

end Boffa.BoffaTheory
