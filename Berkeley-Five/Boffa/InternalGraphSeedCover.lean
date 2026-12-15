import Boffa.InternalGraphReadout
import Boffa.InternalTransitiveClosure

/-!
# An actual finite-depth cover of the copied graph's transitive closure

Four ordinary unordered-pair layers over old data, rows, vertices, and the
three graph components form an actual transitive set containing the graph
code. Thus they contain every internal membership descendant, even in an
externally ill-founded model. The depth four is a fixed external constant
coming from the displayed nested Kuratowski code; it does not enumerate or
replace any internally finite sequence by a standard list.

The final closure theorem is a bridge: any predicate containing old and row
leaves and closed under the displayed primitive operations contains the
whole seed. It does not assert that these operations have already been
encoded in the manuscript's finite evaluator.
-/

namespace Boffa.InternalGraphSeedCover

open MembershipLanguage InternalSets InternalFunctionFormulas InternalFunctions
  InternalOrdinals InternalOmega InternalTransitiveClosure InternalChoice
  InternalRankReservoir InternalFullNameDecisions InternalGenericRows
  InternalGenericVertices InternalCopiedGraph InternalGraphReadout GenericQuotient

universe u
variable {M : Type u} {E : M → M → Prop}

def PairWitness (E : M → M → Prop) (S z : M) : Prop :=
  ∃ a b : M, E a S ∧ E b S ∧ IsPair E z a b

/-- Slots `[z,S]`. -/
def pairWitnessFormula : Formula 2 :=
  ((Formula.member 1 3).and ((Formula.member 0 3).and
    (pairFormula.rename (ternaryVars 2 1 0)))).exists_.exists_

@[simp] theorem realize_pairWitnessFormula (E : M → M → Prop) (env : Fin 2 → M) :
    Realize E pairWitnessFormula env ↔ PairWitness E (env 1) (env 0) := by
  simp only [pairWitnessFormula, realize_exists, realize_and, realize_rename,
    realize_pairFormula, Realize, PairWitness]
  rfl

noncomputable def pairImage (hZF : ZFModel E) (S : M) : M :=
  Classical.choose (hZF.separation 1 pairWitnessFormula (fun _ : Fin 1 => S) (power hZF S))

theorem mem_pairImage (hZF : ZFModel E) (S z : M) :
    E z (pairImage hZF S) ↔ ∃ a b : M, E a S ∧ E b S ∧ z = pair hZF a b := by
  have hmem := Classical.choose_spec
    (hZF.separation 1 pairWitnessFormula (fun _ : Fin 1 => S) (power hZF S)) z
  change E z (pairImage hZF S) ↔ _ at hmem
  rw [realize_pairWitnessFormula] at hmem
  constructor
  · intro hz
    obtain ⟨_, a, b, ha, hb, hp⟩ := hmem.mp hz
    exact ⟨a, b, ha, hb, (isPair_iff hZF z a b).mp hp⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    apply hmem.mpr
    refine ⟨(mem_power hZF _ S).mpr ?_, a, b, ha, hb, isPair_pair hZF a b⟩
    intro x hx
    rcases (mem_pair hZF x a b).mp hx with rfl | rfl
    · exact ha
    · exact hb

noncomputable def inflate (hZF : ZFModel E) (S : M) : M :=
  binaryUnion hZF S (pairImage hZF S)

theorem mem_inflate (hZF : ZFModel E) (S z : M) :
    E z (inflate hZF S) ↔ E z S ∨ ∃ a b : M, E a S ∧ E b S ∧ z = pair hZF a b := by
  rw [inflate, mem_binaryUnion hZF z S (pairImage hZF S), mem_pairImage hZF S z]

/-- A fixed standard number of pair-construction layers. -/
noncomputable def layer (hZF : ZFModel E) (S : M) : ℕ → M
  | 0 => S
  | n + 1 => inflate hZF (layer hZF S n)

theorem layer_step_subset (hZF : ZFModel E) (S : M) (n : ℕ) :
    Subset E (layer hZF S n) (layer hZF S (n + 1)) :=
  fun x hx => (mem_inflate hZF _ x).mpr (Or.inl hx)

theorem layer_mono (hZF : ZFModel E) (S : M) {m n : ℕ} (hmn : m ≤ n) :
    Subset E (layer hZF S m) (layer hZF S n) := by
  induction hmn with
  | refl => exact fun _ h => h
  | @step n _ ih => exact fun x hx => layer_step_subset hZF S n x (ih x hx)

theorem base_subset_layer (hZF : ZFModel E) (S : M) (n : ℕ) :
    Subset E S (layer hZF S n) := layer_mono hZF S (Nat.zero_le n)

theorem pair_mem_layer (hZF : ZFModel E) {S x y : M} {n : ℕ}
    (hx : E x (layer hZF S n)) (hy : E y (layer hZF S n)) :
    E (pair hZF x y) (layer hZF S (n + 1)) :=
  (mem_inflate hZF _ _).mpr (Or.inr ⟨x, y, hx, hy, rfl⟩)

theorem orderedPair_mem_layer (hZF : ZFModel E) {S x y : M} {n : ℕ}
    (hx : E x (layer hZF S n)) (hy : E y (layer hZF S n)) :
    E (orderedPair hZF x y) (layer hZF S (n + 2)) := by
  exact pair_mem_layer hZF (pair_mem_layer hZF hx hx) (pair_mem_layer hZF hx hy)

/-- Only the fixed standard layer count is used for this external induction. -/
theorem layer_members_bound (hZF : ZFModel E) {S : M} {k n : ℕ}
    (hbase : ∀ x : M, E x S → Subset E x (layer hZF S k)) (hkn : k ≤ n) :
    ∀ m : ℕ, m ≤ n → ∀ x : M, E x (layer hZF S m) → Subset E x (layer hZF S n) := by
  intro m
  induction m with
  | zero =>
      intro _ x hx y hy
      exact layer_mono hZF S hkn y (hbase x hx y hy)
  | succ m ih =>
      intro hmn x hx y hy
      have hm : m ≤ n := Nat.le_trans (Nat.le_succ m) hmn
      rcases (mem_inflate hZF _ x).mp hx with hx | ⟨a, b, ha, hb, rfl⟩
      · exact ih hm x hx y hy
      · rcases (mem_pair hZF y a b).mp hy with rfl | rfl
        · exact layer_mono hZF S hm _ ha
        · exact layer_mono hZF S hm _ hb

theorem layer_transitive (hZF : ZFModel E) {S : M} {k n : ℕ}
    (hbase : ∀ x : M, E x S → Subset E x (layer hZF S k)) (hkn : k ≤ n) :
    Transitive E (layer hZF S n) :=
  layer_members_bound hZF hbase hkn n (Nat.le_refl n)

/-- Each layer is generated by its actual base members and unordered pairs. -/
theorem layer_closed_predicate (hZF : ZFModel E) (S : M) (P : M → Prop)
    (hbase : ∀ x : M, E x S → P x)
    (hpair : ∀ x y : M, P x → P y → P (pair hZF x y)) (n : ℕ) :
    ∀ x : M, E x (layer hZF S n) → P x := by
  induction n with
  | zero => exact hbase
  | succ n ih =>
      intro x hx
      rcases (mem_inflate hZF _ x).mp hx with hx | ⟨a, b, ha, hb, rfl⟩
      · exact ih x hx
      · exact hpair a b (ih a ha) (ih b hb)

noncomputable def base (hZF : ZFModel E) (O V R C : M) : M :=
  binaryUnion hZF O (binaryUnion hZF (union hZF V)
    (binaryUnion hZF V (insert hZF V (pair hZF R C))))

theorem mem_base (hZF : ZFModel E) (O V R C x : M) :
    E x (base hZF O V R C) ↔
      E x O ∨ E x (union hZF V) ∨ E x V ∨ x = V ∨ x = R ∨ x = C := by
  simp only [base, mem_binaryUnion, mem_insert, mem_pair]

theorem old_mem_base (hZF : ZFModel E) {O V R C x : M} (hx : E x O) :
    E x (base hZF O V R C) := (mem_base hZF O V R C x).mpr (Or.inl hx)

theorem row_mem_base (hZF : ZFModel E) {O V R C x : M} (hx : E x (union hZF V)) :
    E x (base hZF O V R C) := (mem_base hZF O V R C x).mpr (Or.inr (Or.inl hx))

theorem vertex_mem_base (hZF : ZFModel E) {O V R C x : M} (hx : E x V) :
    E x (base hZF O V R C) := (mem_base hZF O V R C x).mpr (Or.inr (Or.inr (Or.inl hx)))

theorem vertices_mem_base (hZF : ZFModel E) (O V R C : M) :
    E V (base hZF O V R C) :=
  (mem_base hZF O V R C V).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem edges_mem_base (hZF : ZFModel E) (O V R C : M) :
    E R (base hZF O V R C) :=
  (mem_base hZF O V R C R).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

theorem colors_mem_base (hZF : ZFModel E) (O V R C : M) :
    E C (base hZF O V R C) :=
  (mem_base hZF O V R C C).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

theorem base_members_bound (hZF : ZFModel E) {O V R C : M}
    (hO : Transitive E O)
    (hrows : ∀ v : M, E v V → ∀ r : M, E r v → Subset E r O)
    (hR : IsRelation E R V V) (hC : IsRelation E C V O) :
    ∀ x : M, E x (base hZF O V R C) →
      Subset E x (layer hZF (base hZF O V R C) 2) := by
  intro x hx y hy
  rcases (mem_base hZF O V R C x).mp hx with hx | hx | hx | rfl | rfl | rfl
  · exact base_subset_layer hZF _ 2 y (old_mem_base hZF (hO x hx y hy))
  · obtain ⟨v, hv, hxv⟩ := (mem_union hZF x V).mp hx
    exact base_subset_layer hZF _ 2 y (old_mem_base hZF (hrows v hv x hxv y hy))
  · exact base_subset_layer hZF _ 2 y
      (row_mem_base hZF ((mem_union hZF y V).mpr ⟨x, hx, hy⟩))
  · exact base_subset_layer hZF _ 2 y (vertex_mem_base hZF hy)
  · obtain ⟨a, ha, b, hb, hp⟩ := hR y hy
    rw [(isOrderedPair_iff hZF y a b).mp hp]
    exact orderedPair_mem_layer hZF (vertex_mem_base hZF ha) (vertex_mem_base hZF hb)
  · obtain ⟨a, ha, b, hb, hp⟩ := hC y hy
    rw [(isOrderedPair_iff hZF y a b).mp hp]
    exact orderedPair_mem_layer hZF (vertex_mem_base hZF ha) (old_mem_base hZF hb)

noncomputable def cover (hZF : ZFModel E) (O V R C : M) : M :=
  layer hZF (base hZF O V R C) 4

theorem cover_transitive (hZF : ZFModel E) {O V R C : M}
    (hO : Transitive E O)
    (hrows : ∀ v : M, E v V → ∀ r : M, E r v → Subset E r O)
    (hR : IsRelation E R V V) (hC : IsRelation E C V O) :
    Transitive E (cover hZF O V R C) :=
  layer_transitive hZF (base_members_bound hZF hO hrows hR hC) (by decide : 2 ≤ 4)

theorem graph_mem_cover (hZF : ZFModel E) (O V R C : M) :
    E (InternalGraphCopy.graphCode hZF V R C) (cover hZF O V R C) := by
  apply orderedPair_mem_layer hZF
  · exact base_subset_layer hZF _ 2 V (vertices_mem_base hZF O V R C)
  · exact orderedPair_mem_layer hZF (edges_mem_base hZF O V R C) (colors_mem_base hZF O V R C)

/-- Every actual membership descendant lies in the fixed four-layer cover. -/
theorem seed_subset_cover (hZF : ZFModel E) {O V R C : M}
    (hO : Transitive E O)
    (hrows : ∀ v : M, E v V → ∀ r : M, E r v → Subset E r O)
    (hR : IsRelation E R V V) (hC : IsRelation E C V O) :
    Subset E (transitiveClosure hZF (singleton hZF (InternalGraphCopy.graphCode hZF V R C)))
      (cover hZF O V R C) := by
  apply transitiveClosure_minimal hZF (cover_transitive hZF hO hrows hR hC)
  intro x hx
  have heq := (mem_singleton hZF x _).mp hx
  exact heq.symm ▸ graph_mem_cover hZF O V R C

section ActualCopy

variable (hZF : ZFModel E) (hAC : Choice E) (I : M)
  (G : Set (Condition hZF hAC I))
  (hG : GroundPoset.Generic (InternalManuscriptDecisions.forcing hZF hAC I) G)

local notation "F" => atomic hZF hAC I
local notation "Q" => Carrier F G hG.filter
local notation "EQ" => relation F G hG.filter
local notation "j" => InternalNoNewSubsets.embedding hZF hAC I G hG
local notation "hQ" => InternalSetNameZF.manuscript_zfModel hZF hAC I G hG

/-- A fixed actual ground set of all ordinal and color constituents. -/
noncomputable def oldData (L : M) : M :=
  transitiveClosure hZF (binaryUnion hZF (kappa hZF hAC) L)

theorem oldData_transitive (L : M) : Transitive E (oldData hZF hAC L) :=
  transitiveClosure_transitive hZF _

theorem kappa_subset_oldData (L : M) : Subset E (kappa hZF hAC) (oldData hZF hAC L) :=
  fun x hx => subset_transitiveClosure hZF _ x
    ((mem_binaryUnion hZF x (kappa hZF hAC) L).mpr (Or.inl hx))

theorem colors_subset_oldData (L : M) : Subset E L (oldData hZF hAC L) :=
  fun x hx => subset_transitiveClosure hZF _ x
    ((mem_binaryUnion hZF x (kappa hZF hAC) L).mpr (Or.inr hx))

/-- The manuscript's smaller old-data bound follows once its color bound
is supplied. It is not silently assumed for arbitrary ground color sets. -/
theorem oldData_subset_reservoir_union {L : M} (hL : Subset E L (reservoir hZF)) :
    Subset E (oldData hZF hAC L) (binaryUnion hZF (reservoir hZF) (kappa hZF hAC)) := by
  apply transitiveClosure_minimal hZF
  · intro x hx y hy
    rcases (mem_binaryUnion hZF x (reservoir hZF) (kappa hZF hAC)).mp hx with hx | hx
    · exact (mem_binaryUnion hZF y (reservoir hZF) (kappa hZF hAC)).mpr
        (Or.inl (reservoir_transitive hZF x hx y hy))
    · exact (mem_binaryUnion hZF y (reservoir hZF) (kappa hZF hAC)).mpr
        (Or.inr ((kappa_isCardinal hZF hAC).1.1 x hx y hy))
  · intro x hx
    rcases (mem_binaryUnion hZF x (kappa hZF hAC) L).mp hx with hx | hx
    · exact (mem_binaryUnion hZF x (reservoir hZF) (kappa hZF hAC)).mpr (Or.inr hx)
    · exact (mem_binaryUnion hZF x (reservoir hZF) (kappa hZF hAC)).mpr (Or.inl (hL x hx))

theorem actual_rows_old (L : M) :
    ∀ v : Q, EQ v (vertexSet hZF hAC I G hG) → ∀ r : Q, EQ r v →
      Subset EQ r (j (oldData hZF hAC L)) := by
  intro v hv r hr
  obtain ⟨x, _, rfl⟩ := (mem_vertexSet hZF hAC I G hG v).mp hv
  obtain ⟨i, _, rfl⟩ := (member_vertex hZF hAC I G hG x r).mp hr
  intro z hz
  exact ((initialEmbedding hZF hAC I G hG).subset_iff _ _).mpr
    (kappa_subset_oldData hZF hAC L) z (row_subset_kappa hZF hAC I G hG x i z hz)

theorem actual_colors_relation (C L : M) :
    IsRelation EQ (copiedColors hZF hAC I G hG C L)
      (vertexSet hZF hAC I G hG) (j (oldData hZF hAC L)) := by
  intro z hz
  obtain ⟨v, hv, c, hc, hp⟩ := copied_colors_relation hZF hAC I G hG C L z hz
  exact ⟨v, hv, c, ((initialEmbedding hZF hAC I G hG).subset_iff _ _).mpr
    (colors_subset_oldData hZF hAC L) c hc, hp⟩

theorem actual_seed_subset_cover (R C L : M) :
    Subset EQ (transitiveClosure hQ (singleton hQ (copiedGraph hZF hAC I G hG R C L)))
      (cover hQ (j (oldData hZF hAC L)) (vertexSet hZF hAC I G hG)
        (copiedEdges hZF hAC I G hG R) (copiedColors hZF hAC I G hG C L)) :=
  seed_subset_cover hQ
    ((initialEmbedding hZF hAC I G hG).map_transitive (oldData_transitive hZF hAC L))
    (actual_rows_old hZF hAC I G hG L) (copied_edges_relation hZF hAC I G hG R)
    (actual_colors_relation hZF hAC I G hG C L)

/-- This closure bridge has no induction over external model membership.
It uses only the fixed four-layer decomposition of the actual cover. -/
theorem seed_closed_predicate (R C L : M) (P : Q → Prop)
    (hgraph : P (copiedGraph hZF hAC I G hG R C L))
    (hold : ∀ z : Q, EQ z (j (oldData hZF hAC L)) → P z)
    (hrow : ∀ r : Q, EQ r (rowSet hZF hAC I G hG) → P r)
    (hpair : ∀ x y : Q, P x → P y → P (pair hQ x y))
    (hproject : ∀ (right : Bool) (x : Q), P x → P (project hQ right x))
    (hrecover : ∀ r : Q, P r → P (recover hQ (copiedGraph hZF hAC I G hG R C L) r)) :
    ∀ z : Q,
      EQ z (transitiveClosure hQ (singleton hQ (copiedGraph hZF hAC I G hG R C L))) → P z := by
  have hV : P (vertexSet hZF hAC I G hG) := by
    simpa only [graph_first] using hproject false _ hgraph
  have hR : P (copiedEdges hZF hAC I G hG R) := by
    simpa only [graph_edges] using hproject false _ (hproject true _ hgraph)
  have hC : P (copiedColors hZF hAC I G hG C L) := by
    simpa only [graph_colors] using hproject true _ (hproject true _ hgraph)
  have hv : ∀ v : Q, EQ v (vertexSet hZF hAC I G hG) → P v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := (mem_vertexSet hZF hAC I G hG v).mp hv
    obtain ⟨r, hr⟩ := vertex_nonempty hZF hAC I G hG x
    obtain ⟨i, hi, rfl⟩ := (member_vertex hZF hAC I G hG x r).mp hr
    have hp := hrecover _ (hrow _ ((mem_rowSet hZF hAC I G hG _).mpr ⟨x, i, hx, hi, rfl⟩))
    simpa only [recover_row hZF hAC I G hG R C L hx hi] using hp
  have hb : ∀ z : Q, EQ z (base hQ (j (oldData hZF hAC L))
      (vertexSet hZF hAC I G hG) (copiedEdges hZF hAC I G hG R)
      (copiedColors hZF hAC I G hG C L)) → P z := by
    intro z hz
    rcases (mem_base hQ _ _ _ _ z).mp hz with hz | hz | hz | rfl | rfl | rfl
    · exact hold z hz
    · exact hrow z hz
    · exact hv z hz
    · exact hV
    · exact hR
    · exact hC
  intro z hz
  exact layer_closed_predicate hQ _ P hb hpair 4 z
    (actual_seed_subset_cover hZF hAC I G hG R C L z hz)

end ActualCopy

end Boffa.InternalGraphSeedCover
