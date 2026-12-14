import Boffa.ConstructibleCopy
import Boffa.GraphCoding

/-!
# The actual decoder from a locally determined concrete expression

The finite support supplied to the v5 decoder is now derived by the concrete
comparison/evaluation theorem. This endpoint has no support hypothesis.
It retains the explicit local-determination condition whose derivation from
arbitrary-ground-model forcing truth and preservation is still open.
-/

namespace Boffa.LocalDecoder

universe u v

abbrev Vertex := RecordCollection.Vertex.{u}
abbrev Color := IndexedGraph.Color IndexedGraph.RankedLabel.{u}

theorem exists_code_of_local_determination
    {K Xi : Type (u + 1)} {Index : Type v} [Countable Index]
    (κ : Cardinal.{u + 1}) (hκ : Cardinal.aleph0 ≤ κ) (hcarrier : κ ≤ Cardinal.mk K)
    (indexCode : Xi → ZFSet.{u + 1}) (label : Color.{u} → ZFSet.{u + 1})
    (p : SmallBits κ ((Vertex.{u} × K) × Xi))
    (D : Index → SmallBits κ ((Vertex.{u} × K) × Xi) → Prop)
    (hdense : ∀ i, SmallBits.Dense (D i))
    (t : ConstructibleCopy.Term K indexCode (fun x : Vertex.{u} => label (StagedGraph.color x)))
    (v : IndexedGraph.Index) (Y : Set (GraphCoding.X.{u} v))
    (determines : ∀ G, CountableGeneric.IsFilterFamily G → SupportComparison.Meets D G →
      p ∈ G → ∀ xs, CopyNames.tupleValue indexCode G xs ∈
        ConstructibleCopy.value indexCode (fun x => label (StagedGraph.color x))
          StagedGraph.Adj G t ↔ xs ∈ GraphCoding.toRaw '' Y) :
    ∃ code : GraphCoding.X.{u} (IndexedGraph.tailIndex v), GraphCoding.decode v code = Y := by
  classical
  have hs := ConstructibleCopy.list_supported_of_local_determination κ hκ hcarrier
    indexCode StagedGraph.color label StagedGraph.Adj p D hdense t
    (GraphCoding.toRaw '' Y) determines
  exact GraphCoding.exists_decode_of_supported v
    ((FiniteEvaluation.support t).toList.map Prod.fst) Y hs

end Boffa.LocalDecoder
