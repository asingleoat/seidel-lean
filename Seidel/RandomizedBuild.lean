import Seidel.PhasedBuild
import Seidel.Shuffle
import Seidel.PhaseSchedule
import Mathlib.Data.List.FinRange

namespace Seidel.Polygon

variable {K : Type} [Field K] [LinearOrder K] (P : Polygon K)

/-- Generate a random insertion order by drawing bounded indices and
swapping original edge IDs in the array. -/
def drawEdgeOrder {M : Type → Type} [Monad M] (draw : (n : Nat) → M (Fin (n + 2))) : M (List P.Index) := do
  let shuffled ← Shuffle.generate draw (List.finRange P.vertices.size).toArray
  return shuffled.toList

omit [Field K] in
theorem drawEdgeOrder_uniform :
    (P.drawEdgeOrder (fun n => List.finRange (n + 2))).Perm (List.finRange P.vertices.size).permutations := by
  simpa [drawEdgeOrder, List.bind_eq_flatMap, List.map_eq_flatMap] using
    Shuffle.generate_uniform (List.finRange P.vertices.size).toArray (by simp [List.nodup_finRange])

omit [Field K] in
theorem drawEdges_uniform :
    ((P.drawEdgeOrder (fun n => List.finRange (n + 2))).map (List.map P.edge)).Perm P.edges.permutations := by
  simpa only [List.map_permutations, edges, List.ofFn_eq_map] using P.drawEdgeOrder_uniform.map (List.map P.edge)

end Seidel.Polygon
