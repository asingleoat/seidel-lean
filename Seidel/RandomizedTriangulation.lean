import Seidel.RandomizedBuild
import Seidel.FinalStage

namespace Seidel.Barish

open Chazelle.Polygon (Triangle)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Run the cached construction, then triangulate the resulting map. -/
def triangulatePhased (P : Polygon K) (phases : List Nat) (order : List P.Index) : Option (List Triangle) :=
  (P.trapezoidatePhased phases order).bind (fun map => runFinal P (fastTrapTable map))

/-- Use a bounded-draw source for Fisher–Yates and run phased triangulation. -/
def triangulateRandomized {M : Type → Type} [Monad M] (P : Polygon K)
    (draw : (n : Nat) → M (Fin (n + 2))) (phases : List Nat) : M (Option (List Triangle)) := do
  let order ← P.drawEdgeOrder draw
  return triangulatePhased P phases order

/-- Each admissible phase schedule and edge order yields a conforming
triangulation of the closed input polygon. -/
theorem triangulatePhased_correct (P : Polygon ℝ) (simple : P.Simple) (phases : List Nat)
    {order : List P.Index} (perm : (order.map P.edge).Perm P.edges) (total : phases.sum = order.length) :
    ∃ triangles, triangulatePhased P phases order = some triangles ∧ (polygon P).Triangulates triangles := by
  rw [triangulatePhased, P.trapezoidatePhased_eq_indexed simple phases perm total]
  exact triangulate_correct P simple perm

/-- Every random outcome in the independent bounded-draw ensemble is a
conforming triangulation. Its order is uniform before construction. -/
theorem triangulateRandomized_correct (P : Polygon ℝ) (simple : P.Simple) (phases : List Nat)
    (total : phases.sum = P.vertices.size) {result : Option (List Triangle)}
    (mem : result ∈ triangulateRandomized P (fun n => List.finRange (n + 2)) phases) :
    ∃ triangles, result = some triangles ∧ (polygon P).Triangulates triangles := by
  change result ∈ (P.drawEdgeOrder (fun n => List.finRange (n + 2))).flatMap (fun order =>
    [triangulatePhased P phases order]) at mem
  obtain ⟨order, generated, item⟩ := List.mem_flatMap.mp mem
  have goodOrder := List.mem_permutations.mp (P.drawEdgeOrder_uniform.mem_iff.mp generated)
  have edges : (order.map P.edge).Perm P.edges := by simpa [Polygon.edges, List.ofFn_eq_map] using goodOrder.map P.edge
  have length : order.length = P.vertices.size := by simpa using goodOrder.length_eq
  rw [List.mem_singleton.mp item]
  exact triangulatePhased_correct P simple phases edges (total.trans length.symm)

/-- Seidel's randomized construction with its computed logarithmic phase schedule. -/
def triangulateSeidel {M : Type → Type} [Monad M] (P : Polygon K)
    (draw : (n : Nat) → M (Fin (n + 2))) : M (Option (List Triangle)) :=
  triangulateRandomized P draw (logarithmicPhaseSizes P.vertices.size)

theorem triangulateSeidel_correct (P : Polygon ℝ) (simple : P.Simple) {result : Option (List Triangle)}
    (mem : result ∈ triangulateSeidel P (fun n => List.finRange (n + 2))) :
    ∃ triangles, result = some triangles ∧ (polygon P).Triangulates triangles :=
  triangulateRandomized_correct P simple _ (logarithmicPhaseSizes_sum _) mem

end Seidel.Barish
