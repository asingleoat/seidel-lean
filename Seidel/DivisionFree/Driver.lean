import Seidel.DivisionFree.Phases
import Seidel.DivisionFree.Table
import Seidel.DivisionFree.FinalStage
import Seidel.RandomizedTriangulation

namespace Seidel.DivisionFree

open Chazelle.Polygon (Triangle)

variable {A : Type} [Ring A] [LinearOrder A]

/-- Cached trapezoidation followed by the division-free final interpreter. -/
def triangulatePhased (P : Polygon A) (phases : List Nat) (order : List P.Index) : Option (List Triangle) :=
  (trapezoidatePhased P phases order).bind fun m => runFinal P (Barish.fastTrapTable m)

attribute [local irreducible] Barish.runFinal runFinal

private theorem map_finish {B : Type} [Field B] [LinearOrder B]
    (f : Embedding A B) (P : Polygon A) (m : P.IndexedMap) :
    Barish.runFinal (mapPolygon f P) (Barish.fastTrapTable (mapIndexed f m)) =
      runFinal P (Barish.fastTrapTable m) :=
  (congrArg (Barish.runFinal (mapPolygon f P)) (map_fastTrapTable f m)).trans
    (map_runFinal f P (Barish.fastTrapTable m))

private theorem bind_refines {α β γ : Type} (lift : α → β) (a : Option α) (b : Option β)
    (finishField : β → Option γ) (finishRing : α → Option γ) (built : b = a.map lift)
    (finish : ∀ m, finishField (lift m) = finishRing m) : b.bind finishField = a.bind finishRing := by
  rw [built, Option.bind_map]
  exact congrArg (Option.bind a) (funext finish)

theorem map_triangulatePhased {B : Type} [Field B] [LinearOrder B] [IsStrictOrderedRing B]
    (f : Embedding A B) (P : Polygon A) (phases : List Nat) (order : List P.Index) :
    Barish.triangulatePhased (mapPolygon f P) phases (order.map (mapIndex f P)) =
      triangulatePhased P phases order := by
  unfold Barish.triangulatePhased triangulatePhased
  exact bind_refines (mapIndexed f) (trapezoidatePhased P phases order)
    ((mapPolygon f P).trapezoidatePhased phases (order.map (mapIndex f P)))
    (fun m => Barish.runFinal (mapPolygon f P) (Barish.fastTrapTable m))
    (fun m => runFinal P (Barish.fastTrapTable m))
    (map_trapezoidatePhased f P phases order) (map_finish f P)

/-- The runnable driver uses bounded Fisher–Yates draws and the original
logarithmic schedule. Each arithmetic operation is supplied by the coordinate ring. -/
def triangulateSeidel {M : Type → Type} [Monad M] (P : Polygon A)
    (draw : (k : Nat) → M (Fin (k + 2))) : M (Option (List Triangle)) := do
  let order ← P.drawEdgeOrder draw
  return triangulatePhased P (logarithmicPhaseSizes P.vertices.size) order

/-- Every permutation yields a conforming triangulation when the interpreted
polygon is simple and the phase sizes sum to the number of edges. -/
theorem triangulatePhased_correct (f : Embedding A ℝ) (P : Polygon A)
    (simple : (mapPolygon f P).Simple) (phases : List Nat) {order : List P.Index}
    (perm : order.Perm (List.finRange P.vertices.size)) (total : phases.sum = order.length) :
    ∃ triangles, triangulatePhased P phases order = some triangles ∧
      (Barish.polygon (mapPolygon f P)).Triangulates triangles := by
  let Q := mapPolygon f P
  let mappedOrder := order.map (mapIndex f P)
  have ids : mappedOrder.Perm (List.finRange Q.vertices.size) := by
    simpa only [mappedOrder, Q, map_finRange] using perm.map (mapIndex f P)
  have edges : (mappedOrder.map Q.edge).Perm Q.edges := by
    simpa only [Polygon.edges, List.ofFn_eq_map] using ids.map Q.edge
  have mappedTotal : phases.sum = mappedOrder.length := by simpa [mappedOrder] using total
  obtain ⟨triangles, result, geometry⟩ := Barish.triangulatePhased_correct Q simple phases edges mappedTotal
  rw [map_triangulatePhased] at result
  exact ⟨triangles, result, geometry⟩

/-- Every outcome in the exhaustive independent bounded-draw ensemble is a
conforming triangulation. Uniformity of the input order is inherited from the
same Fisher–Yates generator used by the reference implementation. -/
theorem triangulateSeidel_correct (f : Embedding A ℝ) (P : Polygon A)
    (simple : (mapPolygon f P).Simple) {result : Option (List Triangle)}
    (mem : result ∈ triangulateSeidel P (fun k => List.finRange (k + 2))) :
    ∃ triangles, result = some triangles ∧ (Barish.polygon (mapPolygon f P)).Triangulates triangles := by
  let schedule := logarithmicPhaseSizes P.vertices.size
  change result ∈ (P.drawEdgeOrder (fun k => List.finRange (k + 2))).flatMap
    (fun order => [triangulatePhased P schedule order]) at mem
  obtain ⟨order, drawn, item⟩ := List.mem_flatMap.mp mem
  have perm := List.mem_permutations.mp (P.drawEdgeOrder_uniform.mem_iff.mp drawn)
  have length : order.length = P.vertices.size := by simpa using perm.length_eq
  have total : schedule.sum = order.length := by simp [schedule, logarithmicPhaseSizes_sum, length]
  rw [List.mem_singleton.mp item]
  exact triangulatePhased_correct f P simple schedule perm total

end Seidel.DivisionFree
