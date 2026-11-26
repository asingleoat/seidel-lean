import Seidel.Refinement.MapConstruction
import Seidel.Refinement.MapTable
import Seidel.Refinement.MapRam
import Seidel.RandomizedTriangulation

namespace Seidel.Refinement

variable {A B : Type} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
  [Field B] [LinearOrder B] [IsStrictOrderedRing B]

/-- A complete phased run and its final stage return the same vertex triples
before and after interpreting the coordinates in the larger field. -/
theorem map_triangulatePhased (f : A →+*o B) (P : Polygon A) (simple : (mapPolygon f P).Simple)
    (phases : List Nat) {order : List P.Index} (perm : (order.map P.edge).Perm P.edges)
    (total : phases.sum = order.length) :
    Barish.triangulatePhased (mapPolygon f P) phases (order.map (mapIndex f P)) =
      Barish.triangulatePhased P phases order := by
  let Q := mapPolygon f P
  let mappedOrder := order.map (mapIndex f P)
  have sourceSimple := simple_of_mapPolygon f P simple
  have mappedPerm : (mappedOrder.map Q.edge).Perm Q.edges := by
    simpa only [Q, mappedOrder, mapPolygon_edges, List.map_map, Function.comp_def, mapPolygon_edge] using
      perm.map (mapSegment f)
  have mappedTotal : phases.sum = mappedOrder.length := by simpa only [mappedOrder, List.length_map] using total
  obtain ⟨m, built, raw, verified, _⟩ := P.trapezoidateIndexed_prefix_correct sourceSimple perm order.length
  obtain ⟨n, mappedBuilt, mappedRaw, mappedVerified, _⟩ :=
    Q.trapezoidateIndexed_prefix_correct simple mappedPerm mappedOrder.length
  rw [List.take_length] at built raw mappedBuilt mappedRaw
  have maps : n.map = mapLinked f m.map := by
    have same := map_trapezoidate f P order
    change Q.trapezoidate mappedOrder = (P.trapezoidate order).map (mapLinked f) at same
    rw [mappedRaw, raw, Option.map_some] at same
    exact Option.some.inj same
  have tableEq := map_fastTrapTable f verified mappedVerified maps
  change Barish.triangulatePhased Q phases mappedOrder = Barish.triangulatePhased P phases order
  rw [Barish.triangulatePhased, Barish.triangulatePhased, Q.trapezoidatePhased_eq_indexed simple phases mappedPerm mappedTotal,
    P.trapezoidatePhased_eq_indexed sourceSimple phases perm total, mappedBuilt, built,
    Option.bind_some, Option.bind_some, tableEq]
  exact map_runFinal f P (Barish.fastTrapTable m)

end Seidel.Refinement

namespace Seidel.Barish

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Correctness of the executable randomized driver whenever the machine
coordinates have a simple geometric interpretation. Its output is measured
against that real polygon, and its arithmetic runs entirely in `K`. -/
theorem triangulateSeidel_correct_of_embedding (f : K →+*o ℝ) (P : Polygon K)
    (simple : (Refinement.mapPolygon f P).Simple) {result : Option (List Chazelle.Polygon.Triangle)}
    (mem : result ∈ triangulateSeidel P (fun k => List.finRange (k + 2))) :
    ∃ triangles, result = some triangles ∧ (polygon (Refinement.mapPolygon f P)).Triangulates triangles := by
  open Refinement in
  let schedule := logarithmicPhaseSizes P.vertices.size
  change result ∈ (P.drawEdgeOrder (fun k => List.finRange (k + 2))).flatMap
    (fun order => [triangulatePhased P schedule order]) at mem
  obtain ⟨order, drawn, item⟩ := List.mem_flatMap.mp mem
  have admissible := List.mem_permutations.mp (P.drawEdgeOrder_uniform.mem_iff.mp drawn)
  have perm : (order.map P.edge).Perm P.edges := by
    simpa only [Polygon.edges, List.ofFn_eq_map] using admissible.map P.edge
  have length : order.length = P.vertices.size := by simpa using admissible.length_eq
  have total : schedule.sum = order.length := by simp [schedule, logarithmicPhaseSizes_sum, length]
  have agrees := Refinement.map_triangulatePhased f P simple schedule perm total
  let Q := Refinement.mapPolygon f P
  have mappedPerm : ((order.map (Refinement.mapIndex f P)).map Q.edge).Perm Q.edges := by
    simpa only [Q, Refinement.mapPolygon_edges, List.map_map, Function.comp_def, Refinement.mapPolygon_edge] using
      perm.map (Refinement.mapSegment f)
  have mappedTotal : schedule.sum = (order.map (Refinement.mapIndex f P)).length := by simpa using total
  obtain ⟨triangles, output, geometry⟩ := triangulatePhased_correct Q simple schedule mappedPerm mappedTotal
  exact ⟨triangles, (List.mem_singleton.mp item).trans (agrees.symm.trans output), geometry⟩

end Seidel.Barish
