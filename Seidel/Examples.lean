import Seidel.CrossingInsertion
import Seidel.FinalStage
import Seidel.PolygonBuild
import Seidel.PhaseAnchors
import Seidel.RandomizedTriangulation
import Seidel.PhaseTraceCost
import Seidel.PhaseEndpointCost
import Seidel.PhaseExecution
import Seidel.LexTriangulation
import Seidel.SymbolicWall
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Basic

namespace Seidel

private def first : Segment ℚ := ⟨⟨0, 0⟩, ⟨1, 2⟩, by decide⟩

private def demo : TrapezoidMap ℚ := .insertFirst first

-- The two middle queries have height 1, where the segment has x-coordinate 1/2.
#guard demo.locate ⟨1 / 2, 5 / 2⟩ == some 2
#guard demo.locate ⟨1 / 2, -1 / 2⟩ == some 3
#guard demo.locate ⟨1 / 3, 1⟩ == some 5
#guard demo.locate ⟨2 / 3, 1⟩ == some 6

-- Outgoing rays from the same vertex enter different singleton cells.
#guard demo.locateAlongFrom 0 first.upper ⟨0, 1⟩ == some 2
#guard demo.locateAlongFrom 0 first.upper ⟨-1, -1⟩ == some 5
#guard demo.locateAlongFrom 0 first.upper ⟨0, -1⟩ == some 6

private def second : Segment ℚ := ⟨⟨2, 1⟩, ⟨2, 3⟩, by decide⟩

private def crossing : TrapezoidMap ℚ := .insertAcross first second

#guard crossing.locateUp ⟨0, -1⟩ == some 3
#guard crossing.locateUp ⟨0, 1⟩ == some 5
#guard crossing.locateUp ⟨0, 4⟩ == some 8
#guard crossing.locateUp ⟨1, 1 / 2⟩ == some 9
#guard crossing.locateUp ⟨1, 5 / 2⟩ == some 12
#guard crossing.locateUp ⟨3 / 2, 3 / 2⟩ == some 11
-- Three routes to the merged right cell, including the historical tie.
#guard crossing.locateUp ⟨3, 3 / 2⟩ == some 13
#guard crossing.locateUp ⟨3, 2⟩ == some 13
#guard crossing.locateUp ⟨3, 5 / 2⟩ == some 13
#guard (TrapezoidMap.insertAcrossByNeighbors first second).bind
  (·.locateUp ⟨3, 2⟩) == some 13

private def linkedCrossing := (LinkedMap.insertFirst first).insert second true true

#guard linkedCrossing.bind (·.history.locateUp ⟨3, 2⟩) == some 13

private def linkSnapshot (m : LinkedMap ℚ) : List (List CellId × List CellId) :=
  [3, 5, 8, 9, 11, 12, 13].map fun id =>
    let links := m.links[id]?.getD (default : NeighborLinks)
    (links.below.mergeSort (fun a b => decide (a ≤ b)),
      links.above.mergeSort (fun a b => decide (a ≤ b)))

#guard linkedCrossing.map linkSnapshot == some
  [([], [5, 9]), ([3], [12]), ([12, 13], []), ([3], [11, 13]),
    ([9], [12]), ([5, 11], [8]), ([9], [8])]

-- Read-only tracing across both walls of the singleton map.
private def traceProbe (dir : LinkedMap.SweepDir) (m : LinkedMap ℚ) (s : Segment ℚ)
    (wantedRows : Nat) : Option Bool := do
  let start ← m.history.locateAlongFrom 0 (dir.start s) (dir.vector s)
  let (dest, rows) ← dir.readOnlyThread m s start
  let root ← m.history.locateAlongFrom 0 (dir.finish s) (dir.reverse.vector s)
  return dest == root && rows == wantedRows

private def crossesTwo : Segment ℚ := ⟨⟨2, -1⟩, ⟨2, 3⟩, by decide⟩

#guard traceProbe .up (LinkedMap.insertFirst first) crossesTwo 3 == some true
#guard traceProbe .down (LinkedMap.insertFirst first) crossesTwo 3 == some true
#guard traceProbe .up LinkedMap.empty crossesTwo 1 == some true
#guard traceProbe .down LinkedMap.empty crossesTwo 1 == some true

private def liveGeometry (m : LinkedMap ℚ) : List (Trapezoid ℚ) :=
  m.history.nodes.toList.filterMap fun node => match node with | .sink c => some c | _ => none

private def triangle : Polygon ℚ where
  vertices := #[⟨0, 0⟩, ⟨2, 1⟩, ⟨0, 3⟩]
  atLeastThree := by decide
  heights := by decide

private def triangleOrders : List (List triangle.Index) :=
  let ab : triangle.Index := ⟨0, by decide⟩
  let bc : triangle.Index := ⟨1, by decide⟩
  let ac : triangle.Index := ⟨2, by decide⟩
  [[ab, ac, bc], [ab, bc, ac], [ac, ab, bc], [ac, bc, ab], [bc, ab, ac], [bc, ac, ab]]

-- Start from a shared-vertex bucket, independently of the history root.
private def anchoredProbe (present missing v : triangle.Index) (dir : LinkedMap.SweepDir)
    (wantedRows : Nat) : Option Bool := do
  let m ← triangle.trapezoidateIndexed [present]
  let s := triangle.edge missing
  let start ← m.findAnchor m.wallBuckets v (dir.vector s)
  let (dest, rows) ← dir.readOnlyThread m.map s start
  let rootStart ← m.map.history.locateAlongFrom 0 (dir.start s) (dir.vector s)
  let rootDest ← m.map.history.locateAlongFrom 0 (dir.finish s) (dir.reverse.vector s)
  return start == rootStart && dest == rootDest && rows == wantedRows

#guard anchoredProbe ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ .up 1 == some true
#guard anchoredProbe ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ .down 2 == some true

-- The inward cell is returned without crossing a wall tied with the far endpoint.
#guard (triangle.trapezoidateIndexed [⟨0, by decide⟩]).bind
  (fun m => traceProbe .down m.map (triangle.edge ⟨1, by decide⟩) 1) == some true

-- Exercise shared endpoints and compare live cell geometry for all six orders.
#guard (match triangleOrders.map triangle.trapezoidate with
  | some firstMap :: rest => rest.all fun result => match result with
    | some other => decide ((liveGeometry firstMap).Perm (liveGeometry other))
    | none => false
  | _ => false)

private def canonicalTriangles (triangles : List Chazelle.Polygon.Triangle) : List (List Nat) :=
  (triangles.map fun (a, b, c) => [a, b, c].mergeSort).mergeSort

-- Check the whole program over exact rationals in all six insertion orders.
#guard triangleOrders.all (fun order =>
  (Barish.triangulate triangle order).map canonicalTriangles == some [[0, 1, 2]])

-- The streaming sampler and the cached driver run together on all six choices.
#guard (Barish.triangulateRandomized triangle (fun n => List.finRange (n + 2)) [1, 1, 1]).map
  (Option.map canonicalTriangles) == List.replicate 6 (some [[0, 1, 2]])

#guard logarithmicPhaseSizes 64 == [1, 9, 22, 32]
#guard (Barish.triangulateSeidel triangle (fun n => List.finRange (n + 2))).map
  (Option.map canonicalTriangles) == List.replicate 6 (some [[0, 1, 2]])

private def concave : Polygon ℚ where
  vertices := #[⟨0, 0⟩, ⟨3, 1⟩, ⟨1, 2⟩, ⟨0, 4⟩]
  atLeastThree := by decide
  heights := by decide

#guard (Barish.triangulate concave [⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]).map
  canonicalTriangles == some [[0, 1, 2], [0, 2, 3]]

-- The first noninitial refresh starts from a disconnected two-edge prefix.
private def disconnectedOrder : List concave.Index := [⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]

#guard (Barish.triangulatePhased concave [2, 1, 1] disconnectedOrder).map canonicalTriangles ==
  some [[0, 1, 2], [0, 2, 3]]
#guard concave.phaseTraceRows 0 disconnectedOrder == some 0
#guard concave.phaseTraceRows 2 disconnectedOrder == some 4
#guard (concave.phaseEndpointAt 2 2 disconnectedOrder).isSome

-- The charged run reports the same thread rows and emits the same triangles.
#guard (do
  let (_, cost) ← concave.trapezoidateLogarithmicCost disconnectedOrder
  let (triangles, time, space) ← Barish.triangulateMeteredOrder concave disconnectedOrder
  return cost.insertions.rows == concave.constructionRows disconnectedOrder &&
    canonicalTriangles triangles == [[0, 1, 2], [0, 2, 3]] && time > 0 && space > 0) == some true

private def straightCorner : Polygon ℚ where
  vertices := #[⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 2⟩, ⟨0, 4⟩]
  atLeastThree := by decide
  heights := by decide

-- The straight-angle vertex is retained as a corner of nondegenerate triangles.
#guard (Barish.triangulate straightCorner (List.finRange 4)).map canonicalTriangles ==
  some [[0, 1, 3], [1, 2, 3]]

-- Axis-aligned rectangle: both horizontal sides give repeated input heights.
private def rectangle : PolygonInput ℚ where
  vertices := #[⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 2⟩, ⟨0, 2⟩]
  atLeastThree := by decide
  distinct := by decide

private def rectangleTriangulation (ts : List Chazelle.Polygon.Triangle) : Bool :=
  let corners := canonicalTriangles ts
  corners == [[0, 1, 2], [0, 2, 3]] || corners == [[0, 1, 3], [1, 2, 3]]

#guard
  let outcomes := Barish.triangulateLex rectangle (fun n => List.finRange (n + 2))
  outcomes.length == 24 && outcomes.all (fun out => out.any rectangleTriangulation)
#guard
  let outcomes := Barish.triangulateRationalLexMetered ℚ rectangle (fun n => List.finRange (n + 2))
  outcomes.length == 24 && outcomes.all (fun out => out.any fun (ts, time, space) =>
    rectangleTriangulation ts && time > 0 && space > 0)

-- A straight-angle vertex on a horizontal boundary must still be retained.
private def flatCorner : PolygonInput ℚ where
  vertices := #[⟨0, Rat.mk' (-1) 1⟩, ⟨Rat.mk' 1 2, Rat.mk' (-1) 1⟩, ⟨2, Rat.mk' (-1) 1⟩,
    ⟨2, Rat.mk' 2 3⟩, ⟨0, Rat.mk' 2 3⟩]
  atLeastThree := by decide
  distinct := by decide

private def originalArea (p : PolygonInput ℚ) (t : Chazelle.Polygon.Triangle) : ℚ :=
  let a := p.vertices[t.1]?.getD ⟨0, 0⟩
  let b := p.vertices[t.2.1]?.getD ⟨0, 0⟩
  let c := p.vertices[t.2.2]?.getD ⟨0, 0⟩
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

#guard
  let outcomes := Barish.triangulateRationalLex ℚ flatCorner (fun n => List.finRange (n + 2))
  outcomes.length == 120 && outcomes.all (fun out =>
    out.any fun ts => ts.length == 3 && ts.all (fun t => originalArea flatCorner t != 0) &&
      (canonicalTriangles ts).any (·.contains 1))

-- The unperturbed hits coincide. The symbolic comparison uses the linear coefficient.
#guard SymbolicWall.compareEdgesAt (K := ℚ)
  ⟨0, 0⟩ ⟨1, 2⟩ ⟨-1, 2⟩ ⟨0, 0⟩ ⟨1, 0⟩ == .gt

end Seidel
