import Seidel.IEEE.GuardedGraph
import Seidel.GraphPhaseSchedule
import Mathlib.Data.List.Rotate

namespace Seidel.IEEE.Binary64.GuardedMap

open private anchor buckets from Seidel.IEEE.GuardedMap

structure RingBlock where
  offset : Nat
  size : Nat

def ringBlocks : Nat → List Nat → List RingBlock
  | _, [] => []
  | offset, size :: rest => ⟨offset, size⟩ :: ringBlocks (offset + size) rest

def RingBlock.indices (ring : RingBlock) : List Nat :=
  List.range' ring.offset ring.size

def RingBlock.rotate (ring : RingBlock) (first : Nat) : List Nat :=
  ring.indices.rotate (first - ring.offset)

abbrev GraphHints := Array (Option (CellId × CellId))

def initialGraphHints (n : Nat) : GraphHints := Array.replicate n (some (0, 0))

/-- Traverse a ring in successor order. At a vertex where a wall is already
open, the first cell entered by the outgoing edge comes from the wall's
incident cells. At every other vertex a preceding traversal supplies it. -/
def scanGraphRing (s : GuardedSweep) (successor : Array Nat) (edges : Array Edge) (st : State)
    (atWall : Array (List CellId)) :
    List Nat → Option CellId → GraphHints → Option GraphHints
  | [], _, result => some result
  | edge :: rest, carry, result => do
    if st.inserted[edge]?.getD false then
      scanGraphRing s successor edges st atWall rest none result
    else
      let ends ← edges[edge]?
      let toward ← successor[edge]?
      let up := ends.1 == edge
      let start ← if st.seen[edge]?.getD false then
        (anchor st.map s.points edges edge toward up (atWall[edge]?.getD [])).join
        else carry
      let last ← st.map.trace s.points edges s.boxes edge toward up st.map.nodes.size start
      let pair := if up then (last, start) else (start, last)
      scanGraphRing s successor edges st atWall rest (some last)
        (result.setIfInBounds edge (some pair))

def refreshGraphRing (s : GuardedSweep) (successor : Array Nat) (edges : Array Edge) (st : State)
    (atWall : Array (List CellId)) (prior result : GraphHints) (ring : RingBlock) : Option GraphHints := do
  let indices := ring.indices
  match indices.find? (fun e => st.inserted[e]?.getD false) with
  | some inserted =>
    scanGraphRing s successor edges st atWall (ring.rotate inserted) none result
  | none =>
    -- Keep advancing this fixed directional query from its previous sink
    -- until the first edge in this ring is inserted.
    let (upper, lower) ← (prior[ring.offset]?).join
    let edge ← edges[ring.offset]?
    let toward ← successor[ring.offset]?
    let hint := if edge.1 = ring.offset then lower else upper
    let first ← GuardedNode.locateAlong s.points st.map.nodes ring.offset toward hint
    scanGraphRing s successor edges st atWall indices (some first) result

/-- Bucket all live walls once, then refresh each connected component's
directional endpoint hints against the same map snapshot. -/
def refreshGraph (s : GuardedSweep) (successor : Array Nat) (edges : Array Edge) (st : State)
    (rings : List RingBlock) (prior : GraphHints) : Option GraphHints :=
  let atWall := buckets st.map s.points.size
  rings.foldlM (refreshGraphRing s successor edges st atWall prior) (Array.replicate s.points.size none)

def insertCachedGraph (s : GuardedSweep) (edges : Array Edge) (hints : GraphHints)
    (st : State) (edge : Nat) : Option State := do
  let (upper, lower) ← (hints[edge]?).join
  insertGraph st s edges edge upper lower

def graphPhases (s : GuardedSweep) (successor : Array Nat) (edges : Array Edge) (rings : List RingBlock) :
    List Nat → List Nat → State → GraphHints → Option GuardedMap
  | [], [], st, _ => some st.map
  | [], _ :: _, _, _ => none
  | count :: rest, order, st, hints => do
    let next ← (order.take count).foldlM (insertCachedGraph s edges hints) st
    let pending := order.drop count
    match rest with
    | [] => if pending.isEmpty then some next.map else none
    | _ :: _ =>
      let cache ← refreshGraph s successor edges next rings hints
      graphPhases s successor edges rings rest pending next cache

/-- Build the guarded map using the binary logarithmic schedule and the
boundary components' cached endpoint locations. Return the support table
used for construction so the finishing stage can reuse it. -/
def buildGraphPhased (s : GuardedSweep) (successor : Array Nat) (rings : List RingBlock)
    (order : List Nat) : Option (GuardedMap × Array Edge) := do
  let n := s.points.size
  if order.length ≠ n || s.boxes.size ≠ n then none else do
    let edges ← graphEdges s.points successor
    let map ← graphPhases s successor edges rings (graphPhaseSizes n) order (emptyGraph n)
      (initialGraphHints n)
    return (map, edges)

end Seidel.IEEE.Binary64.GuardedMap
