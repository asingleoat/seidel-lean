import Seidel.IEEE.GuardedGraphPhases
import Seidel.PolygonDomain

namespace Seidel.IEEE.Binary64

open Chazelle.Final (TrapTable TrapRec)

/-- Each ring is given without a duplicated closing vertex. Either winding
is accepted independently for each ring. -/
structure PolygonRings where
  outer : Array (Point Float)
  holes : List (Array (Point Float)) := []

namespace PolygonRings

def points (r : PolygonRings) : Array (Point Float) :=
  r.holes.foldl (· ++ ·) r.outer

def ringSizes (r : PolygonRings) : List Nat :=
  r.outer.size :: r.holes.map Array.size

def blocks (r : PolygonRings) : List GuardedMap.RingBlock :=
  GuardedMap.ringBlocks 0 r.ringSizes

noncomputable def model (r : PolygonRings) : PolygonDomain :=
  ⟨GuardedSweep.original r.outer, r.holes.map GuardedSweep.original⟩

end PolygonRings

/-- Preprocessing keeps the global vertex and edge IDs in ring order.
Each left-side flag says whether the domain is to the left of a directed edge. -/
structure GuardedDomain where
  sweep : GuardedSweep
  successor : Array Nat
  interiorLeft : Array Bool
  holeCount : Nat

namespace GuardedDomain

def minimum (p : Array (Point Float)) : Option Nat :=
  (List.range p.size).foldlM
    (fun low i => (GuardedMap.heightLess p i low).map fun b => if b then i else low) 0

def winding (p : Array (Point Float)) : Option Ordering := do
  if p.size < 3 then none else do
    let low ← minimum p
    let a ← p[(low + p.size - 1) % p.size]?
    let b ← p[low]?
    let c ← p[GuardedMap.nextVertex p.size low]?
    guardedOrientation a b c

private def appendRing (state : Array Nat × Array Bool) (p : Array (Point Float))
    (outer : Bool) : Option (Array Nat × Array Bool) := do
  let sign ← winding p
  let offset := state.1.size
  let next := (List.range p.size).toArray.map fun i => offset + GuardedMap.nextVertex p.size i
  return (state.1 ++ next, state.2 ++ Array.replicate p.size ((sign == .gt) == outer))

/-- Certify every ring winding and all sweep heights. A hole reverses the
interior side of its ring. Its supplied vertex order can have either winding. -/
def prepare (r : PolygonRings) : Option GuardedDomain := do
  let sweep ← prepareSweep r.points
  let outer ← appendRing (#[], #[]) r.outer true
  let (successor, interiorLeft) ← r.holes.foldlM (fun state p => appendRing state p false) outer
  return ⟨sweep, successor, interiorLeft, r.holes.length⟩

def record (d : GuardedDomain) (c : GuardedCell) : Option (Option TrapRec) := do
  let (some l, some r, some t, some b) := (c.left, c.right, c.top, c.bottom)
    | return none
  let next ← d.successor[l]?
  let left ← d.interiorLeft[l]?
  let up ← GuardedMap.heightLess d.sweep.points l next
  return if up == left then none else some ⟨l, r, t, b⟩

/-- Select the bounded cells on the domain side of their left support. -/
def table (d : GuardedDomain) (m : GuardedMap) : Option TrapTable := do
  let rev ← (List.range m.nodes.size).foldlM (fun acc id => do
    let some c := m.cell id | return acc
    let row ← d.record c
    return row.toList ++ acc) []
  return rev.reverse

end GuardedDomain

end Seidel.IEEE.Binary64
