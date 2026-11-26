import Seidel.Shuffle
import Seidel.IEEE.GuardedMap
import Seidel.IEEE.GuardedSweep
import Seidel.IEEE.GuardedFinal

namespace Seidel.IEEE.Binary64

open Chazelle.Polygon (Triangle)

section Executable

variable {M : Type → Type} [Monad M]

/-- Prepare raw binary64 input using only native floats and word keys. -/
def prepareInput (vertices : Array RawPoint) : Option GuardedSweep :=
  prepareSweep (vertices.map fun v => ⟨Float.ofBits v.x, Float.ofBits v.y⟩)

/-- Triangulate with an explicit edge permutation. All geometric decisions
must be certified by binary64 intervals or by vertex and edge identity. -/
def triangulatePreparedOrder (s : GuardedSweep) (order : List Nat) : Option (List Triangle) := do
  let map ← GuardedMap.build s.points s.boxes order
  let table ← map.table s.points s.lowest
  guardedFinishBoxes s.boxes table

def triangulatePrepared (s : GuardedSweep) (draw : (k : Nat) → M (Fin (k + 2))) :
    M (Option (List Triangle)) := do
  let order ← Shuffle.generate draw (List.range s.points.size).toArray
  return triangulatePreparedOrder s order.toList

/-- Run the phased Seidel algorithm on finite binary64 vertices. The run
declines if it cannot separate the sweep heights or resolve a branch. -/
def triangulateNative (vertices : Array (Point Float)) (draw : (k : Nat) → M (Fin (k + 2))) :
    M (Option (List Triangle)) :=
  match prepareSweep vertices with
  | some s => triangulatePrepared s draw
  | none => pure none

def triangulate (vertices : Array RawPoint) (draw : (k : Nat) → M (Fin (k + 2))) :
    M (Option (List Triangle)) :=
  match prepareInput vertices with
  | some s => triangulatePrepared s draw
  | none => pure none

end Executable

end Seidel.IEEE.Binary64
