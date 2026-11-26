import Seidel.IEEE.GuardedMap
import Seidel.IEEE.GuardedSweep

namespace Seidel.IEEE.Binary64.GuardedMap

/-- Edge `i` joins vertex `i` to its successor in its own boundary ring. -/
def graphEdge (points : Array (Point Float)) (successor : Array Nat) (i : Nat) :
    Option Edge := do
  let j ← successor[i]?
  if i = j then none else
    return if ← heightLess points i j then (i, j) else (j, i)

def graphEdges (points : Array (Point Float)) (successor : Array Nat) : Option (Array Edge) := do
  if successor.size ≠ points.size then none else
    return (← (List.range points.size).mapM (graphEdge points successor)).toArray

def insertGraph (st : State) (s : GuardedSweep) (edges : Array Edge)
    (edge upHint downHint : Nat) : Option State := do
  if st.inserted[edge]?.getD false then none else do
    let (lo, hi) ← edges[edge]?
    let map ← st.map.insertFrom s.points edges s.boxes edge upHint downHint
      (!st.seen[hi]?.getD false) (!st.seen[lo]?.getD false)
    return ⟨map, (st.seen.setIfInBounds lo true).setIfInBounds hi true,
      st.inserted.setIfInBounds edge true⟩

def emptyGraph (n : Nat) : State :=
  { seen := Array.replicate n false, inserted := Array.replicate n false }

/-- Build a map of disjoint boundary cycles, searching from the history root
for each inserted edge. The segment update is shared with the phased builder. -/
def buildGraph (s : GuardedSweep) (successor : Array Nat) (order : List Nat) :
    Option GuardedMap := do
  let n := s.points.size
  if order.length ≠ n || s.boxes.size ≠ n then none else do
    let edges ← graphEdges s.points successor
    let st ← order.foldlM (fun st edge => insertGraph st s edges edge 0 0) (emptyGraph n)
    return st.map

end Seidel.IEEE.Binary64.GuardedMap
