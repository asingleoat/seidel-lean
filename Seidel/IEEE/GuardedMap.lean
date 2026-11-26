import Seidel.IEEE.GuardedHistory
import Seidel.Neighbors
import Seidel.PhaseSchedule
import Seidel.TrapTable

namespace Seidel.IEEE.Binary64

/-- Sweep bounds are original vertex and edge indices. None is unbounded. -/
structure GuardedCell where
  bottom : Option Nat := none
  top : Option Nat := none
  left : Option Nat := none
  right : Option Nat := none
  deriving DecidableEq

/-- The three arrays use the same history slot IDs. Only a sink has live
cell bounds and neighbor links. -/
structure GuardedMap where
  nodes : Array GuardedNode := #[.sink]
  bounds : Array GuardedCell := #[{}]
  links : Array NeighborLinks := #[{}]

namespace GuardedMap

abbrev Edge := Nat × Nat

def nextVertex (n i : Nat) : Nat := if i + 1 < n then i + 1 else 0

def heightLess (points : Array (Point Float)) (i j : Nat) : Option Bool := do
  let a ← points[i]?
  let b ← points[j]?
  guardedHeightLess a b

/-- Endpoints are stored in sweep order even for descending boundary edges. -/
def edgeEnds (points : Array (Point Float)) (i : Nat) : Option Edge := do
  let j := nextVertex points.size i
  return if ← heightLess points i j then (i, j) else (j, i)

def cell (m : GuardedMap) (id : CellId) : Option GuardedCell :=
  match m.nodes[id]? with
  | some .sink => m.bounds[id]?
  | _ => none

private def appendCell (m : GuardedMap) (c : GuardedCell) (neighbors : NeighborLinks := {}) :
    GuardedMap :=
  ⟨m.nodes.push .sink, m.bounds.push c, m.links.push neighbors⟩

private def redirect (old new : CellId) : List CellId → List CellId :=
  List.map fun k => if k = old then new else k

def openWall (m : GuardedMap) (id vertex : Nat) : Option GuardedMap := do
  let old ← m.cell id
  let links ← m.links[id]?
  let lower := m.nodes.size
  let upper := lower + 1
  let updated := links.below.foldl (fun a j => a.modify j fun r =>
    { r with above := redirect id lower r.above }) m.links
  let updated := links.above.foldl (fun a j => a.modify j fun r =>
    { r with below := redirect id upper r.below }) updated
  let split := { m with
    nodes := m.nodes.setIfInBounds id (.wall vertex lower upper)
    links := updated.setIfInBounds id {} }
  let split := split.appendCell { old with top := some vertex } ⟨links.below, [upper]⟩
  return split.appendCell { old with bottom := some vertex } ⟨[lower], links.above⟩

private def incident (e : Edge) (v : Nat) : Bool := v == e.1 || v == e.2

def leftOf (edges : Array Edge) (boxes : Array Box) (wall : Nat) :
    Option Nat → Option Nat → Option Bool
  | some i, some j => do
    if i = j then return false
    let a ← edges[i]?
    let b ← edges[j]?
    if incident a wall && incident b wall then return false
    let q ← boxes[wall]?
    let a₁ ← boxes[a.1]?
    let a₂ ← boxes[a.2]?
    let b₁ ← boxes[b.1]?
    let b₂ ← boxes[b.2]?
    guardedWallLess a₁ a₂ b₁ b₂ q.y
  | _, _ => some true

private def andThen (first : Option Bool) (next : Unit → Option Bool) : Option Bool := do
  if ← first then next () else some false

def insideSlice (edges : Array Edge) (boxes : Array Box)
    (edge wall : Nat) (c : GuardedCell) : Option Bool :=
  andThen (leftOf edges boxes wall c.left (some edge)) fun _ =>
    leftOf edges boxes wall (some edge) c.right

private def firstInSlice (m : GuardedMap) (edges : Array Edge) (boxes : Array Box)
    (edge wall : Nat) : List CellId → Option CellId
  | [] => none
  | id :: rest => do
    match m.cell id with
    | none => firstInSlice m edges boxes edge wall rest
    | some c =>
      if ← insideSlice edges boxes edge wall c then return id
      else firstInSlice m edges boxes edge wall rest

private def nextCell (m : GuardedMap) (edges : Array Edge) (boxes : Array Box)
    (edge wall id : Nat) (up : Bool) : Option CellId := do
  let links ← m.links[id]?
  firstInSlice m edges boxes edge wall (if up then links.above else links.below)

def thread (m : GuardedMap) (points : Array (Point Float)) (edges : Array Edge)
    (boxes : Array Box) (edge finish : Nat) :
    Nat → CellId → Option (List (CellId × GuardedCell))
  | 0, _ => none
  | fuel + 1, id => do
    let c ← m.cell id
    let wall ← c.top
    if wall = finish then return [(id, c)]
    else if ← heightLess points wall finish then
      let next ← nextCell m edges boxes edge wall id true
      return (id, c) :: (← thread m points edges boxes edge finish fuel next)
    else none

def trace (m : GuardedMap) (points : Array (Point Float)) (edges : Array Edge)
    (boxes : Array Box) (edge finish : Nat) (up : Bool) :
    Nat → CellId → Option CellId
  | 0, _ => none
  | fuel + 1, id => do
    let c ← m.cell id
    match if up then c.top else c.bottom with
    | none => return id
    | some wall =>
      let decision := if up then heightLess points wall finish else heightLess points finish wall
      let crosses ← decision
      if crosses then
        let next ← nextCell m edges boxes edge wall id up
        trace m points edges boxes edge finish up fuel next
      else return id

private def cutHalf (c : GuardedCell) (edge : Nat) (left : Bool) : GuardedCell :=
  if left then { c with right := some edge } else { c with left := some edge }

private def appendHalf (m : GuardedMap) (previous : Option CellId) (c : GuardedCell) :
    GuardedMap × CellId :=
  match previous.bind m.cell with
  | some p =>
    if p.top = c.bottom ∧ p.left = c.left ∧ p.right = c.right then
      let id := previous.getD 0
      ({ m with bounds := m.bounds.setIfInBounds id { p with top := c.top } }, id)
    else (m.appendCell c, m.nodes.size)
  | none => (m.appendCell c, m.nodes.size)

private def cutPass (m : GuardedMap) (rows : List (CellId × GuardedCell)) (edge : Nat)
    (left : Bool) : GuardedMap × List CellId :=
  let (m, _, children) := rows.foldl (fun (m, previous, children) (_, c) =>
    let (next, id) := appendHalf m previous (cutHalf c edge left)
    (next, some id, id :: children)) (m, none, [])
  (m, children.reverse)

private def successors (m : GuardedMap) (id : CellId) : List CellId :=
  match m.nodes[id]? with
  | some .sink => [id]
  | some (.side _ _ l r) => [l, r]
  | _ => []

def sharesWall (edges : Array Edge) (boxes : Array Box) (a b : GuardedCell) : Option Bool :=
  match a.top, b.bottom with
  | some p, some q =>
    if p = q then
      andThen (leftOf edges boxes p a.left a.right) fun _ =>
      andThen (leftOf edges boxes p a.left b.right) fun _ =>
      andThen (leftOf edges boxes p b.left a.right) fun _ =>
      leftOf edges boxes p b.left b.right
    else some false
  | _, _ => some false

private def connect (m : GuardedMap) (edges : Array Edge) (boxes : Array Box)
    (links : Array NeighborLinks) (lo hi : CellId) : Option (Array NeighborLinks) := do
  match m.cell lo, m.cell hi with
  | some a, some b =>
    if lo ≠ hi then
      if ← sharesWall edges boxes a b then
        let links := links.modify lo fun r => { r with above := LinkedMap.addLink hi r.above }
        return links.modify hi fun r => { r with below := LinkedMap.addLink lo r.below }
    return links
  | _, _ => return links

private def repair (m : GuardedMap) (edges : Array Edge) (boxes : Array Box)
    (links : Array NeighborLinks) (lo hi : CellId) : Option (Array NeighborLinks) := do
  let links := links.modify lo fun r => { r with above := r.above.erase hi }
  let links := links.modify hi fun r => { r with below := r.below.erase lo }
  (m.successors lo).foldlM (fun links a =>
    (m.successors hi).foldlM (fun links b => connect m edges boxes links a b) links) links

def cut (m : GuardedMap) (edges : Array Edge) (boxes : Array Box)
    (edge : Nat) (ends : Edge) (rows : List (CellId × GuardedCell)) : Option GuardedMap := do
  let (next, left) := cutPass m rows edge true
  let (next, right) := cutPass next rows edge false
  let nodes := (rows.zip (left.zip right)).foldl (fun a ((id, _), l, r) =>
    a.setIfInBounds id (.side ends.1 ends.2 l r)) next.nodes
  let next := { next with nodes }
  let links ← rows.foldlM (fun links (id, _) => do
    let old ← m.links[id]?
    let links ← old.below.foldlM (fun a j => repair next edges boxes a j id) links
    let links ← old.above.foldlM (fun a j => repair next edges boxes a id j) links
    return links.setIfInBounds id {}) next.links
  return { next with links }

private def sideAlong (points : Array (Point Float)) (edges : Array Edge)
    (edge vertex toward : Nat) : Option Ordering := do
  let e ← edges[edge]?
  let a ← points[e.1]?
  let b ← points[e.2]?
  let q ← points[vertex]?
  let r ← points[toward]?
  guardedDirectionalSide a b q r (incident e vertex)

private def enters (m : GuardedMap) (points : Array (Point Float)) (edges : Array Edge)
    (vertex toward id : Nat) (up : Bool) : Option Bool := do
  let c ← m.cell id
  if (if up then c.bottom else c.top) ≠ some vertex then return false
  let left ← match c.left with
    | none => some true
    | some edge => (sideAlong points edges edge vertex toward).map (· == .lt)
  if !left then return false
  match c.right with
  | none => some true
  | some edge => (sideAlong points edges edge vertex toward).map (· == .gt)

private def anchor (m : GuardedMap) (points : Array (Point Float)) (edges : Array Edge)
    (vertex toward : Nat) (up : Bool) : List CellId → Option (Option CellId)
  | [] => some none
  | id :: rest => do
    if ← enters m points edges vertex toward id up then return some id
    else anchor m points edges vertex toward up rest

private def buckets (m : GuardedMap) (n : Nat) : Array (List CellId) :=
  (List.range m.nodes.size).foldl (fun a id =>
    match m.cell id with
    | none => a
    | some c => (c.bottom.toList ++ c.top.toList).foldl
        (fun a v => a.modify v (id :: ·)) a) (Array.replicate n [])

-- The pair is (upper hint, lower hint).
private abbrev Hints := Array (Option (CellId × CellId))

private def scanBoundary (m : GuardedMap) (points : Array (Point Float)) (edges : Array Edge)
    (boxes : Array Box) (inserted : Array Bool) (buckets : Array (List CellId)) :
    List Nat → Option CellId → Option Hints
  | [], _ => some (Array.replicate points.size none)
  | edge :: rest, carry => do
    if inserted[edge]?.getD false then
      scanBoundary m points edges boxes inserted buckets rest none
    else
      let ends ← edges[edge]?
      let up := ends.1 == edge
      let toward := nextVertex points.size edge
      let candidate ← anchor m points edges edge toward up (buckets[edge]?.getD [])
      let start ← candidate.orElse fun _ => carry
      let finish ← m.trace points edges boxes edge toward up m.nodes.size start
      let hint := if up then (finish, start) else (start, finish)
      let hints ← scanBoundary m points edges boxes inserted buckets rest (some finish)
      return hints.setIfInBounds edge (some hint)

def refresh (m : GuardedMap) (points : Array (Point Float)) (edges : Array Edge)
    (boxes : Array Box) (inserted : Array Bool) (first : Option Nat) : Option Hints := do
  let n := points.size
  match first with
  | none => return Array.replicate n (some (0, 0))
  | some first =>
    let buckets := m.buckets n
    scanBoundary m points edges boxes inserted buckets
      ((List.range n).map fun k => (first + k) % n) none

/-- State carried between insertions in a phase. -/
structure State where
  map : GuardedMap := {}
  seen : Array Bool
  inserted : Array Bool

def prepareUpper (m : GuardedMap) (points : Array (Point Float)) (ends : Edge)
    (hint : Nat) (fresh : Bool) : Option GuardedMap :=
  if fresh then do
    let id ← GuardedNode.locateAlong points m.nodes ends.2 ends.1 hint
    m.openWall id ends.2
  else some m

def prepareLower (m : GuardedMap) (points : Array (Point Float)) (ends : Edge)
    (hint : Nat) (fresh : Bool) : Option (GuardedMap × CellId) := do
  let id ← GuardedNode.locateAlong points m.nodes ends.1 ends.2 hint
  if fresh then
    let opened ← m.openWall id ends.1
    return (opened, m.nodes.size + 1)
  else return (m, id)

def insertFrom (m : GuardedMap) (points : Array (Point Float)) (edges : Array Edge)
    (boxes : Array Box) (edge upHint downHint : Nat) (upperNew lowerNew : Bool) :
    Option GuardedMap := do
  let ends ← edges[edge]?
  let m ← m.prepareUpper points ends upHint upperNew
  let (m, entry) ← m.prepareLower points ends downHint lowerNew
  let rows ← m.thread points edges boxes edge ends.2 m.nodes.size entry
  m.cut edges boxes edge ends rows

private def insert (st : State) (points : Array (Point Float)) (edges : Array Edge)
    (boxes : Array Box) (hints : Hints) (edge : Nat) : Option State := do
  if st.inserted[edge]?.getD false then none else do
    let (lo, hi) ← edges[edge]?
    let (upHint, downHint) ← (hints[edge]?).join
    let map ← st.map.insertFrom points edges boxes edge upHint downHint
      (!st.seen[hi]?.getD false) (!st.seen[lo]?.getD false)
    return ⟨map, (st.seen.setIfInBounds edge true).setIfInBounds (nextVertex points.size edge) true,
      st.inserted.setIfInBounds edge true⟩

private def phases (points : Array (Point Float)) (edges : Array Edge) (boxes : Array Box) :
    List Nat → List Nat → Option Nat → State → Option GuardedMap
  | [], [], _, st => some st.map
  | [], _ :: _, _, _ => none
  | count :: rest, remaining, first, st => do
    let hints ← st.map.refresh points edges boxes st.inserted first
    let chunk := remaining.take count
    let next ← chunk.foldlM (fun st edge => insert st points edges boxes hints edge) st
    phases points edges boxes rest (remaining.drop count)
      (chunk.getLast?.orElse fun _ => first) next

/-- Build the trapezoidal map with the same cached-boundary phase schedule
as the exact model. Endpoints, histories and links contain only indices. -/
def build (points : Array (Point Float)) (boxes : Array Box) (order : List Nat) :
    Option GuardedMap := do
  let n := points.size
  if order.length ≠ n || boxes.size ≠ n then none else do
    let edges ← (List.range n).mapM (edgeEnds points)
    phases points edges.toArray boxes (logarithmicPhaseSizes n) order none
      { seen := Array.replicate n false, inserted := Array.replicate n false }

/-- Read the interior bounded cells. The orientation of the sweep-minimum
corner gives the winding, with no area sum or arithmetic fallback. -/
def table (m : GuardedMap) (points : Array (Point Float)) (lowest : Nat) :
    Option Chazelle.Final.TrapTable := do
  let n := points.size
  let a ← points[(lowest + n - 1) % n]?
  let b ← points[lowest]?
  let c ← points[nextVertex n lowest]?
  let winding ← guardedOrientation a b c
  let records ← (List.range m.nodes.size).foldlM (fun records id => do
    let some c := m.cell id | return records
    let (some l, some r, some t, some b) := (c.left, c.right, c.top, c.bottom)
      | return records
    let up ← heightLess points l (nextVertex n l)
    if up == (winding == .gt) then return records
    else return (⟨l, r, t, b⟩ : Chazelle.Final.TrapRec) :: records) []
  return records.reverse

end GuardedMap
end Seidel.IEEE.Binary64
