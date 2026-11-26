import Seidel.DivisionFree.Predicates
import Seidel.ReadOnlyThread

namespace Seidel.DivisionFree

open LinkedMap (SweepDir)
open private LinkedMap.walkThread from Seidel.Neighbors
open private LinkedMap.SweepDir.walkTo LinkedMap.SweepDir.adj from Seidel.ReadOnlyThread

variable {A : Type} [Ring A] [LinearOrder A]

private def nextCell (d : SweepDir) (m : LinkedMap A) (id : CellId) (s : Segment A)
    (y : A) : Option CellId := do
  let ls ← m.links[id]?
  (LinkedMap.SweepDir.adj d ls).find? fun j => match m.history.cell? j with
    | some c => insideSlice c s y
    | none => false

private def walkThread (m : LinkedMap A) (s : Segment A) (id : CellId) :
    Nat → Option (List (CellId × Trapezoid A))
  | 0 => none
  | fuel + 1 => do
    let c ← m.history.cell? id
    let top ← c.top
    if top.y = s.upper.y then
      some [(id, c)]
    else if top.y < s.upper.y then
      let next ← nextCell .up m id s top.y
      let rest ← walkThread m s next fuel
      some ((id, c) :: rest)
    else none

/-- The insertion walk returns the consecutive cells cut by the segment. -/
def findThreadFrom (m : LinkedMap A) (s : Segment A) (id : CellId) :
    Option (List (CellId × Trapezoid A)) :=
  walkThread m s id m.history.nodes.size

private def walkTo (d : SweepDir) (m : LinkedMap A) (s : Segment A) :
    Nat → CellId → Nat → Option (CellId × Nat)
  | 0, _, _ => none
  | fuel + 1, id, count => do
    let c ← m.history.cell? id
    match d.crossingWall s c with
    | none => return (id, count + 1)
    | some p =>
      let next ← nextCell d m id s p.y
      walkTo d m s fuel next (count + 1)

/-- Read-only traversal used for retracing the polygon at a phase boundary.
The second component includes the destination cell. -/
def readOnlyThread (d : SweepDir) (m : LinkedMap A) (s : Segment A) (id : CellId) :
    Option (CellId × Nat) :=
  walkTo d m s m.history.nodes.size id 0

private def connectIfShared (history : TrapezoidMap A) (links : Array NeighborLinks)
    (lower upper : CellId) : Array NeighborLinks :=
  match history.cell? lower, history.cell? upper with
  | some a, some b =>
    if lower != upper && sharesWallAbove a b then
      let links := links.modify lower fun ns => { ns with above := LinkedMap.addLink upper ns.above }
      links.modify upper fun ns => { ns with below := LinkedMap.addLink lower ns.below }
    else links
  | _, _ => links

private def repairEdge (history : TrapezoidMap A) (links : Array NeighborLinks)
    (lower upper : CellId) : Array NeighborLinks :=
  let links := links.modify lower fun ns => { ns with above := ns.above.erase upper }
  let links := links.modify upper fun ns => { ns with below := ns.below.erase lower }
  (LinkedMap.liveSuccessors history lower).foldl (fun links a =>
    (LinkedMap.liveSuccessors history upper).foldl (fun links b => connectIfShared history links a b) links) links

/-- Cut the thread, coalesce runs, and repair only the incident neighbor links. -/
def cutThread (m : LinkedMap A) (s : Segment A) (rows : List (CellId × Trapezoid A)) : LinkedMap A :=
  let affected := rows.map fun (id, _) => (id, m.links[id]?.getD {})
  let history := m.history.applyThread s rows
  let links := (List.range (history.nodes.size - m.links.size)).foldl
    (fun links _ => links.push {}) m.links
  let links := affected.foldl (fun links (id, old) =>
    let links := old.below.foldl (fun links i => repairEdge history links i id) links
    let links := old.above.foldl (fun links i => repairEdge history links id i) links
    links.setIfInBounds id {}) links
  ⟨history, links⟩

variable {B : Type} [Field B] [LinearOrder B] [IsStrictOrderedRing B] (f : Embedding A B)

private theorem map_nextCell (d : SweepDir) (m : LinkedMap A) (id : CellId) (s : Segment A)
    (y : A) : d.nextCell (mapLinked f m) id (f y) ((mapSegment f s).xAt (f y)) =
      nextCell d m id s y := by
  unfold SweepDir.nextCell nextCell
  simp only [mapLinked_links, mapLinked_history, mapHistory_cell]
  congr 1
  funext ls
  congr 1
  funext j
  cases h : m.history.cell? j <;> simp [map_insideSlice f]

private theorem map_nextAbove (m : LinkedMap A) (id : CellId) (s : Segment A) (y : A) :
    (mapLinked f m).nextAbove id (f y) ((mapSegment f s).xAt (f y)) =
      nextCell .up m id s y := by
  unfold LinkedMap.nextAbove nextCell
  simp only [mapLinked_links, mapLinked_history, mapHistory_cell]
  congr 1
  funext ls
  congr 1
  funext n
  cases h : m.history.cell? n <;> simp [map_insideSlice f]

private theorem bindSome {α β : Type} (x : α) (k : α → Option β) :
    (some x >>= k) = k x := rfl

private theorem bindNone {α β : Type} (k : α → Option β) :
    (none >>= k) = none := rfl

private theorem map_walkThread (m : LinkedMap A) (s : Segment A) (id : CellId) (fuel : Nat) :
    LinkedMap.walkThread (mapLinked f m) (mapSegment f s) id fuel =
      (walkThread m s id fuel).map (List.map (mapRow f)) := by
  induction fuel generalizing id with
  | zero => rfl
  | succ k ih =>
    cases hc : m.history.cell? id with
    | none => simp [LinkedMap.walkThread, walkThread, hc]
    | some c =>
      cases ht : c.top with
      | none => simp [LinkedMap.walkThread, walkThread, hc, ht]
      | some p =>
        simp only [LinkedMap.walkThread, walkThread, mapLinked_history, mapHistory_cell, hc, Option.map_some,
          bindSome, mapCell_top, ht, mapPoint_y, mapSegment_upper, scalar_eq, scalar_lt,
          map_nextAbove, ih]
        split_ifs <;> try rfl
        cases hn : nextCell .up m id s p.y <;> simp [Option.bind]
        rename_i n
        cases walkThread m s n k <;> rfl

theorem map_findThreadFrom (m : LinkedMap A) (s : Segment A) (id : CellId) :
    (mapLinked f m).findThreadFrom (mapSegment f s) id =
      (findThreadFrom m s id).map (List.map (mapRow f)) := by
  simpa only [LinkedMap.findThreadFrom, findThreadFrom, mapLinked_history, mapHistory_size] using
    map_walkThread f m s id m.history.nodes.size

omit [IsStrictOrderedRing B] in
private theorem map_crossingWall (d : SweepDir) (s : Segment A) (c : Trapezoid A) :
    d.crossingWall (mapSegment f s) (mapCell f c) = (d.crossingWall s c).map (mapPoint f) := by
  cases d with
  | up =>
    cases h : c.top with
    | none => simp [SweepDir.crossingWall, SweepDir.exitWall, h]
    | some p =>
      by_cases below : p.y < s.upper.y <;>
        simp [SweepDir.crossingWall, SweepDir.exitWall, SweepDir.level, SweepDir.finish, h, below, Option.bind]
  | down =>
    cases h : c.bottom with
    | none => simp [SweepDir.crossingWall, SweepDir.exitWall, h]
    | some p =>
      by_cases below : -p.y < -s.lower.y <;>
        simp only [SweepDir.crossingWall, SweepDir.exitWall, SweepDir.level, SweepDir.finish,
          mapCell_bottom, h, Option.map_some, bindSome, mapPoint_y, mapSegment_lower,
          ← map_neg, scalar_lt, below, ite_true, ite_false, Option.map_none]

private theorem map_walkTo (d : SweepDir) (m : LinkedMap A) (s : Segment A)
    (fuel id count : Nat) :
    LinkedMap.SweepDir.walkTo d (mapLinked f m) (mapSegment f s) fuel id count =
      walkTo d m s fuel id count := by
  induction fuel generalizing id count with
  | zero => rfl
  | succ k ih =>
    cases hc : m.history.cell? id with
    | none => simp [LinkedMap.SweepDir.walkTo, walkTo, hc]
    | some c =>
      simp only [LinkedMap.SweepDir.walkTo, walkTo, mapLinked_history, mapHistory_cell, hc, Option.map_some,
        bindSome, map_crossingWall]
      cases cross : d.crossingWall s c with
      | none => rfl
      | some p =>
        simp only [Option.map_some, mapPoint_y, map_nextCell, ih]

theorem map_readOnlyThread (d : SweepDir) (m : LinkedMap A) (s : Segment A) (id : CellId) :
    d.readOnlyThread (mapLinked f m) (mapSegment f s) id = readOnlyThread d m s id := by
  simpa only [SweepDir.readOnlyThread, readOnlyThread, mapLinked_history, mapHistory_size] using
    map_walkTo f d m s m.history.nodes.size id 0

omit [IsStrictOrderedRing B] in
private theorem map_liveSuccessors (h : TrapezoidMap A) (id : CellId) :
    LinkedMap.liveSuccessors (mapHistory f h) id = LinkedMap.liveSuccessors h id := by
  simp only [LinkedMap.liveSuccessors, mapHistory_nodes, Array.getElem?_map]
  cases h.nodes[id]? with
  | none => rfl
  | some n => cases n <;> rfl

private theorem map_connectIfShared (h : TrapezoidMap A) (ls : Array NeighborLinks) (i j : CellId) :
    LinkedMap.connectIfShared (mapHistory f h) ls i j = connectIfShared h ls i j := by
  cases hi : h.cell? i <;> cases hj : h.cell? j <;>
    simp [LinkedMap.connectIfShared, connectIfShared, hi, hj, map_sharesWallAbove f]

private theorem map_repairEdge (h : TrapezoidMap A) (ls : Array NeighborLinks) (i j : CellId) :
    LinkedMap.repairEdge (mapHistory f h) ls i j = repairEdge h ls i j := by
  simp only [LinkedMap.repairEdge, repairEdge, map_liveSuccessors, map_connectIfShared f]

theorem map_cutThread (m : LinkedMap A) (s : Segment A) (rows : List (CellId × Trapezoid A)) :
    (mapLinked f m).cutThread (mapSegment f s) (rows.map (mapRow f)) =
      mapLinked f (cutThread m s rows) := by
  simp only [LinkedMap.cutThread, cutThread, mapLinked_history, mapLinked_links, map_applyThread,
    mapHistory_size, map_repairEdge, List.map_map, Function.comp_def, mapRow]
  rfl

end Seidel.DivisionFree
