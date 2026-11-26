import Seidel.DivisionFree.Construction
import Seidel.PhasedBuild

namespace Seidel.DivisionFree

open Polygon.IndexedMap LinkedMap
open private Polygon.IndexedMap.wallIds Polygon.IndexedMap.enterBucket
  Polygon.IndexedMap.entersCell from Seidel.PhaseAnchors
open private Polygon.IndexedMap.PhaseTrace.record Polygon.IndexedMap.EdgeHints.ofTrace
  Polygon.IndexedMap.marked Polygon.IndexedMap.markInserted Polygon.IndexedMap.scanBoundary
  Polygon.IndexedMap.emptyPhaseTrace from Seidel.BoundaryTrace
open private cellForms orientationForm AffineForm AffineForm.mk AffineForm.xCoeff AffineForm.yCoeff
  AffineForm.offset AffineForm.eval AffineForm.neg from Seidel.CellGeometry

variable {A : Type} [Ring A] [LinearOrder A]

private def scanBoundary {P : Polygon A} (m : P.IndexedMap) (flags : Array Bool)
    (buckets : Array (List CellId)) : List P.Index → Option CellId → Option PhaseTrace
  | [], _ => some ⟨Array.replicate P.vertices.size none, 0⟩
  | i :: rest, carry => do
    if Polygon.IndexedMap.marked flags i then
      scanBoundary m flags buckets rest none
    else
      let dir := P.sweepDir i
      let s := P.edge i
      let start ← (m.findAnchor buckets i (dir.vector s)).orElse (fun _ => carry)
      let (dest, rows) ← readOnlyThread dir m.map s start
      let tail ← scanBoundary m flags buckets rest (some dest)
      return Polygon.IndexedMap.PhaseTrace.record tail i (Polygon.IndexedMap.EdgeHints.ofTrace dir start dest) rows

def cachePhase {P : Polygon A} (m : P.IndexedMap) (old : List P.Index) : Option PhaseTrace := do
  if old.isEmpty then return Polygon.IndexedMap.emptyPhaseTrace P
  let first ← old.head?
  scanBoundary m (Polygon.IndexedMap.markInserted old) m.wallBuckets (P.boundaryOrder first) none

variable {B : Type} [Field B] [LinearOrder B] [IsStrictOrderedRing B] (f : Embedding A B)

private def mapForm (g : AffineForm A) : AffineForm B :=
  AffineForm.mk (f (AffineForm.xCoeff g)) (f (AffineForm.yCoeff g)) (f (AffineForm.offset g))

omit [IsStrictOrderedRing B] in
private theorem map_forms (c : Trapezoid A) :
    cellForms (mapCell f c) = (cellForms c).map (mapForm f) := by
  rcases c with ⟨bottom, top, left, right⟩
  cases bottom <;> cases top <;> cases left <;> cases right <;>
    simp [mapCell, cellForms, mapForm, orientationForm, AffineForm.neg]

omit [IsStrictOrderedRing B] in
private theorem map_enters (c : Trapezoid A) (q d : Point A) :
    (mapCell f c).entersAlong (mapPoint f q) (mapPoint f d) = c.entersAlong q d := by
  unfold Trapezoid.entersAlong
  rw [map_forms, List.all_map]
  congr 1
  funext g
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, decide_eq_true_eq, mapForm, AffineForm.eval, mapPoint_x, mapPoint_y,
    ← map_mul, ← map_add, scalar_pos, scalar_eq_zero]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

omit [IsStrictOrderedRing B] in
private theorem map_anchor {P : Polygon A} (m : P.IndexedMap) (buckets : Array (List CellId))
    (v : P.Index) (d : Point A) :
    (mapIndexed f m).findAnchor buckets (mapIndex f P v) (mapPoint f d) = m.findAnchor buckets v d := by
  unfold findAnchor
  congr 1
  funext i
  unfold Polygon.IndexedMap.entersCell
  simp only [mapIndexed_map, mapLinked_history, mapHistory_cell, mapPolygon_vertex]
  cases m.map.history.cell? i <;> simp [map_enters f]

omit [IsStrictOrderedRing B] in
private theorem map_wallIds {P : Polygon A} (m : P.IndexedMap) (id : CellId) :
    Polygon.IndexedMap.wallIds (mapIndexed f m) id =
      (Polygon.IndexedMap.wallIds m id).map (mapIndex f P) := by
  cases hc : m.map.history.cell? id <;> cases hi : m.indices[id]? <;>
    simp [Polygon.IndexedMap.wallIds, Array.getElem?_map, hc, hi, Option.toList_map]

omit [IsStrictOrderedRing B] in
private theorem map_buckets {P : Polygon A} (m : P.IndexedMap) :
    (mapIndexed f m).wallBuckets = m.wallBuckets := by
  let event (e : P.Index × CellId) := (mapIndex f P e.1, e.2)
  have events : (mapIndexed f m).anchorEvents = m.anchorEvents.map event := by
    simp only [anchorEvents, mapIndexed_map, mapLinked_history, mapHistory_size, map_wallIds,
      List.map_flatMap, List.map_map, Function.comp_def, event]
  simp only [wallBuckets, events, List.foldl_map, mapPolygon_size, Polygon.IndexedMap.enterBucket, event, mapIndex_val]
  rfl

omit [IsStrictOrderedRing B] in
private theorem map_boundaryOrder (P : Polygon A) (i : P.Index) :
    (mapPolygon f P).boundaryOrder (mapIndex f P i) = (P.boundaryOrder i).map (mapIndex f P) := by
  apply List.ext_getElem
  · simp
  · intro j left right
    apply Fin.ext
    simp [Polygon.boundaryOrder, finCycle_apply, Fin.val_add]

omit [IsStrictOrderedRing B] in
private theorem map_vector (d : SweepDir) (s : Segment A) :
    d.vector (mapSegment f s) = mapPoint f (d.vector s) := by
  cases d <;> simp [SweepDir.vector]

private theorem map_scan {P : Polygon A} (m : P.IndexedMap) (flags : Array Bool)
    (buckets : Array (List CellId)) (todo : List P.Index) (carry : Option CellId) :
    Polygon.IndexedMap.scanBoundary (mapIndexed f m) flags buckets (todo.map (mapIndex f P)) carry =
      scanBoundary m flags buckets todo carry := by
  induction todo generalizing carry with
  | nil => simp [Polygon.IndexedMap.scanBoundary, scanBoundary]
  | cons i rest ih =>
    have dir : (mapPolygon f P).sweepDir (mapIndex f P i) = P.sweepDir i := by simp [Polygon.sweepDir]
    simp only [List.map_cons, Polygon.IndexedMap.scanBoundary, scanBoundary, Polygon.IndexedMap.marked,
      mapIndex_val, dir, mapPolygon_edge, map_vector, map_anchor, mapIndexed_map, map_readOnlyThread, ih]
    rfl

omit [IsStrictOrderedRing B] in
private theorem map_marked {P : Polygon A} (old : List P.Index) :
    Polygon.IndexedMap.markInserted (old.map (mapIndex f P)) = Polygon.IndexedMap.markInserted old := by
  simp [Polygon.IndexedMap.markInserted, List.foldl_map]

theorem map_cachePhase {P : Polygon A} (m : P.IndexedMap) (old : List P.Index) :
    (mapIndexed f m).cachePhase (old.map (mapIndex f P)) = cachePhase m old := by
  cases old with
  | nil => simp [Polygon.IndexedMap.cachePhase, cachePhase, Polygon.IndexedMap.emptyPhaseTrace]
  | cons i rest =>
    simp [Polygon.IndexedMap.cachePhase, cachePhase, Polygon.IndexedMap.tracePhase,
      map_buckets f, map_boundaryOrder f, map_scan f]
    rw [← List.map_cons, map_marked]

private def insertAllCached {P : Polygon A} (m : P.IndexedMap) (cache : PhaseTrace) :
    List P.Index → List (Insertion A) → Option P.IndexedMap
  | [], [] => some m
  | i :: rest, ins :: tail => do
    let hint ← cache.at i
    let next ← insertFrom m i hint.upper hint.lower ins.upperNew ins.lowerNew
    insertAllCached next cache rest tail
  | _, _ => none

private def insertPhases {P : Polygon A} (m : P.IndexedMap) (old : List P.Index) :
    List Nat → List P.Index → List (Insertion A) → Option P.IndexedMap
  | [], [], [] => some m
  | [], _, _ => none
  | count :: phases, remaining, commands => do
    let cache ← cachePhase m old
    let chunk := remaining.take count
    let next ← insertAllCached m cache chunk (commands.take count)
    insertPhases next (chunk.reverse ++ old) phases (remaining.drop count) (commands.drop count)

/-- Build the indexed trapezoidation, refreshing directional endpoint hints
by a read-only pass over the boundary before each insertion phase. -/
def trapezoidatePhased (P : Polygon A) (phases : List Nat) (order : List P.Index) : Option P.IndexedMap :=
  insertPhases (empty P) [] phases order (P.annotate order)

private theorem map_cached {P : Polygon A} (m : P.IndexedMap) (cache : PhaseTrace)
    (order : List P.Index) (commands : List (Insertion A)) :
    (mapIndexed f m).insertAllCached cache (order.map (mapIndex f P)) (commands.map (mapInsertion f)) =
      (insertAllCached m cache order commands).map (mapIndexed f) := by
  induction order generalizing m commands with
  | nil => cases commands <;> rfl
  | cons i rest ih =>
    cases commands with
    | nil => rfl
    | cons ins tail =>
      simp only [List.map_cons, Polygon.IndexedMap.insertAllCached, insertAllCached]
      cases hint : cache.at i with
      | none =>
        have : cache.at (mapIndex f P i) = none := hint
        simp [this, Option.bind]
      | some h =>
        have mappedHint : cache.at (mapIndex f P i) = some h := hint
        simp only [mappedHint, bind, Option.bind, mapInsertion, map_insertFrom]
        cases insertFrom m i h.upper h.lower ins.upperNew ins.lowerNew with
        | none => rfl
        | some next => exact ih next tail

private theorem map_phases {P : Polygon A} (m : P.IndexedMap) (old : List P.Index)
    (phases : List Nat) (order : List P.Index) (commands : List (Insertion A)) :
    (mapIndexed f m).insertPhases (old.map (mapIndex f P)) phases (order.map (mapIndex f P))
        (commands.map (mapInsertion f)) = (insertPhases m old phases order commands).map (mapIndexed f) := by
  induction phases generalizing m old order commands with
  | nil => cases order <;> cases commands <;> rfl
  | cons count phases ih =>
    simp only [Polygon.IndexedMap.insertPhases, insertPhases, map_cachePhase f]
    cases cachePhase m old with
    | none => rfl
    | some cache =>
      simp only [bind, Option.bind, ← List.map_take, map_cached]
      cases insertAllCached m cache (order.take count) (commands.take count) with
      | none => rfl
      | some next =>
        simpa only [Option.map_some, List.map_append, List.map_reverse, List.map_drop] using
          ih next ((order.take count).reverse ++ old) (order.drop count) (commands.drop count)

/-- Even for insufficient schedules or invalid insertion orders, the two
builders agree on failure or on the complete map, metadata, and links. -/
theorem map_trapezoidatePhased (P : Polygon A) (phases : List Nat) (order : List P.Index) :
    (mapPolygon f P).trapezoidatePhased phases (order.map (mapIndex f P)) =
      (trapezoidatePhased P phases order).map (mapIndexed f) := by
  simpa only [Polygon.trapezoidatePhased, trapezoidatePhased, map_annotate f, mapIndexed_empty,
    List.map_nil] using map_phases f (empty P) [] phases order (P.annotate order)

end Seidel.DivisionFree
