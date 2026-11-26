import Seidel.DivisionFree.Embedding
import Seidel.DivisionFree.Walk

namespace Seidel.DivisionFree

open Polygon.IndexedMap
open private Polygon.IndexedMap.runIndices from Seidel.IndexedMap
open private Polygon.annotateFrom Polygon.markEdge Polygon.insertion Polygon.seenAt from Seidel.PolygonBuild

variable {A : Type} [Ring A] [LinearOrder A]

section RingMaps

variable {B : Type} [Ring B] [LinearOrder B] (f : Embedding A B)

def mapTags {P : Polygon A} (tags : P.CellIndices) : (mapPolygon f P).CellIndices :=
  ⟨tags.bottom.map (mapIndex f P), tags.top.map (mapIndex f P),
    tags.left.map (mapIndex f P), tags.right.map (mapIndex f P)⟩

@[simp] theorem mapTags_bottom {P : Polygon A} (tags : P.CellIndices) :
    (mapTags f tags).bottom = tags.bottom.map (mapIndex f P) := rfl

@[simp] theorem mapTags_top {P : Polygon A} (tags : P.CellIndices) :
    (mapTags f tags).top = tags.top.map (mapIndex f P) := rfl

@[simp] theorem mapTags_left {P : Polygon A} (tags : P.CellIndices) :
    (mapTags f tags).left = tags.left.map (mapIndex f P) := rfl

@[simp] theorem mapTags_right {P : Polygon A} (tags : P.CellIndices) :
    (mapTags f tags).right = tags.right.map (mapIndex f P) := rfl

def mapIndexed {P : Polygon A} (m : P.IndexedMap) : (mapPolygon f P).IndexedMap :=
  ⟨mapLinked f m.map, m.indices.map (mapTags f)⟩

@[simp] theorem mapIndexed_map {P : Polygon A} (m : P.IndexedMap) :
    (mapIndexed f m).map = mapLinked f m.map := rfl

@[simp] theorem mapIndexed_indices {P : Polygon A} (m : P.IndexedMap) :
    (mapIndexed f m).indices = m.indices.map (mapTags f) := rfl

@[simp] theorem mapIndexed_empty (P : Polygon A) :
    mapIndexed f (empty P) = empty (mapPolygon f P) := by
  simp [mapIndexed, empty, mapTags]

private theorem map_openIndexed {P : Polygon A} (m : P.IndexedMap) (id : CellId) (v : P.Index) :
    (mapIndexed f m).openWall id (mapIndex f P v) = (m.openWall id v).map (mapIndexed f) := by
  unfold Polygon.IndexedMap.openWall
  simp only [mapIndexed_map, mapIndexed_indices, Array.getElem?_map, mapPolygon_vertex, map_openWall]
  cases m.indices[id]? <;> cases m.map.openWall id (P.vertex v) <;>
    simp [Option.bind, mapIndexed, mapTags]

private theorem map_runIndices {P : Polygon A} (m : P.IndexedMap) (i : P.Index) (side : CutSide)
    (run : TrapezoidMap.CutRun A) :
    Polygon.IndexedMap.runIndices (mapIndexed f m) (mapIndex f P i) side (mapRun f run) =
      mapTags f (Polygon.IndexedMap.runIndices m i side run) := by
  have select (addr : Option CellId) :
      (addr.bind fun id => (mapIndexed f m).indices[id]?) =
        (addr.bind fun id => m.indices[id]?).map (mapTags f) := by
    cases addr <;> simp [Option.bind]
  unfold Polygon.IndexedMap.runIndices
  dsimp only [mapRun]
  rw [select, select]
  cases lo : run.sourcesRev.getLast?.bind (fun i => m.indices[i]?) <;>
    cases hi : run.sourcesRev.head?.bind (fun i => m.indices[i]?) <;>
    cases side <;> simp [mapTags]

private theorem map_runTags {P : Polygon A} (m : P.IndexedMap) (i : P.Index) (side : CutSide)
    (runs : List (TrapezoidMap.CutRun A)) (tags : Array P.CellIndices) :
    (runs.map (mapRun f)).foldl
        (fun acc run => acc.push (Polygon.IndexedMap.runIndices (mapIndexed f m) (mapIndex f P i) side run))
        (tags.map (mapTags f)) =
      (runs.foldl (fun acc run => acc.push (Polygon.IndexedMap.runIndices m i side run)) tags).map (mapTags f) := by
  induction runs generalizing tags with
  | nil => rfl
  | cons run rest ih =>
    simp only [List.map_cons, List.foldl_cons, map_runIndices]
    simpa only [Array.map_push] using ih (tags.push (Polygon.IndexedMap.runIndices m i side run))

/-- Install a cut using the same metadata ordering as the reference sweep. -/
def cutIndexed {P : Polygon A} (m : P.IndexedMap) (i : P.Index) (rows : List (CellId × Trapezoid A)) :
    P.IndexedMap :=
  let s := P.edge i
  let tags := (TrapezoidMap.cutRuns s .left rows).foldl
    (fun acc run => acc.push (Polygon.IndexedMap.runIndices m i .left run)) m.indices
  let tags := (TrapezoidMap.cutRuns s .right rows).foldl
    (fun acc run => acc.push (Polygon.IndexedMap.runIndices m i .right run)) tags
  ⟨cutThread m.map s rows, tags⟩

private theorem map_upper {P : Polygon A} (m : P.IndexedMap) (i : P.Index) (start : CellId) (fresh : Bool) :
    (mapIndexed f m).prepareUpper (mapIndex f P i) start fresh = (m.prepareUpper i start fresh).map (mapIndexed f) := by
  cases fresh with
  | false => rfl
  | true =>
    simp only [Polygon.IndexedMap.prepareUpper, ↓reduceIte, mapPolygon_edge, mapSegment_upper, map_direction,
      mapIndexed_map, mapLinked_history, mapPoint_x, mapPoint_y, map_negVector, map_locateAlong, map_endpoints]
    cases m.map.history.locateAlongFrom start (P.edge i).upper ⟨-(P.edge i).direction.x, -(P.edge i).direction.y⟩ <;>
      simp [Option.bind, map_openIndexed]

private theorem map_lower {P : Polygon A} (m : P.IndexedMap) (i : P.Index) (start : CellId) (fresh : Bool) :
    (mapIndexed f m).prepareLower (mapIndex f P i) start fresh =
      (m.prepareLower i start fresh).map (fun (n, entry) => (mapIndexed f n, entry)) := by
  cases fresh <;> simp only [Polygon.IndexedMap.prepareLower, Bool.false_eq_true, ↓reduceIte, mapPolygon_edge,
    mapSegment_lower, map_direction, mapIndexed_map, mapLinked_history, map_locateAlong, mapHistory_size, map_endpoints]
  all_goals
    cases m.map.history.locateAlongFrom start (P.edge i).lower (P.edge i).direction with
    | none => rfl
    | some id =>
      simp [Option.bind, map_openIndexed]
      all_goals cases m.openWall id (P.endpointIds i).1 <;> rfl

end RingMaps

/-- Advance the sweep using comparisons of supporting segments at the wall,
with no interpolation stored or evaluated in the coordinate ring. -/
def insertFrom {P : Polygon A} (m : P.IndexedMap) (i : P.Index) (upperStart lowerStart : CellId)
    (upperNew lowerNew : Bool) : Option P.IndexedMap := do
  let u ← m.prepareUpper i upperStart upperNew
  let (n, entry) ← u.prepareLower i lowerStart lowerNew
  let thread ← findThreadFrom n.map (P.edge i) entry
  return cutIndexed n i thread

section FieldReference

variable {B : Type} [Field B] [LinearOrder B] [IsStrictOrderedRing B] (f : Embedding A B)

private theorem map_cutIndexed {P : Polygon A} (m : P.IndexedMap) (i : P.Index)
    (rows : List (CellId × Trapezoid A)) :
    (mapIndexed f m).cutThread (mapIndex f P i) (rows.map (mapRow f)) =
      mapIndexed f (cutIndexed m i rows) := by
  simp only [Polygon.IndexedMap.cutThread, Polygon.IndexedMap.cutThreadWith, cutIndexed, mapPolygon_edge,
    mapIndexed_map, mapIndexed_indices, map_cutRuns, map_runTags, map_cutThread]
  rfl

theorem map_insertFrom {P : Polygon A} (m : P.IndexedMap) (i : P.Index)
    (up lo : CellId) (upper lower : Bool) :
    (mapIndexed f m).insertFrom (mapIndex f P i) up lo upper lower =
      (insertFrom m i up lo upper lower).map (mapIndexed f) := by
  unfold Polygon.IndexedMap.insertFrom insertFrom
  rw [map_upper f]
  cases m.prepareUpper i up upper with
  | none => rfl
  | some mUp =>
    simp only [Option.map_some, bind, Option.bind, map_lower f]
    cases mUp.prepareLower i lo lower with
    | none => rfl
    | some pair =>
      obtain ⟨prepared, entry⟩ := pair
      simp only [Option.map_some, mapIndexed_map, mapPolygon_edge, map_findThreadFrom f]
      cases findThreadFrom prepared.map (P.edge i) entry <;> simp [map_cutIndexed f]

end FieldReference

section Annotations

variable {B : Type} [Ring B] [LinearOrder B] (f : Embedding A B)

def mapInsertion (ins : Insertion A) : Insertion B :=
  ⟨mapSegment f ins.edge, ins.upperNew, ins.lowerNew⟩

private theorem map_annotateFrom (P : Polygon A) (seen : Array Bool) (order : List P.Index) :
    Polygon.annotateFrom (mapPolygon f P) seen (order.map (mapIndex f P)) =
      (Polygon.annotateFrom P seen order).map (mapInsertion f) := by
  induction order generalizing seen with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, Polygon.annotateFrom, Polygon.markEdge, mapIndex_val, mapPolygon_next]
    rw [ih]
    congr 1
    simp only [Polygon.insertion, mapPolygon_next, mapPolygon_vertex, mapPoint_y, scalar_lt,
      mapIndex_val, mapPolygon_edge, Polygon.seenAt]
    split <;> rfl

theorem map_annotate (P : Polygon A) (order : List P.Index) :
    (mapPolygon f P).annotate (order.map (mapIndex f P)) = (P.annotate order).map (mapInsertion f) := by
  unfold Polygon.annotate
  rw [mapPolygon_size, map_annotateFrom f]

end Annotations

end Seidel.DivisionFree
