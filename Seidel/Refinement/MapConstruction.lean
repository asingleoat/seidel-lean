import Seidel.Refinement.MapPolygon
import Seidel.Refinement.MapUpdates
import Seidel.PhasedBuild

namespace Seidel.Refinement

open private Polygon.annotateFrom Polygon.markEdge Polygon.insertion Polygon.seenAt
  from Seidel.PolygonBuild

variable {A B : Type} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
  [Field B] [LinearOrder B] [IsStrictOrderedRing B] (f : A →+*o B)

omit [IsStrictOrderedRing A] [IsStrictOrderedRing B] in
private theorem map_prepareUpper (m : LinkedMap A) (s : Segment A) (start : CellId) (fresh : Bool) :
    (mapLinked f m).prepareUpper (mapSegment f s) start fresh = (m.prepareUpper s start fresh).map (mapLinked f) := by
  cases fresh with
  | false => rfl
  | true =>
    simp only [LinkedMap.prepareUpper, ↓reduceIte, mapSegment_upper, map_direction,
      mapLinked_history, mapPoint_x, mapPoint_y, map_negVector, map_locateAlong]
    cases hit : m.history.locateAlongFrom start s.upper ⟨-s.direction.x, -s.direction.y⟩ <;>
      simp [Option.bind, map_openWall]

omit [IsStrictOrderedRing A] [IsStrictOrderedRing B] in
private theorem map_prepareLower (m : LinkedMap A) (s : Segment A) (start : CellId) (fresh : Bool) :
    (mapLinked f m).prepareLower (mapSegment f s) start fresh =
      (m.prepareLower s start fresh).map (fun (n, entry) => (mapLinked f n, entry)) := by
  cases fresh <;>
    simp only [LinkedMap.prepareLower, Bool.false_eq_true, ↓reduceIte, mapSegment_lower, map_direction,
      mapLinked_history, map_locateAlong, mapHistory_size]
  all_goals
    cases hit : m.history.locateAlongFrom start s.lower s.direction with
    | none => simp [Option.bind]
    | some id =>
      simp [Option.bind, map_openWall]
      all_goals cases m.openWall id s.lower <;> simp

omit [IsStrictOrderedRing A] [IsStrictOrderedRing B] in
theorem map_insertFrom (m : LinkedMap A) (s : Segment A) (up lo : CellId) (upper lower : Bool) :
    (mapLinked f m).insertFrom (mapSegment f s) up lo upper lower =
      (m.insertFrom s up lo upper lower).map (mapLinked f) := by
  unfold LinkedMap.insertFrom
  rw [map_prepareUpper f]
  cases m.prepareUpper s up upper with
  | none => rfl
  | some mUp =>
    simp only [Option.map_some, bind, Option.bind, map_prepareLower f]
    cases mUp.prepareLower s lo lower with
    | none => rfl
    | some pair =>
      obtain ⟨prepared, entry⟩ := pair
      simp only [Option.map_some, map_findThreadFrom f]
      cases prepared.findThreadFrom s entry <;>
        simp [map_cutThread f]

def mapInsertion (ins : Insertion A) : Insertion B :=
  ⟨mapSegment f ins.edge, ins.upperNew, ins.lowerNew⟩

omit [IsStrictOrderedRing A] [IsStrictOrderedRing B] in
theorem map_insertAll (m : LinkedMap A) (ins : List (Insertion A)) :
    (mapLinked f m).insertAll (ins.map (mapInsertion f)) = (m.insertAll ins).map (mapLinked f) := by
  induction ins generalizing m with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.map_cons, LinkedMap.insertAll, mapInsertion, LinkedMap.insert, map_insertFrom f]
    cases ran : m.insertFrom ins.edge 0 0 ins.upperNew ins.lowerNew with
    | none => rfl
    | some result => simpa [Option.bind] using ih result

omit [IsStrictOrderedRing A] [IsStrictOrderedRing B] in
private theorem map_annotateFrom (P : Polygon A) (seen : Array Bool) (order : List P.Index) :
    Polygon.annotateFrom (mapPolygon f P) seen (order.map (mapIndex f P)) =
      (Polygon.annotateFrom P seen order).map (mapInsertion f) := by
  induction order generalizing seen with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, Polygon.annotateFrom, Polygon.markEdge, mapIndex_val,
      mapPolygon_next]
    rw [ih]
    congr 1
    simp only [Polygon.insertion, mapPolygon_next, mapPolygon_vertex, mapPoint_y, scalar_lt,
      mapIndex_val, mapPolygon_edge, Polygon.seenAt]
    split <;> rfl

omit [IsStrictOrderedRing A] [IsStrictOrderedRing B] in
theorem map_trapezoidate (P : Polygon A) (order : List P.Index) :
    (mapPolygon f P).trapezoidate (order.map (mapIndex f P)) = (P.trapezoidate order).map (mapLinked f) := by
  unfold Polygon.trapezoidate Polygon.annotate
  rw [mapPolygon_size, map_annotateFrom f, ← mapLinked_empty f, map_insertAll f]

end Seidel.Refinement
