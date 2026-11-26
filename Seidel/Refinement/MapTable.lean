import Seidel.Refinement.MapPolygon
import Seidel.InteriorTable

namespace Seidel.Refinement

open Chazelle.Final (TrapRec TrapTable)
open private Barish.lowerVertex from Seidel.InteriorTable

variable {A B : Type} [Field A] [LinearOrder A] [Field B] [LinearOrder B] (f : A →+*o B)

theorem map_finRange (P : Polygon A) :
    (List.finRange P.vertices.size).map (mapIndex f P) = List.finRange (mapPolygon f P).vertices.size := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    apply Fin.ext
    simp

private theorem map_lowest (P : Polygon A) : Barish.lowestVertex (mapPolygon f P) = mapIndex f P (Barish.lowestVertex P) := by
  have choice (a b : P.Index) : Barish.lowerVertex (mapPolygon f P) (mapIndex f P a) (mapIndex f P b) =
      mapIndex f P (Barish.lowerVertex P a b) := by
    unfold Barish.lowerVertex
    simp only [mapPolygon_vertex, mapPoint_y, scalar_lt]
    split <;> rfl
  have scan (ids : List P.Index) (entry : P.Index) :
      (ids.map (mapIndex f P)).foldl (Barish.lowerVertex (mapPolygon f P)) (mapIndex f P entry) =
        mapIndex f P (ids.foldl (Barish.lowerVertex P) entry) := by
    induction ids generalizing entry with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.foldl_cons, choice, ih]
  unfold Barish.lowestVertex
  rw [← map_finRange f P]
  exact scan _ ⟨0, Nat.zero_lt_of_lt P.atLeastThree⟩

private theorem map_previous (P : Polygon A) (i : P.Index) :
    Barish.previousVertex (mapPolygon f P) (mapIndex f P i) = mapIndex f P (Barish.previousVertex P i) := by
  apply Fin.ext
  simp [Barish.previousVertex]

theorem map_orientationSign (P : Polygon A) :
    Barish.orientationSign (mapPolygon f P) = f (Barish.orientationSign P) := by
  unfold Barish.orientationSign
  dsimp only
  simp only [map_lowest, map_previous, mapPolygon_next, mapPolygon_vertex, mapPoint_x, mapPoint_y]
  simp only [← map_sub, ← map_mul, scalar_pos]
  split <;> simp

private def mapTags {P : Polygon A} (tags : P.CellIndices) : (mapPolygon f P).CellIndices :=
  ⟨tags.bottom.map (mapIndex f P), tags.top.map (mapIndex f P),
    tags.left.map (mapIndex f P), tags.right.map (mapIndex f P)⟩

@[simp] private theorem mapTags_geometry {P : Polygon A} (tags : P.CellIndices) :
    (mapTags f tags).geometry = mapCell f tags.geometry := by
  simp [mapTags, mapCell, Polygon.CellIndices.geometry, Option.map_map, Function.comp_def]

private theorem geometry_injective {K : Type} [Field K] [LinearOrder K] (P : Polygon K) :
    Function.Injective (Polygon.CellIndices.geometry (P := P)) := by
  have vertex : Function.Injective P.vertex := fun _ _ eq => P.heights (congrArg Point.y eq)
  intro a b same
  have bot := Option.map_injective vertex (congrArg Trapezoid.bottom same)
  have top := Option.map_injective vertex (congrArg Trapezoid.top same)
  have left := Option.map_injective P.edge_injective (congrArg Trapezoid.left same)
  have right := Option.map_injective P.edge_injective (congrArg Trapezoid.right same)
  cases a
  cases b
  simp_all

@[simp] private theorem map_tagsRecord {P : Polygon A} (tags : P.CellIndices) :
    Barish.tagsRecord? (mapTags f tags) = Barish.tagsRecord? tags := by
  cases l : tags.left <;> cases r : tags.right <;> cases b : tags.bottom <;> cases t : tags.top <;>
    simp [Barish.tagsRecord?, mapTags, l, r, b, t, Option.bind]

@[simp] private theorem map_directedHeight (P : Polygon A) (i : P.Index) :
    Barish.directedHeight (mapPolygon f P) (mapIndex f P i) = f (Barish.directedHeight P i) := by
  simp [Barish.directedHeight]

private theorem map_fastRecord {P : Polygon A} {m : P.IndexedMap} {n : (mapPolygon f P).IndexedMap}
    (mIndices : m.Verified) (nIndices : n.Verified) (maps : n.map = mapLinked f m.map)
    (σ : A) (id : CellId) :
    Barish.fastRecord? (f σ) n id = Barish.fastRecord? σ m id := by
  have atN : n.map.history.cell? id = (m.map.history.cell? id).map (mapCell f) := by
    rw [maps, mapLinked_history, mapHistory_cell]
  cases read : m.map.history.cell? id with
  | none => simp [Barish.fastRecord?, atN, read, Option.bind]
  | some cell =>
    obtain ⟨tags, mRead, mGeometry⟩ := mIndices.2 read
    have mappedCell : n.map.history.cell? id = some (mapCell f cell) := by rw [atN, read, Option.map_some]
    obtain ⟨other, nRead, nGeometry⟩ := nIndices.2 mappedCell
    have same : other = mapTags f tags := geometry_injective _ (by
      rw [nGeometry, mapTags_geometry, mGeometry])
    subst other
    cases left : tags.left with
    | none => simp [Barish.fastRecord?, atN, read, mRead, nRead, mapTags, left, Option.bind]
    | some i =>
      simp only [Barish.fastRecord?, atN, read, Option.map_some, bind, Option.bind, mRead, nRead]
      have selected : (mapTags f tags).left = some (mapIndex f P i) := by simp [mapTags, left]
      simp only [selected, left, map_directedHeight, ← map_mul, scalar_neg, map_tagsRecord]

/-- Two corresponding histories extract the same original-ID table. The
geometry uniquely determines the indices at live sinks. -/
theorem map_fastTrapTable {P : Polygon A} {m : P.IndexedMap} {n : (mapPolygon f P).IndexedMap}
    (mIndices : m.Verified) (nIndices : n.Verified) (maps : n.map = mapLinked f m.map) :
    Barish.fastTrapTable n = Barish.fastTrapTable m := by
  unfold Barish.fastTrapTable
  have size : n.map.history.nodes.size = m.map.history.nodes.size := by simp [maps]
  simp only [size, map_orientationSign f]
  have each : Barish.fastRecord? (f (Barish.orientationSign P)) n = Barish.fastRecord? (Barish.orientationSign P) m :=
    funext (map_fastRecord f mIndices nIndices maps _)
  rw [each]

end Seidel.Refinement
