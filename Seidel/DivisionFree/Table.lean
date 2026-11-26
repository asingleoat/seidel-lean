import Seidel.DivisionFree.Construction
import Seidel.InteriorTable

namespace Seidel.DivisionFree

open Chazelle.Final (TrapRec TrapTable)
open private Barish.lowerVertex from Seidel.InteriorTable

variable {A B : Type} [Ring A] [LinearOrder A] [Ring B] [LinearOrder B] (f : Embedding A B)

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

@[simp] private theorem map_tagsRecord {P : Polygon A} (tags : P.CellIndices) :
    Barish.tagsRecord? (mapTags f tags) = Barish.tagsRecord? tags := by
  cases l : tags.left <;> cases r : tags.right <;> cases b : tags.bottom <;> cases t : tags.top <;>
    simp [Barish.tagsRecord?, mapTags, l, r, b, t, Option.bind]

@[simp] private theorem map_directedHeight (P : Polygon A) (i : P.Index) :
    Barish.directedHeight (mapPolygon f P) (mapIndex f P i) = f (Barish.directedHeight P i) := by
  simp [Barish.directedHeight]

private theorem map_fastRecord {P : Polygon A} (m : P.IndexedMap) (σ : A) (id : CellId) :
    Barish.fastRecord? (f σ) (mapIndexed f m) id = Barish.fastRecord? σ m id := by
  simp only [Barish.fastRecord?, mapIndexed_map, mapLinked_history, mapHistory_cell,
    mapIndexed_indices, Array.getElem?_map]
  cases read : m.map.history.cell? id <;> cases stored : m.indices[id]? <;>
    simp only [bind, Option.bind, Option.map_none, Option.map_some]
  case some.some cell tags =>
    cases left : tags.left <;>
      simp [left, map_directedHeight, ← map_mul]

theorem map_fastTrapTable {P : Polygon A} (m : P.IndexedMap) :
    Barish.fastTrapTable (mapIndexed f m) = Barish.fastTrapTable m := by
  unfold Barish.fastTrapTable
  simp only [mapIndexed_map, mapLinked_history, mapHistory_size, map_orientationSign]
  exact congrArg (fun select => (List.range m.map.history.nodes.size).filterMap select)
    (funext (map_fastRecord f m (Barish.orientationSign P)))

end Seidel.DivisionFree
