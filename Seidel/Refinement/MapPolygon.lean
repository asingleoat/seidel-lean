import Seidel.Refinement.ScalarMap

namespace Seidel.Refinement

variable {A B : Type} [Field A] [LinearOrder A] [Field B] [LinearOrder B] (f : A →+*o B)

/-- Interpret every coordinate through the ordered field embedding, keeping
the vertex order and vertex IDs. -/
def mapPolygon (P : Polygon A) : Polygon B where
  vertices := P.vertices.map (mapPoint f)
  atLeastThree := by simpa using P.atLeastThree
  heights := by
    intro i j equal
    change (P.vertices.map (mapPoint f))[i.val].y = (P.vertices.map (mapPoint f))[j.val].y at equal
    simp only [Array.getElem_map, mapPoint_y, scalar_eq] at equal
    have hi : i.val < P.vertices.size := by simpa using i.isLt
    have hj : j.val < P.vertices.size := by simpa using j.isLt
    have same := P.heights (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) equal
    apply Fin.ext
    exact congrArg (fun k : P.Index => k.val) same

@[simp] theorem mapPolygon_size (P : Polygon A) : (mapPolygon f P).vertices.size = P.vertices.size :=
  Array.size_map

def mapIndex (P : Polygon A) : P.Index ≃ (mapPolygon f P).Index where
  toFun := Fin.cast (mapPolygon_size f P).symm
  invFun := Fin.cast (mapPolygon_size f P)
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

@[simp] theorem mapIndex_val (P : Polygon A) (i : P.Index) : (mapIndex f P i).val = i.val := rfl

@[simp] theorem mapIndex_symm_val (P : Polygon A) (i : (mapPolygon f P).Index) :
    ((mapIndex f P).symm i).val = i.val := rfl

@[simp] theorem mapPolygon_vertex (P : Polygon A) (i : P.Index) :
    (mapPolygon f P).vertex (mapIndex f P i) = mapPoint f (P.vertex i) :=
  Array.getElem_map _ (mapIndex f P i).isLt

private theorem next_val {K : Type} [LinearOrder K] (P : Polygon K) (i : P.Index) :
    (P.next i).val = (i.val + 1) % P.vertices.size := by
  unfold Polygon.next
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  · have hi := i.isLt
    have finish : i.val + 1 = P.vertices.size := by omega
    simp [finish]

@[simp] theorem mapPolygon_next (P : Polygon A) (i : P.Index) :
    (mapPolygon f P).next (mapIndex f P i) = mapIndex f P (P.next i) := by
  apply Fin.ext
  simp only [mapIndex_val, next_val, mapPolygon_size]

@[simp] theorem mapPolygon_edge (P : Polygon A) (i : P.Index) :
    (mapPolygon f P).edge (mapIndex f P i) = mapSegment f (P.edge i) := by
  unfold Polygon.edge Segment.between
  simp only [mapPolygon_next, mapPolygon_vertex, mapPoint_y, scalar_lt]
  split <;> rfl

@[simp] theorem mapPolygon_edges (P : Polygon A) :
    (mapPolygon f P).edges = P.edges.map (mapSegment f) := by
  apply List.ext_getElem
  · simp [Polygon.edges]
  · intro i left right
    have hi : i < P.vertices.size := by simpa [Polygon.edges] using right
    simp only [Polygon.edges, List.getElem_map, List.getElem_ofFn]
    exact mapPolygon_edge f P ⟨i, hi⟩

/-- Source simplicity follows from the simplicity of the polygon in the
larger field. In particular all binary64 input predicates have exact meaning. -/
theorem simple_of_mapPolygon (P : Polygon A) (simple : (mapPolygon f P).Simple) : P.Simple := by
  intro i j different q left right
  have agree := simple (mapIndex f P i) (mapIndex f P j)
    (fun same => different ((mapIndex f P).injective same)) (mapPoint f q)
  simp only [mapPolygon_edge, map_onSegment, mapSegment_lower, mapSegment_upper, mapPoint_eq] at agree
  exact agree left right

private theorem map_walkAlong (m : TrapezoidMap A) (q d : Point A) (start fuel : Nat) :
    (mapHistory f m).walk (mapPoint f q) (Node.tieAlong (mapPoint f d)) start fuel =
      m.walk q (Node.tieAlong d) start fuel := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    cases h : m.nodes[start]? with
    | none => simp [TrapezoidMap.walk, h]
    | some n =>
      cases n <;> simp [TrapezoidMap.walk, h, mapNode, Node.select, Node.tieAlong, ih]

@[simp] theorem map_locateAlong (m : TrapezoidMap A) (id : CellId) (q d : Point A) :
    (mapHistory f m).locateAlongFrom id (mapPoint f q) (mapPoint f d) = m.locateAlongFrom id q d := by
  unfold TrapezoidMap.locateAlongFrom
  rw [mapHistory_size, map_walkAlong f]

end Seidel.Refinement
