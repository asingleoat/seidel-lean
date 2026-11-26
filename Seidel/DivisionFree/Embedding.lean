import Seidel.IndexedMap
import Mathlib.Algebra.Order.Hom.Ring

namespace Seidel.DivisionFree

open private TrapezoidMap.collectRuns TrapezoidMap.appendRuns from Seidel.Thread

/-- The proof interpretation of a machine ring. The strict-order evidence
preserves equality, signs and every successful or failing decision branch. -/
structure Embedding (A B : Type) [Ring A] [LinearOrder A] [Ring B] [LinearOrder B]
    extends A →+* B where
  strict : StrictMono toRingHom

variable {A B : Type} [Ring A] [LinearOrder A] [Ring B] [LinearOrder B]

instance : FunLike (Embedding A B) A B where
  coe f := f.toRingHom
  coe_injective f g same := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective same

instance : RingHomClass (Embedding A B) A B where
  map_zero f := map_zero f.toRingHom
  map_one f := map_one f.toRingHom
  map_add f := map_add f.toRingHom
  map_mul f := map_mul f.toRingHom

theorem scalarInjective (f : Embedding A B) : Function.Injective f := f.strict.injective

@[simp] theorem scalar_lt (f : Embedding A B) {a b : A} : f a < f b ↔ a < b :=
  f.strict.lt_iff_lt

@[simp] theorem scalar_le (f : Embedding A B) {a b : A} : f a ≤ f b ↔ a ≤ b :=
  f.strict.le_iff_le

@[simp] theorem scalar_eq (f : Embedding A B) {a b : A} : f a = f b ↔ a = b :=
  (scalarInjective f).eq_iff

@[simp] theorem scalar_pos (f : Embedding A B) {a : A} : 0 < f a ↔ 0 < a := by
  rw [← map_zero f, scalar_lt]

@[simp] theorem scalar_neg (f : Embedding A B) {a : A} : f a < 0 ↔ a < 0 := by
  rw [← map_zero f, scalar_lt]

@[simp] theorem scalar_eq_zero (f : Embedding A B) {a : A} : f a = 0 ↔ a = 0 := by
  rw [← map_zero f, scalar_eq]

def mapPoint (f : Embedding A B) (p : Point A) : Point B := ⟨f p.x, f p.y⟩

@[simp] theorem mapPoint_x (f : Embedding A B) (p : Point A) : (mapPoint f p).x = f p.x := rfl
@[simp] theorem mapPoint_y (f : Embedding A B) (p : Point A) : (mapPoint f p).y = f p.y := rfl

theorem mapPoint_injective (f : Embedding A B) : Function.Injective (mapPoint f) := by
  intro a b eq
  exact congrArg₂ Point.mk (scalarInjective f (congrArg Point.x eq))
    (scalarInjective f (congrArg Point.y eq))

@[simp] theorem mapPoint_eq (f : Embedding A B) {a b : Point A} : mapPoint f a = mapPoint f b ↔ a = b :=
  (mapPoint_injective f).eq_iff

def mapSegment (f : Embedding A B) (s : Segment A) : Segment B :=
  ⟨mapPoint f s.lower, mapPoint f s.upper, (scalar_lt f).mpr s.lower_lt_upper⟩

@[simp] theorem mapSegment_lower (f : Embedding A B) (s : Segment A) :
    (mapSegment f s).lower = mapPoint f s.lower := rfl

@[simp] theorem mapSegment_upper (f : Embedding A B) (s : Segment A) :
    (mapSegment f s).upper = mapPoint f s.upper := rfl

theorem mapSegment_injective (f : Embedding A B) : Function.Injective (mapSegment f) := by
  intro a b eq
  have lower := mapPoint_injective f (congrArg Segment.lower eq)
  have upper := mapPoint_injective f (congrArg Segment.upper eq)
  cases a
  cases b
  simp_all

@[simp] theorem mapSegment_eq (f : Embedding A B) {a b : Segment A} :
    mapSegment f a = mapSegment f b ↔ a = b :=
  (mapSegment_injective f).eq_iff

@[simp] theorem map_orient (f : Embedding A B) (s : Segment A) (p : Point A) :
    (mapSegment f s).orient (mapPoint f p) = f (s.orient p) := by
  simp [Segment.orient]

@[simp] theorem map_orientDir (f : Embedding A B) (s : Segment A) (d : Point A) :
    (mapSegment f s).orientDir (mapPoint f d) = f (s.orientDir d) := by
  simp [Segment.orientDir]

@[simp] theorem map_direction (f : Embedding A B) (s : Segment A) :
    (mapSegment f s).direction = mapPoint f s.direction := by
  simp [Segment.direction, mapPoint]

@[simp] theorem map_negVector (f : Embedding A B) (d : Point A) :
    (⟨-f d.x, -f d.y⟩ : Point B) = mapPoint f ⟨-d.x, -d.y⟩ := by
  simp [mapPoint]

def mapCell (f : Embedding A B) (c : Trapezoid A) : Trapezoid B :=
  ⟨c.bottom.map (mapPoint f), c.top.map (mapPoint f), c.left.map (mapSegment f), c.right.map (mapSegment f)⟩

@[simp] theorem mapCell_bottom (f : Embedding A B) (c : Trapezoid A) :
    (mapCell f c).bottom = c.bottom.map (mapPoint f) := rfl

@[simp] theorem mapCell_top (f : Embedding A B) (c : Trapezoid A) :
    (mapCell f c).top = c.top.map (mapPoint f) := rfl

@[simp] theorem mapCell_left (f : Embedding A B) (c : Trapezoid A) :
    (mapCell f c).left = c.left.map (mapSegment f) := rfl

@[simp] theorem mapCell_right (f : Embedding A B) (c : Trapezoid A) :
    (mapCell f c).right = c.right.map (mapSegment f) := rfl

def mapNode (f : Embedding A B) : Node A → Node B
  | .sink c => .sink (mapCell f c)
  | .y y lo hi => .y (f y) lo hi
  | .x s lo hi => .x (mapSegment f s) lo hi

def mapHistory (f : Embedding A B) (m : TrapezoidMap A) : TrapezoidMap B := ⟨m.nodes.map (mapNode f)⟩

@[simp] theorem mapHistory_nodes (f : Embedding A B) (m : TrapezoidMap A) :
    (mapHistory f m).nodes = m.nodes.map (mapNode f) := rfl

@[simp] theorem mapHistory_size (f : Embedding A B) (m : TrapezoidMap A) :
    (mapHistory f m).nodes.size = m.nodes.size := Array.size_map

@[simp] theorem mapHistory_cell (f : Embedding A B) (m : TrapezoidMap A) (i : CellId) :
    (mapHistory f m).cell? i = (m.cell? i).map (mapCell f) := by
  unfold TrapezoidMap.cell?
  simp only [mapHistory_nodes, Array.getElem?_map]
  cases h : m.nodes[i]? with
  | none => rfl
  | some n => cases n <;> rfl

def mapLinked (f : Embedding A B) (m : LinkedMap A) : LinkedMap B := ⟨mapHistory f m.history, m.links⟩

@[simp] theorem mapLinked_history (f : Embedding A B) (m : LinkedMap A) :
    (mapLinked f m).history = mapHistory f m.history := rfl

@[simp] theorem mapLinked_links (f : Embedding A B) (m : LinkedMap A) :
    (mapLinked f m).links = m.links := rfl

@[simp] theorem mapLinked_empty (f : Embedding A B) :
    mapLinked f (LinkedMap.empty : LinkedMap A) = LinkedMap.empty := by
  simp [mapLinked, mapHistory, LinkedMap.empty, TrapezoidMap.empty, mapNode, mapCell]


variable (f : Embedding A B)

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

def mapRow (r : CellId × Trapezoid A) : CellId × Trapezoid B := (r.1, mapCell f r.2)

def mapRun (r : TrapezoidMap.CutRun A) : TrapezoidMap.CutRun B :=
  ⟨mapCell f r.cell, r.sourcesRev⟩

private theorem map_cutHalf (s : Segment A) (side : CutSide) (c : Trapezoid A) :
    TrapezoidMap.cutHalf (mapSegment f s) side (mapCell f c) =
      mapCell f (TrapezoidMap.cutHalf s side c) := by
  cases side <;> rfl

private theorem map_option_eq {α β : Type} {g : α → β} (inj : Function.Injective g)
    (x y : Option α) : x.map g = y.map g ↔ x = y := by
  cases x <;> cases y <;> simp [inj.eq_iff]

private theorem map_collectRuns (s : Segment A) (side : CutSide) (r : TrapezoidMap.CutRun A)
    (rows : List (CellId × Trapezoid A)) :
    TrapezoidMap.collectRuns (mapSegment f s) side (mapRun f r) (rows.map (mapRow f)) =
      (TrapezoidMap.collectRuns s side r rows).map (mapRun f) := by
  induction rows generalizing r with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨id, c⟩ := row
    simp only [List.map_cons, mapRow, TrapezoidMap.collectRuns, map_cutHalf, mapRun, mapCell_top,
      mapCell_bottom, mapCell_left, mapCell_right, map_option_eq (mapPoint_injective f),
      map_option_eq (mapSegment_injective f)]
    split_ifs
    · exact ih ⟨{ r.cell with top := (TrapezoidMap.cutHalf s side c).top }, id :: r.sourcesRev⟩
    · exact congrArg (_ :: ·) (ih ⟨TrapezoidMap.cutHalf s side c, [id]⟩)

theorem map_cutRuns (s : Segment A) (side : CutSide) (rows : List (CellId × Trapezoid A)) :
    TrapezoidMap.cutRuns (mapSegment f s) side (rows.map (mapRow f)) =
      (TrapezoidMap.cutRuns s side rows).map (mapRun f) := by
  cases rows with
  | nil => rfl
  | cons row rest =>
    obtain ⟨id, c⟩ := row
    simp only [List.map_cons, mapRow, TrapezoidMap.cutRuns, map_cutHalf]
    exact map_collectRuns f s side ⟨TrapezoidMap.cutHalf s side c, [id]⟩ rest

private theorem map_appendRuns (nodes : Array (Node A)) (runs : List (TrapezoidMap.CutRun A)) :
    TrapezoidMap.appendRuns (nodes.map (mapNode f)) (runs.map (mapRun f)) =
      ((TrapezoidMap.appendRuns nodes runs).1.map (mapNode f), (TrapezoidMap.appendRuns nodes runs).2) := by
  induction runs generalizing nodes with
  | nil => rfl
  | cons run rest ih =>
    simp only [TrapezoidMap.appendRuns, List.map_cons, Array.size_map]
    specialize ih (nodes.push (.sink run.cell))
    simp only [Array.map_push, mapNode] at ih
    rw [show (mapRun f run).cell = mapCell f run.cell from rfl, ih]
    rfl

private theorem map_replaceCuts (nodes : Array (Node A)) (s : Segment A)
    (entries : List ((CellId × CellId) × (CellId × CellId))) :
    entries.foldl (fun acc p => acc.setIfInBounds p.1.1 (.x (mapSegment f s) p.1.2 p.2.2))
        (nodes.map (mapNode f)) =
      (entries.foldl (fun acc p => acc.setIfInBounds p.1.1 (.x s p.1.2 p.2.2)) nodes).map
        (mapNode f) := by
  induction entries generalizing nodes with
  | nil => rfl
  | cons p rest ih =>
    simpa only [List.foldl_cons, Array.map_setIfInBounds, mapNode] using
      ih (nodes.setIfInBounds p.1.1 (.x s p.1.2 p.2.2))

theorem map_applyThread (m : TrapezoidMap A) (s : Segment A)
    (rows : List (CellId × Trapezoid A)) :
    (mapHistory f m).applyThread (mapSegment f s) (rows.map (mapRow f)) =
      mapHistory f (m.applyThread s rows) := by
  simp only [TrapezoidMap.applyThread, mapHistory_nodes, map_cutRuns, map_appendRuns]
  exact congrArg TrapezoidMap.mk (map_replaceCuts f _ _ _)

private theorem map_split (m : TrapezoidMap A) (id : CellId) (p : Point A) (c : Trapezoid A) :
    (mapHistory f m).split id (.y (mapPoint f p).y)
      {mapCell f c with top := some (mapPoint f p)} {mapCell f c with bottom := some (mapPoint f p)} =
      mapHistory f (m.split id (.y p.y) {c with top := some p} {c with bottom := some p}) := by
  simp [mapHistory, TrapezoidMap.split, mapNode, mapCell]

private theorem bindSome {α β : Type} (x : α) (k : α → Option β) :
    (some x >>= k) = k x := rfl

private theorem bindNone {α β : Type} (k : α → Option β) :
    (none >>= k) = none := rfl

theorem map_openWall (m : LinkedMap A) (id : CellId) (p : Point A) :
    (mapLinked f m).openWall id (mapPoint f p) = (m.openWall id p).map (mapLinked f) := by
  cases hc : m.history.cell? id <;> cases hl : m.links[id]? <;>
    simp only [LinkedMap.openWall, mapLinked_history, mapLinked_links, mapHistory_cell, hc, hl,
      Option.map_some, Option.map_none, bindSome, bindNone, mapHistory_size]
  split_ifs <;> simp [mapLinked]
  exact map_split f m.history id p _


@[simp] theorem map_endpoints (P : Polygon A) (i : P.Index) :
    (mapPolygon f P).endpointIds (mapIndex f P i) =
      (mapIndex f P (P.endpointIds i).1, mapIndex f P (P.endpointIds i).2) := by
  unfold Polygon.endpointIds
  simp only [mapPolygon_next, mapPolygon_vertex, mapPoint_y, scalar_lt]
  split <;> rfl

@[simp] theorem map_finRange (P : Polygon A) :
    (List.finRange P.vertices.size).map (mapIndex f P) = List.finRange (mapPolygon f P).vertices.size := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    apply Fin.ext
    simp


end Seidel.DivisionFree
