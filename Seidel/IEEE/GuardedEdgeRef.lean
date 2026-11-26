import Seidel.IEEE.GuardedMapRef

namespace Seidel.IEEE.Binary64.GuardedMap

/-- Interpret a support ID as a directed exact boundary edge. The default
only totalizes the proof-side function outside the edge array. -/
noncomputable def exactEdge (p : Polygon ℝ) (i : Nat) : Segment ℝ :=
  p.edge (if h : i < p.vertices.size then ⟨i, h⟩ else ⟨0, Nat.zero_lt_of_lt p.atLeastThree⟩)

@[simp] theorem exactEdge_index (p : Polygon ℝ) (i : p.Index) :
    exactEdge p i.val = p.edge i := by simp [exactEdge]

@[simp] theorem geometry_tags {p : Polygon ℝ} (c : p.CellIndices) :
    geometry (vertex p) (exactEdge p) (tags c) = c.geometry := by
  simp [geometry, tags, Polygon.CellIndices.geometry, Option.map_map, Function.comp_def]

variable {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)

theorem vertex_eq_sweep : vertex ready.polygon = s.vertex := by
  funext i
  by_cases hi : i < ready.polygon.vertices.size
  · exact (vertex_index ready.polygon ⟨i, hi⟩).trans (ready.polygon_vertex ⟨i, hi⟩)
  · have outside : input.size ≤ i := by simpa using le_of_not_gt hi
    simp [vertex, Array.getElem?_eq_none (le_of_not_gt hi), GuardedSweep.vertex,
      ready.points, Array.getElem?_eq_none outside, GuardedNode.sweepPoint]

theorem boxes_geometry : BoxGeometry s.boxes (vertex ready.polygon) := by
  rw [vertex_eq_sweep ready]
  exact fun h => ready.enclosed h

theorem height_geometry : HeightGeometry input (vertex ready.polygon) :=
  vertex_eq_sweep ready ▸ heightGeometry_of_valid ready

theorem nextVertex_index (i : ready.polygon.Index) :
    nextVertex input.size i.val = (ready.polygon.next i).val := by
  simp only [Polygon.next, nextVertex, ready.polygon_size]
  split <;> rfl

noncomputable def endpointWords (p : Polygon ℝ) (i : p.Index) : Edge :=
  ((p.endpointIds i).1.val, (p.endpointIds i).2.val)

theorem edgeEnds_refines (i : ready.polygon.Index) {ends : Edge}
    (ran : edgeEnds input i.val = some ends) : ends = endpointWords ready.polygon i := by
  obtain ⟨up, hup, ran⟩ := Option.bind_eq_some_iff.mp ran
  have ord := height_geometry ready hup
  rw [nextVertex_index, vertex_index, vertex_index] at ord
  unfold endpointWords Polygon.endpointIds
  rw [nextVertex_index ready i] at ran
  cases up
  · have high : ¬ (ready.polygon.vertex i).y < (ready.polygon.vertex (ready.polygon.next i)).y :=
      fun h => Bool.false_ne_true (ord.mpr h)
    simpa [high] using (Option.some.inj ran).symm
  · simpa [ord.mp rfl] using (Option.some.inj ran).symm

open private finitePoint from Seidel.IEEE.GuardedPredicates

theorem edgeEnds_eq_some (i : ready.polygon.Index) :
    edgeEnds input i.val = some (endpointWords ready.polygon i) := by
  have checked := ready.checked
  have all : input.all finitePoint = true := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp checked).1).2
  have valid (j : ready.polygon.Index) : j.val < input.size := by simpa using j.isLt
  have fin (j : ready.polygon.Index) : finitePoint (input[j.val]'(valid j)) = true :=
    Array.all_eq_true.mp all _ _
  let j := ready.polygon.next i
  have existsUp : ∃ up, heightLess input i.val j.val = some up := by
    simp only [heightLess, Array.getElem?_eq_getElem (valid i), Array.getElem?_eq_getElem (valid j),
      bind, Option.bind, guardedHeightLess, fin, Bool.and_self, ite_true]
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨up, hup⟩ := existsUp
  have hr : edgeEnds input i.val = some (if up then (i.val, j.val) else (j.val, i.val)) := by
    unfold edgeEnds
    rw [nextVertex_index ready i]
    change (heightLess input i.val j.val >>= _) = _
    rw [hup]
    rfl
  exact hr.trans (congrArg some (edgeEnds_refines ready i hr))

private theorem mapM_reads {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ran : xs.mapM f = some ys) : List.Forall₂ (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ran; constructor
  | cons x xs ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨y, hy, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨ys, hys, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    exact .cons hy (ih hys)

/-- Every prepared edge can be looked up by its original boundary index. -/
structure EdgeIds (p : Polygon ℝ) (edges : Array Edge) : Prop where
  size : edges.size = p.vertices.size
  read : ∀ i : p.Index, edges[i.val]? = some (endpointWords p i)

theorem edgeIds_of_mapM {edges : List Edge}
    (ran : (List.range input.size).mapM (edgeEnds input) = some edges) :
    EdgeIds ready.polygon edges.toArray := by
  have reads := mapM_reads ran
  have size : edges.toArray.size = ready.polygon.vertices.size := by
    simpa using reads.length_eq.symm
  refine ⟨size, fun i => ?_⟩
  have hi : i.val < input.size := by simpa using i.isLt
  have he : i.val < edges.toArray.size := size.symm ▸ i.isLt
  have hl : i.val < edges.length := by simpa using he
  have read := reads.get (i := i.val) (by simpa using hi) hl
  rw [Array.getElem?_eq_getElem he]
  apply congrArg some
  apply edgeEnds_refines ready
  simpa using read

theorem EdgeIds.read_iff {p : Polygon ℝ} {edges : Array Edge} (ids : EdgeIds p edges)
    {id : Nat} {ends : Edge} : edges[id]? = some ends ↔
      ∃ i : p.Index, i.val = id ∧ endpointWords p i = ends := by
  constructor
  · intro h
    let k : p.Index := ⟨id, ids.size ▸ (Array.getElem?_eq_some_iff.mp h).1⟩
    exact ⟨k, rfl, Option.some.inj ((ids.read k).symm.trans h)⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ids.read i

theorem EdgeIds.geometry {p : Polygon ℝ} {edges : Array Edge} (ids : EdgeIds p edges) :
    EdgeGeometry edges (vertex p) (exactEdge p) := by
  intro i ends read
  have hi : i < edges.size := (Array.getElem?_eq_some_iff.mp read).1
  let k : p.Index := ⟨i, ids.size ▸ hi⟩
  have eq : ends = endpointWords p k := Option.some.inj (read.symm.trans (ids.read k))
  subst ends
  change (exactEdge p k.val).lower = vertex p (p.endpointIds k).1.val ∧
    (exactEdge p k.val).upper = vertex p (p.endpointIds k).2.val
  simp only [exactEdge_index, vertex_index]
  exact ⟨(p.endpointIds_geometry k).1.symm, (p.endpointIds_geometry k).2.symm⟩

end Seidel.IEEE.Binary64.GuardedMap
