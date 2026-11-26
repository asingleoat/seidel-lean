import Seidel.IndexedMap
import Seidel.ReadOnlyThread
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace TrapezoidMap

/-- A cell entered from an already inserted vertex has a horizontal wall
anchored at that vertex. This includes a wedge of zero width at the vertex. -/
theorem entered_cell_has_origin {m : TrapezoidMap K} {edges : List (Segment K)}
    (valid : m.Realizes edges) (nc : NonCrossingPrefix edges) (distinct : DistinctVertexHeights edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c)
    (bounds : c.BoundsFrom edges (IsVertex edges)) {p d : Point K}
    (vertex : IsVertex edges p) (entered : c.entersAlong p d = true) :
    c.bottom = some p ∨ c.top = some p := by
  obtain ⟨r, hr, along⟩ := (c.entersAlong_iff p d).mp entered
  have weak := c.weakInterior_of_ray p d hr along
  have notInside : ¬ c.Interior p := by
    intro inside
    obtain ⟨s, mem, endpoint⟩ := vertex
    exact valid.interiorOff live inside (Or.inl ⟨s, mem, s.onSegment_at_endpoint endpoint⟩)
  have distinctSide (t : Segment K) (side : c.left = some t ∨ c.right = some t)
      (between : c.BetweenWalls p.y) : p.x ≠ t.xAt p.y := by
    intro eq
    have strict := bounds.strictHeight side between
    rcases vertex_on_segment_is_endpoint nc (bounds.side t side).1 vertex ⟨strict.1.le, strict.2.le, eq⟩ with h | h
    · exact strict.1.ne' (congrArg Point.y h)
    · exact strict.2.ne (congrArg Point.y h)
  have atWall : ¬ c.BetweenWalls p.y := by
    intro height
    apply notInside
    refine (c.interior_iff_betweenWalls p).mpr ⟨height, ?_, ?_⟩
    · cases left : c.left with
      | none => trivial
      | some t =>
        exact lt_of_le_of_ne (by simpa [left] using weak.2.2.1)
          (distinctSide t (Or.inl left) height).symm
    · cases right : c.right with
      | none => trivial
      | some t =>
        exact lt_of_le_of_ne (by simpa [right] using weak.2.2.2)
          (distinctSide t (Or.inr right) height)
  by_contra absent
  have lower : c.bottom.elim True (fun b => b.y < p.y) := by
    cases h : c.bottom with
    | none => trivial
    | some b =>
      apply lt_of_le_of_ne (by simpa [h] using weak.1)
      intro eq
      have same := distinct b p (bounds.wall _ (Or.inl h)) vertex eq
      exact absent (Or.inl (same ▸ h))
  have upper : c.top.elim True (fun b => p.y < b.y) := by
    cases h : c.top with
    | none => trivial
    | some b =>
      apply lt_of_le_of_ne (by simpa [h] using weak.2.1)
      intro eq
      have same := distinct b p (bounds.wall _ (Or.inr h)) vertex eq.symm
      exact absent (Or.inr (same ▸ h))
  exact atWall ⟨lower, upper⟩

end TrapezoidMap

namespace Polygon.IndexedMap

variable {P : Polygon K}

private def wallIds (m : P.IndexedMap) (id : CellId) : List P.Index :=
  match m.map.history.cell? id, m.indices[id]? with
  | some _, some tags => tags.bottom.toList ++ tags.top.toList
  | _, _ => []

/-- Each live history slot contributes its finite lower and upper wall origins. -/
def anchorEvents (m : P.IndexedMap) : List (P.Index × CellId) :=
  (List.range m.map.history.nodes.size).flatMap fun id => (m.wallIds id).map (·, id)

private def enterBucket (a : Array (List CellId)) (event : P.Index × CellId) : Array (List CellId) :=
  a.modify event.1.val (event.2 :: ·)

/-- Group live cells by wall origin using the original vertex IDs. -/
def wallBuckets (m : P.IndexedMap) : Array (List CellId) :=
  m.anchorEvents.foldl enterBucket (Array.replicate P.vertices.size [])

def bucket (a : Array (List CellId)) (v : P.Index) : List CellId :=
  a[v.val]?.getD []

omit [Field K] [IsStrictOrderedRing K] in
private theorem wallIds_length_le (m : P.IndexedMap) (id : CellId) : (m.wallIds id).length ≤ 2 := by
  unfold wallIds
  split
  · rename_i tags _ _
    cases tags.bottom <;> cases tags.top <;> simp
  · simp

omit [Field K] [IsStrictOrderedRing K] in
/-- Constructing the buckets makes at most two list insertions per history slot. -/
theorem anchorEvents_length_le (m : P.IndexedMap) : m.anchorEvents.length ≤ 2 * m.map.history.nodes.size := by
  have bound (ids : List CellId) :
      (ids.flatMap fun id => (m.wallIds id).map (·, id)).length ≤ 2 * ids.length := by
    induction ids with
    | nil => simp
    | cons i ids ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      have hi := m.wallIds_length_le i
      omega
  simpa [anchorEvents] using bound (List.range m.map.history.nodes.size)

omit [Field K] [IsStrictOrderedRing K] in
private theorem mem_wallIds {m : P.IndexedMap} (verified : m.Verified) (v : P.Index) (id : CellId) :
    v ∈ m.wallIds id ↔ ∃ c, m.map.history.cell? id = some c ∧
      (c.bottom = some (P.vertex v) ∨ c.top = some (P.vertex v)) := by
  cases h : m.map.history.cell? id with
  | none => simp [wallIds, h]
  | some c =>
    obtain ⟨tags, there, rfl⟩ := verified.2 h
    have inj : Function.Injective P.vertex := fun _ _ eq => P.heights (congrArg Point.y eq)
    have tag (o : Option P.Index) : v ∈ o.toList ↔ o.map P.vertex = some (P.vertex v) := by
      cases o with
      | none => simp
      | some u =>
        simp only [Option.toList, List.mem_singleton, Option.map_some, Option.some.injEq]
        exact ⟨fun e => congrArg P.vertex e.symm, fun e => (inj e).symm⟩
    simp [wallIds, h, there, CellIndices.geometry, tag]

omit [Field K] [IsStrictOrderedRing K] in
private theorem mem_anchorEvents {m : P.IndexedMap} (verified : m.Verified) (v : P.Index) (id : CellId) :
    (v, id) ∈ m.anchorEvents ↔ ∃ c, m.map.history.cell? id = some c ∧
      (c.bottom = some (P.vertex v) ∨ c.top = some (P.vertex v)) := by
  simp only [anchorEvents, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨row, _, u, mem, rfl, rfl⟩
    exact (mem_wallIds verified u row).mp mem
  · rintro ⟨c, live, wall⟩
    exact ⟨id, TrapezoidMap.cell_lt_size live, v, (mem_wallIds verified v id).mpr ⟨c, live, wall⟩, rfl, rfl⟩

omit [Field K] [IsStrictOrderedRing K] in
private theorem mem_bucket_fold (v : P.Index) (id : CellId) (events : List (P.Index × CellId))
    (a : Array (List CellId)) (aligned : a.size = P.vertices.size) :
    id ∈ bucket (events.foldl enterBucket a) v ↔ id ∈ bucket a v ∨ (v, id) ∈ events := by
  induction events generalizing a with
  | nil => simp
  | cons event rest ih =>
    obtain ⟨u, j⟩ := event
    rw [List.foldl_cons, ih _ (by simpa [enterBucket] using aligned)]
    have within : v.val < a.size := by rw [aligned]; exact v.isLt
    by_cases same : u = v
    · subst u
      simp only [bucket, enterBucket, Array.getElem?_modify, Array.getElem?_eq_getElem within,
        Option.map_some, Option.getD_some, List.mem_cons, Prod.mk.injEq, true_and, ite_true]
      tauto
    · have indices : u.val ≠ v.val := fun h => same (Fin.ext h)
      simp [bucket, enterBucket, Array.getElem?_modify, indices, Ne.symm same]

omit [Field K] [IsStrictOrderedRing K] in
/-- A bucket consists exactly of the live cells with a wall originating at its vertex. -/
theorem mem_wallBuckets {m : P.IndexedMap} (verified : m.Verified) (v : P.Index) (id : CellId) :
    id ∈ bucket m.wallBuckets v ↔ ∃ c, m.map.history.cell? id = some c ∧
      (c.bottom = some (P.vertex v) ∨ c.top = some (P.vertex v)) := by
  rw [wallBuckets, mem_bucket_fold v id _ _ (by simp)]
  simp [bucket, mem_anchorEvents verified]

open scoped BigOperators

omit [Field K] [IsStrictOrderedRing K] in
private theorem sum_bucket_lengths (events : List (P.Index × CellId)) (a : Array (List CellId))
    (aligned : a.size = P.vertices.size) :
    (∑ v : P.Index, (bucket (events.foldl enterBucket a) v).length) =
      (∑ v : P.Index, (bucket a v).length) + events.length := by
  induction events generalizing a with
  | nil => simp
  | cons event events ih =>
    obtain ⟨u, id⟩ := event
    rw [List.foldl_cons, ih _ (by simpa [enterBucket] using aligned)]
    have each (v : P.Index) : (bucket (enterBucket a (u, id)) v).length =
        (bucket a v).length + if u = v then 1 else 0 := by
      have within : v.val < a.size := by rw [aligned]; exact v.isLt
      by_cases same : u = v
      · subst u
        simp [bucket, enterBucket, Array.getElem?_modify, Array.getElem?_eq_getElem within]
      · have indices : u.val ≠ v.val := fun h => same (Fin.ext h)
        simp [bucket, enterBucket, Array.getElem?_modify, indices, same]
    simp [each, Finset.sum_add_distrib, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

omit [Field K] [IsStrictOrderedRing K] in
/-- A pass that scans every vertex bucket at most once tests at most
two candidate cells per history slot in total. -/
theorem wallBuckets_total_length_le (m : P.IndexedMap) :
    (∑ v : P.Index, (bucket m.wallBuckets v).length) ≤ 2 * m.map.history.nodes.size := by
  rw [wallBuckets, sum_bucket_lengths _ _ (by simp)]
  simpa [bucket] using m.anchorEvents_length_le

section AnchorOperation

variable {R : Type} [Ring R] [LinearOrder R] {Q : Polygon R}

private def entersCell (m : Q.IndexedMap) (v : Q.Index) (d : Point R) (id : CellId) : Bool :=
  match m.map.history.cell? id with
  | some c => c.entersAlong (Q.vertex v) d
  | none => false

/-- Find a directional endpoint hint by checking only the cells at its wall origin. -/
def findAnchor (m : Q.IndexedMap) (buckets : Array (List CellId)) (v : Q.Index) (d : Point R) : Option CellId :=
  (bucket buckets v).find? (m.entersCell v d)

end AnchorOperation

theorem findAnchor_correct {m : P.IndexedMap} (verified : m.Verified)
    {edges : List (Segment K)} (good : m.map.CorrectPrefix edges)
    (nc : NonCrossingPrefix edges) (distinct : DistinctVertexHeights edges)
    (v : P.Index) (vertex : IsVertex edges (P.vertex v)) {d : Point K} (nonhorizontal : d.y ≠ 0)
    {r : K} (positive : 0 < r)
    (off : ∀ ε : K, 0 < ε → ε < r → ¬ OnMapBoundary edges ((P.vertex v).advance d ε)) :
    ∃ id, m.findAnchor m.wallBuckets v d = some id ∧
      m.map.history.locateAlongFrom 0 (P.vertex v) d = some id := by
  obtain ⟨id, c, t, live, ht, along⟩ := good.realizes_map.exists_cell_on_ray (P.vertex v) d positive off
  have entered := (c.entersAlong_iff (P.vertex v) d).mpr ⟨t, ht, along⟩
  have hasWall := TrapezoidMap.entered_cell_has_origin good.realizes_map nc distinct live
    (by simpa only [List.not_mem_nil, or_false] using good.bounds live) vertex entered
  have mem := (mem_wallBuckets verified v id).mpr ⟨c, live, hasWall⟩
  have accepts : m.entersCell v d id = true := by simp [entersCell, live, entered]
  cases success : m.findAnchor m.wallBuckets v d with
  | some found =>
    unfold findAnchor at success
    have foundTest := List.find?_some success
    unfold entersCell at foundTest
    split at foundTest
    next c hc =>
      obtain ⟨t', ht', along'⟩ := (c.entersAlong_iff (P.vertex v) d).mp foundTest
      exact ⟨found, rfl, TrapezoidMap.Locates.locateAlong_of_ray good.locates nonhorizontal ht'
        (fun ε hε h => ⟨c, hc, along' ε hε h⟩)⟩
    next => contradiction
  | none => exact False.elim (List.find?_eq_none.mp success id mem accepts)

/-- A missing edge incident to a present vertex can start a read-only
thread from its bucket. Both directional answers agree with root searches. -/
theorem thread_from_anchor {m : P.IndexedMap} (verified : m.Verified)
    {edges : List (Segment K)} (good : m.map.CorrectPrefix edges)
    (nc : NonCrossingPrefix edges) (distinct : DistinctVertexHeights edges)
    (dir : LinkedMap.SweepDir) (v : P.Index) {s : Segment K}
    (source : P.vertex v = dir.start s) (vertex : IsVertex edges (P.vertex v))
    (misses : ∀ t ∈ edges, s.NonCrossing t)
    (walls : Finset (Point K)) (cover : ∀ p, CrossesExtension edges s p → p ∈ walls) :
    ∃ start dest rows, m.findAnchor m.wallBuckets v (dir.vector s) = some start ∧
      m.map.history.locateAlongFrom 0 (dir.start s) (dir.vector s) = some start ∧
      dir.readOnlyThread m.map s start = some (dest, rows) ∧
      m.map.history.locateAlongFrom 0 (dir.finish s) (dir.reverse.vector s) = some dest ∧
      1 ≤ rows ∧ rows ≤ walls.card + 1 := by
  obtain ⟨r, hr, off⟩ := dir.start_ray_off_boundary misses
  obtain ⟨start, anchor, startRoot⟩ := findAnchor_correct verified good nc distinct v vertex
    (dir.nonhorizontal s) hr (by simpa only [source] using off)
  rw [source] at startRoot
  obtain ⟨dest, rows, ran, destRoot, pos, bound⟩ := dir.readOnlyThread_correct good misses distinct startRoot walls cover
  exact ⟨start, dest, rows, anchor, startRoot, ran, destRoot, pos, bound⟩

end Polygon.IndexedMap
end Seidel
