import Seidel.IEEE.GuardedEdgeRef
import Seidel.BoundaryTrace
import Seidel.IEEE.GuardedTopology

namespace Seidel.IEEE.Binary64.GuardedMap

open private sideAlong incident enters anchor buckets from Seidel.IEEE.GuardedMap
open private Polygon.IndexedMap.wallIds Polygon.IndexedMap.enterBucket Polygon.IndexedMap.entersCell
  from Seidel.PhaseAnchors
open private cellForms orientationForm AffineForm AffineForm.mk AffineForm.xCoeff AffineForm.yCoeff
  AffineForm.offset AffineForm.eval AffineForm.neg AffineForm.eval_neg orientationForm_eval
  from Seidel.CellGeometry

/-- The exact direction from one tagged vertex to another. -/
def rayDirection (v : Nat → Point ℝ) (q toward : Nat) : Point ℝ :=
  ⟨(v toward).x - (v q).x, (v toward).y - (v q).y⟩

private noncomputable def raySide (edge : Segment ℝ) (q d : Point ℝ) : ℝ :=
  if edge.orient q = 0 then edge.orientDir d else edge.orient q

private theorem sideAlong_sound {points : Array (Point Float)} {es : Array Edge}
    {v : Nat → Point ℝ} {e : Nat → Segment ℝ} {ε : ℝ} (edges : EdgeGeometry es v e)
    (coord : ∀ {i a}, points[i]? = some a → v i = GuardedNode.sweepPoint Interval.modelValue ε a)
    {edge q toward : Nat} {sign : Ordering} (ran : sideAlong points es edge q toward = some sign) :
    let side := raySide (e edge) (v q) (rayDirection v q toward)
    (sign = .lt ∧ side < 0) ∨ (sign = .gt ∧ 0 < side) := by
  obtain ⟨ids, read, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨a, ha, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨b, hb, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨p, hp, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨r, hr, ran⟩ := Option.bind_eq_some_iff.mp ran
  have ends := edges read
  have tested {i t} (ht : points[i]? = some t) (test : guardedOrientation a b t = some sign) :
      (sign = .lt ∧ (e edge).orient (v i) < 0) ∨
        (sign = .gt ∧ 0 < (e edge).orient (v i)) := by
    have eq : (e edge).orient (v i) =
        (Interval.modelValue b.x - Interval.modelValue a.x) * (Interval.modelValue t.y - Interval.modelValue a.y) -
        (Interval.modelValue b.y - Interval.modelValue a.y) * (Interval.modelValue t.x - Interval.modelValue a.x) := by
      simp only [Segment.orient, ends.1, ends.2, coord ha, coord hb, coord ht, GuardedNode.sweepPoint]
      ring
    rw [eq]
    exact guardedOrientation_sound Interval.nativeContract a b t test
  dsimp only
  by_cases hit : incident ids q = true
  · have choices := tested hr (by simpa [guardedDirectionalSide, hit] using ran)
    have on : (e edge).orient (v q) = 0 := by
      rcases (by simpa [incident] using hit : q = ids.1 ∨ q = ids.2) with rfl | rfl
      · simp [← ends.1, Segment.orient]
      · simp [← ends.2, Segment.orient]
        ring
    have step : (e edge).orientDir (rayDirection v q toward) = (e edge).orient (v toward) := by
      rw [← sub_zero ((e edge).orient (v toward)), ← on]
      simp only [Segment.orientDir, Segment.orient, rayDirection]
      ring
    simpa [raySide, on, step] using choices
  · have choices := tested hp (by simpa [guardedDirectionalSide, hit] using ran)
    rcases choices with ⟨same, neg⟩ | ⟨same, pos⟩
    · exact .inl ⟨same, by simpa [raySide, neg.ne] using neg⟩
    · exact .inr ⟨same, by simpa [raySide, pos.ne'] using pos⟩

private def gate {α : Type} (o : Option α) (test : α → Prop) : Prop :=
  ∀ a, o = some a → test a

private def walls (c : GuardedCell) (v : Nat → Point ℝ) (q d : Point ℝ) : Prop :=
  gate c.bottom (fun i => (v i).y < q.y ∨ (v i).y = q.y ∧ 0 < d.y) ∧
  gate c.top (fun i => q.y < (v i).y ∨ q.y = (v i).y ∧ d.y < 0)

private def rayForm (f : AffineForm ℝ) (q d : Point ℝ) : Prop :=
  0 < AffineForm.eval f q ∨ AffineForm.eval f q = 0 ∧ 0 < AffineForm.xCoeff f * d.x + AffineForm.yCoeff f * d.y

private theorem bottom_form (a q d : Point ℝ) :
    rayForm (AffineForm.mk 0 1 (-a.y)) q d ↔ a.y < q.y ∨ a.y = q.y ∧ 0 < d.y := by
  simp [rayForm, AffineForm.eval]
  grind

private theorem top_form (a q d : Point ℝ) :
    rayForm (AffineForm.mk 0 (-1) a.y) q d ↔ q.y < a.y ∨ q.y = a.y ∧ d.y < 0 := by
  simp [rayForm, AffineForm.eval]
  grind

private theorem directionForm (s : Segment ℝ) (d : Point ℝ) :
    AffineForm.xCoeff (orientationForm s) * d.x + AffineForm.yCoeff (orientationForm s) * d.y = s.orientDir d := by
  simp only [orientationForm, Segment.orientDir]
  ring

private theorem left_form (s : Segment ℝ) (q d : Point ℝ) :
    rayForm (AffineForm.neg (orientationForm s)) q d ↔ raySide s q d < 0 := by
  have step : AffineForm.xCoeff (AffineForm.neg (orientationForm s)) * d.x +
      AffineForm.yCoeff (AffineForm.neg (orientationForm s)) * d.y = -s.orientDir d := by
    rw [← directionForm]
    simp [AffineForm.neg, add_comm]
  by_cases zero : s.orient q = 0 <;>
    simp [rayForm, AffineForm.eval_neg, orientationForm_eval, step, raySide, zero]

private theorem right_form (s : Segment ℝ) (q d : Point ℝ) :
    rayForm (orientationForm s) q d ↔ 0 < raySide s q d := by
  by_cases zero : s.orient q = 0 <;>
    simp [rayForm, orientationForm_eval, directionForm, raySide, zero]

private theorem entersAlong_gates (c : GuardedCell) (v : Nat → Point ℝ) (e : Nat → Segment ℝ)
    (q d : Point ℝ) :
    (geometry v e c).entersAlong q d = true ↔ walls c v q d ∧
      gate c.left (fun i => raySide (e i) q d < 0) ∧ gate c.right (fun i => 0 < raySide (e i) q d) := by
  rw [Trapezoid.entersAlong, List.all_eq_true]
  simp only [decide_eq_true_eq]
  change (∀ f ∈ cellForms (geometry v e c), rayForm f q d) ↔ _
  rcases c with ⟨lo, hi, l, r⟩
  cases lo <;> cases hi <;> cases l <;> cases r <;>
    simp [geometry, cellForms, walls, gate, bottom_form, top_form, left_form, right_form, and_assoc]

private theorem walls_iff {c : GuardedCell} {v : Nat → Point ℝ} {q : Nat} {d : Point ℝ}
    {up : Bool} (direction : if up then 0 < d.y else d.y < 0)
    (bucket : c.bottom = some q ∨ c.top = some q)
    (proper : ∀ {b t}, c.bottom = some b → c.top = some t → (v b).y < (v t).y) :
    walls c v (v q) d ↔ (if up then c.bottom else c.top) = some q := by
  cases up <;> cases hb : c.bottom <;> cases ht : c.top <;>
    simp_all [walls, gate] <;> grind

private theorem checkedSide {points : Array (Point Float)} {es : Array Edge}
    {v : Nat → Point ℝ} {e : Nat → Segment ℝ} {ε : ℝ} (edges : EdgeGeometry es v e)
    (coord : ∀ {i a}, points[i]? = some a → v i = GuardedNode.sweepPoint Interval.modelValue ε a)
    {q toward : Nat} (key : Option Nat) (left : Bool) {ok : Bool}
    (ran : (match key with
      | none => some true
      | some edge => (sideAlong points es edge q toward).map
          (fun sign => sign == (if left then Ordering.lt else Ordering.gt))) = some ok) :
    ok = true ↔ gate key (fun i => if left then raySide (e i) (v q) (rayDirection v q toward) < 0
      else 0 < raySide (e i) (v q) (rayDirection v q toward)) := by
  cases key with
  | none => cases ran; simp [gate]
  | some key =>
    obtain ⟨sign, hr, mapped⟩ := Option.map_eq_some_iff.mp ran
    subst ok
    have h := sideAlong_sound edges coord hr
    dsimp only at h
    rcases h with ⟨rfl, neg⟩ | ⟨rfl, pos⟩ <;> cases left <;>
      simp [gate, *, lt_asymm]

/-- For a candidate in the vertex's wall bucket, the endpoint-ID and
determinant tests agree with the exact four half-plane tests along the ray.
Ordered walls follow from any interior point of the live cell. -/
theorem enters_refinesWith {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)
    {es : Array Edge} {edgeAt : Nat → Segment ℝ} (edges : EdgeGeometry es (vertex ready.polygon) edgeAt)
    {m : GuardedMap} {q toward id : Nat} {up ok : Bool} {c : GuardedCell}
    (live : m.cell id = some c)
    (bucket : c.bottom = some q ∨ c.top = some q)
    (proper : ∀ {b t}, c.bottom = some b → c.top = some t →
      (vertex ready.polygon b).y < (vertex ready.polygon t).y)
    (direction : if up then (vertex ready.polygon q).y < (vertex ready.polygon toward).y
      else (vertex ready.polygon toward).y < (vertex ready.polygon q).y)
    (ran : enters m input es q toward id up = some ok) :
    ok = (geometry (vertex ready.polygon) edgeAt c).entersAlong
      (vertex ready.polygon q) (rayDirection (vertex ready.polygon) q toward) := by
  let v := vertex ready.polygon
  let d := rayDirection v q toward
  have coord {i a} (h : input[i]? = some a) :
      v i = GuardedNode.sweepPoint Interval.modelValue (Interval.modelValue s.shear) a := by
    rw [show v i = s.vertex i from congrFun (vertex_eq_sweep ready) i]
    exact ready.coord h
  have move : if up then 0 < d.y else d.y < 0 := by
    cases up <;> simpa [d, v, rayDirection, sub_pos, sub_neg] using direction
  have wallsTest := walls_iff (v := v) move bucket proper
  apply Bool.eq_iff_iff.mpr
  rw [entersAlong_gates]
  rw [wallsTest]
  simp only [enters, live, bind, Option.bind] at ran
  by_cases miss : (if up then c.bottom else c.top) ≠ some q
  · rw [ite_eq_left miss] at ran
    cases ran
    simp [miss]
  · have matchWall := not_not.mp miss
    rw [ite_eq_right miss] at ran
    simp only [matchWall, true_and]
    cases hl : c.left with
    | none =>
      rw [hl] at ran
      simp only [gate, reduceCtorEq, IsEmpty.forall_iff, implies_true, true_and]
      exact checkedSide edges coord c.right false (q := q) (toward := toward) ran
    | some edge =>
      rw [hl] at ran
      obtain ⟨left, checked, ran⟩ := Option.bind_eq_some_iff.mp ran
      have lhs := checkedSide edges coord (some edge) true (q := q) (toward := toward) checked
      cases left
      · cases ran
        simp only [ite_true] at lhs
        simp [show ¬ _ from fun h => Bool.false_ne_true (lhs.mpr h)]
      · have lhs := lhs.mp rfl
        simp only [ite_true] at lhs
        simp only [lhs, true_and]
        exact checkedSide edges coord c.right false (q := q) (toward := toward) ran

theorem enters_refines {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)
    {es : Array Edge} (ids : EdgeIds ready.polygon es)
    {m : GuardedMap} {q toward id : Nat} {up ok : Bool} {c : GuardedCell}
    (live : m.cell id = some c)
    (bucket : c.bottom = some q ∨ c.top = some q)
    (proper : ∀ {b t}, c.bottom = some b → c.top = some t →
      (vertex ready.polygon b).y < (vertex ready.polygon t).y)
    (direction : if up then (vertex ready.polygon q).y < (vertex ready.polygon toward).y
      else (vertex ready.polygon toward).y < (vertex ready.polygon q).y)
    (ran : enters m input es q toward id up = some ok) :
    ok = (geometry (vertex ready.polygon) (exactEdge ready.polygon) c).entersAlong
      (vertex ready.polygon q) (rayDirection (vertex ready.polygon) q toward) := by
  exact enters_refinesWith ready ids.geometry live bucket proper direction ran

theorem ordered_walls_of_interior {v : Nat → Point ℝ} {e : Nat → Segment ℝ} {c : GuardedCell}
    {p : Point ℝ} (inside : (geometry v e c).Interior p) {b t : Nat}
    (bot : c.bottom = some b) (top : c.top = some t) : (v b).y < (v t).y := by
  have low : (v b).y < p.y := by simpa [geometry, bot] using inside.1
  have high : p.y < (v t).y := by simpa [geometry, top] using inside.2.1
  exact low.trans high

/-- Both bucket builders prepend the same live wall IDs in history-slot order. -/
theorem buckets_refines {p : Polygon ℝ} {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) : buckets m p.vertices.size = ref.wallBuckets := by
  simp only [buckets, Polygon.IndexedMap.wallBuckets, Polygon.IndexedMap.anchorEvents,
    List.foldl_flatMap, rep.size, List.foldl_map]
  congr 1
  funext acc id
  rw [cell_eq rep]
  cases live : ref.map.history.cell? id with
  | none => simp [Polygon.IndexedMap.wallIds, live]
  | some g =>
    cases read : ref.indices[id]? with
    | none => simp [Polygon.IndexedMap.wallIds, live, read]
    | some c =>
      cases bot : c.bottom <;> cases top : c.top <;>
        simp [Polygon.IndexedMap.wallIds, Polygon.IndexedMap.enterBucket, live, read, tags, bot, top]

private theorem anchor_find {m : GuardedMap} {points : Array (Point Float)} {es : Array Edge}
    {q toward : Nat} {up : Bool} (f : CellId → Bool) {xs : List CellId}
    (same : ∀ i ∈ xs, ∀ {result}, enters m points es q toward i up = some result → f i = result)
    {answer : Option CellId} (ran : anchor m points es q toward up xs = some answer) :
    xs.find? f = answer := by
  induction xs with
  | nil => cases ran; rfl
  | cons i xs ih =>
    obtain ⟨yes, read, ran⟩ := Option.bind_eq_some_iff.mp ran
    have test := same i List.mem_cons_self read
    rw [List.find?_cons, test]
    cases yes
    · exact ih (fun j hj => same j (List.mem_cons_of_mem _ hj)) ran
    · exact Option.some.inj ran

private theorem origin_tag {p : Polygon ℝ} {q : p.Index} {o : Option p.Index}
    (h : o.map p.vertex = some (p.vertex q)) : o.map Fin.val = some q.val := by
  obtain ⟨i, read, eq⟩ := Option.map_eq_some_iff.mp h
  have same := p.heights (a₁ := i) (a₂ := q) (congrArg Point.y eq)
  simp [read, same]

/-- The first accepted hint, including a successful empty search, agrees
with the exact phase lookup on the corresponding wall bucket. -/
theorem anchor_refines {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)
    {es : Array Edge} (ids : EdgeIds ready.polygon es)
    {m : GuardedMap} {ref : ready.polygon.IndexedMap} (rep : Represents m ref)
    (verified : ref.Verified)
    (nonempty : ∀ {id c}, ref.map.history.cell? id = some c → ∃ p, c.Interior p)
    (q toward : ready.polygon.Index) {up : Bool}
    (direction : if up then (ready.polygon.vertex q).y < (ready.polygon.vertex toward).y
      else (ready.polygon.vertex toward).y < (ready.polygon.vertex q).y)
    {answer : Option CellId}
    (ran : anchor m input es q.val toward.val up ((buckets m input.size)[q.val]?.getD []) = some answer) :
    ref.findAnchor ref.wallBuckets q (rayDirection (vertex ready.polygon) q.val toward.val) = answer := by
  rw [← ready.polygon_size, buckets_refines rep] at ran
  unfold Polygon.IndexedMap.findAnchor
  apply anchor_find _ _ ran
  intro id mem ok read
  obtain ⟨g, hg, wall⟩ := (Polygon.IndexedMap.mem_wallBuckets verified q id).mp mem
  obtain ⟨c, hc, rfl⟩ := verified.2 hg
  have live : m.cell id = some (tags c) := by simp [cell_eq rep, hg, hc]
  have walls : (tags c).bottom = some q.val ∨ (tags c).top = some q.val :=
    wall.imp (fun h => origin_tag h) (fun h => origin_tag h)
  obtain ⟨p, inside⟩ := nonempty hg
  have sample : (geometry (vertex ready.polygon) (exactEdge ready.polygon) (tags c)).Interior p := by
    simpa using inside
  have result := enters_refines ready ids live walls (ordered_walls_of_interior sample)
    (by simpa only [vertex_index] using direction) read
  simpa [Polygon.IndexedMap.entersCell, hg] using result.symm

theorem endpointWords_direction (p : Polygon ℝ) (i : p.Index) :
    if (endpointWords p i).1 == i.val then (p.vertex i).y < (p.vertex (p.next i)).y
    else (p.vertex (p.next i)).y < (p.vertex i).y := by
  have ne : (p.next i).val ≠ i.val := fun e => p.next_ne i (Fin.ext e)
  by_cases up : (p.vertex i).y < (p.vertex (p.next i)).y
  · simp [endpointWords, Polygon.endpointIds, up]
  · have down := lt_of_le_of_ne (le_of_not_gt up)
        (fun eq => p.next_ne i (p.heights eq))
    simp [endpointWords, Polygon.endpointIds, up, ne, down]

theorem sweepVector_eq (p : Polygon ℝ) (i : p.Index) :
    (p.sweepDir i).vector (p.edge i) = rayDirection (vertex p) i.val (p.next i).val := by
  by_cases up : (p.vertex i).y < (p.vertex (p.next i)).y <;>
    simp [Polygon.sweepDir, Polygon.edge, Segment.between, LinkedMap.SweepDir.vector,
      Segment.direction, rayDirection, up]

theorem anchor_at_edge {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)
    {es : Array Edge} (ids : EdgeIds ready.polygon es)
    {m : GuardedMap} {ref : ready.polygon.IndexedMap} (rep : Represents m ref)
    (verified : ref.Verified)
    (nonempty : ∀ {id c}, ref.map.history.cell? id = some c → ∃ p, c.Interior p)
    (i : ready.polygon.Index) {answer : Option CellId}
    (ran : anchor m input es i.val (nextVertex input.size i.val)
      ((endpointWords ready.polygon i).1 == i.val) ((buckets m input.size)[i.val]?.getD []) = some answer) :
    ref.findAnchor ref.wallBuckets i ((ready.polygon.sweepDir i).vector (ready.polygon.edge i)) = answer := by
  rw [sweepVector_eq]
  rw [nextVertex_index ready] at ran
  exact anchor_refines ready ids rep verified nonempty i (ready.polygon.next i)
    (endpointWords_direction ready.polygon i) ran

end Seidel.IEEE.Binary64.GuardedMap
