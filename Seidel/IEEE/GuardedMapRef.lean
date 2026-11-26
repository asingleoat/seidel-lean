import Seidel.IEEE.GuardedMap
import Seidel.IEEE.GuardedSweep
import Seidel.DivisionFree.Predicates
import Seidel.ReadOnlyThread

namespace Seidel.IEEE.Binary64.GuardedMap

open private incident andThen firstInSlice nextCell successors connect repair from Seidel.IEEE.GuardedMap
open private Trapezoid.overlapAt Trapezoid.combineBounds from Seidel.WallOverlap
open private LinkedMap.walkThread from Seidel.Neighbors
open private LinkedMap.SweepDir.walkTo LinkedMap.SweepDir.adj from Seidel.ReadOnlyThread

def tags {p : Polygon ℝ} (c : p.CellIndices) : GuardedCell :=
  ⟨c.bottom.map Fin.val, c.top.map Fin.val, c.left.map Fin.val, c.right.map Fin.val⟩

noncomputable def vertex (p : Polygon ℝ) (i : Nat) : Point ℝ :=
  p.vertices[i]?.getD ⟨0, 0⟩

@[simp] theorem vertex_index (p : Polygon ℝ) (i : p.Index) : vertex p i.val = p.vertex i := by
  simp [vertex, Polygon.vertex]

/-- Bounds and links agree with the reference index. Every decision has
the same successors and names the corresponding exact vertex or edge. -/
structure Represents {p : Polygon ℝ} (m : GuardedMap) (ref : p.IndexedMap) : Prop where
  bounds : m.bounds = ref.indices.map tags
  links : m.links = ref.map.links
  size : m.nodes.size = ref.map.history.nodes.size
  nodes : ∀ {i : Nat} {node}, m.nodes[i]? = some node →
    ∃ exact, ref.map.history.nodes[i]? = some exact ∧ GuardedNode.Presents (vertex p) node exact

theorem represents_empty (p : Polygon ℝ) :
    Represents ({} : GuardedMap) (Polygon.IndexedMap.empty p) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp [Polygon.IndexedMap.empty, tags]
  · intro i node stored
    have hi : i < 1 := (Array.getElem?_eq_some_iff.mp stored).1
    have : i = 0 := by omega
    subst i
    have same : GuardedNode.sink = node := Option.some.inj stored
    subst node
    exact ⟨_, rfl, .sink {}⟩

/- The numeric proof needs no assumption about how a candidate support or
   wall was found. IDs are interpreted as the corresponding exact data. -/
def EdgeGeometry (edges : Array Edge) (v : Nat → Point ℝ) (e : Nat → Segment ℝ) : Prop :=
  ∀ {i : Nat} {ends}, edges[i]? = some ends →
    (e i).lower = v ends.1 ∧ (e i).upper = v ends.2

def BoxGeometry (boxes : Array Box) (v : Nat → Point ℝ) : Prop :=
  ∀ {i : Nat} {b}, boxes[i]? = some b → b.Encloses Interval.modelValue (v i)

def HeightGeometry (points : Array (Point Float)) (v : Nat → Point ℝ) : Prop :=
  ∀ {i j r}, heightLess points i j = some r → (r = true ↔ (v i).y < (v j).y)

theorem heightGeometry_of_valid {s : GuardedSweep} {points} (ready : s.Valid points) :
    HeightGeometry points s.vertex := by
  intro i j r ran
  obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨b, hb, hr⟩ := Option.bind_eq_some_iff.mp rest
  exact (guardedHeightLess_sound Interval.nativeContract hr).trans (ready.height ha hb).symm

def supportsLeft (e : Nat → Segment ℝ) (h : ℝ) :
    Option Nat → Option Nat → Prop
  | some i, some j => (e i).xAt h < (e j).xAt h
  | _, _ => True

private theorem xAt_incident {v : Nat → Point ℝ} {s : Segment ℝ} {ends : Edge} {wall : Nat}
    (h : s.lower = v ends.1 ∧ s.upper = v ends.2) (on : incident ends wall = true) :
    s.xAt (v wall).y = (v wall).x := by
  simp only [incident, Bool.or_eq_true, beq_iff_eq] at on
  rcases on with eq | eq
  · rw [eq, ← h.1, Segment.xAt_lower]
  · rw [eq, ← h.2, Segment.xAt_upper]

theorem leftOf_sound {es : Array Edge} {boxes : Array Box} {v : Nat → Point ℝ}
    {e : Nat → Segment ℝ} (he : EdgeGeometry es v e) (hb : BoxGeometry boxes v)
    {wall : Nat} {left right : Option Nat} {result : Bool}
    (ran : leftOf es boxes wall left right = some result) :
    result = true ↔ supportsLeft e (v wall).y left right := by
  cases left with
  | none => cases right <;> cases ran <;> simp [supportsLeft]
  | some i =>
    cases right with
    | none => cases ran; simp [supportsLeft]
    | some j =>
      simp only [leftOf] at ran
      by_cases same : i = j
      · simp only [same, ite_true] at ran
        cases ran
        simp [supportsLeft, same]
      · simp only [same, ite_false] at ran
        obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨b, hb', rest⟩ := Option.bind_eq_some_iff.mp rest
        by_cases hit : (incident a wall && incident b wall) = true
        · simp only [hit, ite_true] at rest
          have both := Bool.and_eq_true_iff.mp hit
          have l := xAt_incident (he ha) both.1
          have r := xAt_incident (he hb') both.2
          cases rest
          simp [supportsLeft, l, r]
        · simp only [hit] at rest
          obtain ⟨q, hq, rest⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨al, hal, rest⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨au, hau, rest⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨bl, hbl, rest⟩ := Option.bind_eq_some_iff.mp rest
          obtain ⟨bu, hbu, rest⟩ := Option.bind_eq_some_iff.mp rest
          have encl₁ := hb hal
          have encl₂ := hb hau
          have encl₃ := hb hbl
          have encl₄ := hb hbu
          rw [← (he ha).1] at encl₁
          rw [← (he ha).2] at encl₂
          rw [← (he hb').1] at encl₃
          rw [← (he hb').2] at encl₄
          exact guardedWallLess_sound Interval.nativeContract encl₁ encl₂ encl₃ encl₄ (hb hq).2 rest

def geometry (v : Nat → Point ℝ) (e : Nat → Segment ℝ) (c : GuardedCell) : Trapezoid ℝ :=
  ⟨c.bottom.map v, c.top.map v, c.left.map e, c.right.map e⟩

private theorem andThen_sound {a : Option Bool} {b : Unit → Option Bool} {x y : Prop}
    (ha : ∀ r, a = some r → (r = true ↔ x)) (hb : ∀ r, b () = some r → (r = true ↔ y))
    {r : Bool} (ran : andThen a b = some r) : r = true ↔ x ∧ y := by
  obtain ⟨l, hl, rest⟩ := Option.bind_eq_some_iff.mp ran
  cases l
  · cases rest
    simp [← ha false hl]
  · simp only [ite_true] at rest
    have yes := (ha true hl).mp rfl
    simpa [yes] using hb r rest

theorem insideSlice_sound {es : Array Edge} {boxes : Array Box} {v : Nat → Point ℝ}
    {e : Nat → Segment ℝ} (he : EdgeGeometry es v e) (hb : BoxGeometry boxes v)
    {edge wall : Nat} {c : GuardedCell} {r : Bool}
    (ran : insideSlice es boxes edge wall c = some r) :
    r = true ↔ (geometry v e c).OpenSlice (v wall).y ((e edge).xAt (v wall).y) := by
  unfold insideSlice at ran
  have same := andThen_sound (fun _ h => leftOf_sound he hb h) (fun _ h => leftOf_sound he hb h) ran
  cases hl : c.left <;> cases hr : c.right <;>
    simpa [Trapezoid.OpenSlice, geometry, supportsLeft, hl, hr] using same

private theorem overlap_conditions (e : Nat → Segment ℝ) (v : Nat → Point ℝ)
    (a b : GuardedCell) (h : ℝ) :
    Trapezoid.overlapAt (geometry v e a) (geometry v e b) h = true ↔
      supportsLeft e h a.left a.right ∧ supportsLeft e h a.left b.right ∧
      supportsLeft e h b.left a.right ∧ supportsLeft e h b.left b.right := by
  cases hl : a.left <;> cases hr : a.right <;> cases il : b.left <;> cases ir : b.right <;>
    simp [Trapezoid.overlapAt, Trapezoid.combineBounds, geometry, supportsLeft, hl, hr, il, ir]
  all_goals tauto

theorem sharesWall_sound {es : Array Edge} {boxes : Array Box} {v : Nat → Point ℝ}
    {e : Nat → Segment ℝ} (he : EdgeGeometry es v e) (hb : BoxGeometry boxes v)
    {a b : GuardedCell}
    (ids : ∀ {p q}, a.top = some p → b.bottom = some q → v p = v q → p = q)
    {r : Bool} (ran : sharesWall es boxes a b = some r) :
    r = (geometry v e a).sharesWallAbove (geometry v e b) := by
  cases ht : a.top <;> cases hbot : b.bottom <;>
    simp only [sharesWall, Trapezoid.sharesWallAbove, geometry, ht, hbot, Option.map_none,
      Option.map_some] at ran ⊢
  all_goals try solve | exact (Option.some.inj ran).symm
  rename_i p q
  by_cases same : p = q
  · subst q
    simp only [ite_true] at ran
    have branch {i j : Option Nat} {z : Bool} (h : leftOf es boxes p i j = some z) :=
      leftOf_sound he hb h
    have sound := andThen_sound (fun _ h => branch h)
      (fun _ h => andThen_sound (fun _ h => branch h)
        (fun _ h => andThen_sound (fun _ h => branch h) (fun _ h => branch h) h) h) ran
    apply Bool.eq_iff_iff.mpr
    simpa [Trapezoid.overlapAt, geometry] using sound.trans (overlap_conditions e v a b (v p).y).symm
  · have other : v p ≠ v q := fun h => same (ids ht hbot h)
    simpa [same, other] using (Option.some.inj (by simpa only [same, ite_false] using ran)).symm

private theorem firstInSlice_refines {es : Array Edge} {boxes : Array Box} {v : Nat → Point ℝ}
    {e : Nat → Segment ℝ} (he : EdgeGeometry es v e) (hb : BoxGeometry boxes v)
    (m : GuardedMap) (h : TrapezoidMap ℝ)
    (cells : ∀ i, (m.cell i).map (geometry v e) = h.cell? i)
    (edge wall : Nat) (neighbors : List CellId) {id : CellId}
    (ran : firstInSlice m es boxes edge wall neighbors = some id) :
    neighbors.find? (fun i => match h.cell? i with
      | some c => decide (c.OpenSlice (v wall).y ((e edge).xAt (v wall).y))
      | none => false) = some id := by
  induction neighbors with
  | nil => contradiction
  | cons first nodes ih =>
    simp only [firstInSlice] at ran
    rw [List.find?_cons, ← cells first]
    cases hc : m.cell first with
    | none => simpa [hc] using ih (by simpa only [hc] using ran)
    | some c =>
      rw [hc] at ran
      obtain ⟨take, hr, rest⟩ := Option.bind_eq_some_iff.mp ran
      have exactSide := insideSlice_sound he hb hr
      cases take
      · have missed : ¬ (geometry v e c).OpenSlice (v wall).y ((e edge).xAt (v wall).y) := by
          simpa using exactSide.symm
        simpa [hc, missed] using ih rest
      · have found := exactSide.mp rfl
        simpa [hc, found] using rest

private theorem nextCell_refines {es : Array Edge} {boxes : Array Box} {v : Nat → Point ℝ}
    {e : Nat → Segment ℝ} (he : EdgeGeometry es v e) (hb : BoxGeometry boxes v)
    (m : GuardedMap) (r : LinkedMap ℝ) (links : m.links = r.links)
    (cells : ∀ i, (m.cell i).map (geometry v e) = r.history.cell? i)
    (edge wall id : Nat) (up : Bool) {next : Nat}
    (ran : nextCell m es boxes edge wall id up = some next) :
    (if up then LinkedMap.SweepDir.up else LinkedMap.SweepDir.down).nextCell r id
      (v wall).y ((e edge).xAt (v wall).y) = some next := by
  obtain ⟨ns, hm, rest⟩ := Option.bind_eq_some_iff.mp ran
  have found := firstInSlice_refines he hb m r.history cells edge wall _ rest
  rw [links] at hm
  cases up <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, LinkedMap.SweepDir.nextCell,
      LinkedMap.SweepDir.adj, hm, bind, Option.bind]
  all_goals
    rw [← found]
    apply List.find?_congr
    intro id _
    cases r.history.cell? id <;> simp

private theorem nextAbove_eq_up {K : Type} [Field K] [LinearOrder K] (m : LinkedMap K)
    (id : Nat) (y x : K) :
    m.nextAbove id y x = LinkedMap.SweepDir.up.nextCell m id y x := by
  unfold LinkedMap.nextAbove LinkedMap.SweepDir.nextCell
  cases m.links[id]?
  · rfl
  · apply List.find?_congr
    intro j _
    cases m.history.cell? j <;> rfl

theorem thread_refines {es : Array Edge} {boxes : Array Box} {v : Nat → Point ℝ}
    {e : Nat → Segment ℝ} (he : EdgeGeometry es v e) (hb : BoxGeometry boxes v)
    {points : Array (Point Float)} (hv : HeightGeometry points v)
    (m : GuardedMap) (r : LinkedMap ℝ) (links : m.links = r.links)
    (cells : ∀ i, (m.cell i).map (geometry v e) = r.history.cell? i)
    (edge finish : Nat) (upper : (e edge).upper = v finish)
    (ids : ∀ {id c wall}, m.cell id = some c → c.top = some wall →
      (v wall).y = (v finish).y → wall = finish)
    (fuel start : Nat) {rows : List (CellId × GuardedCell)}
    (ran : thread m points es boxes edge finish fuel start = some rows) :
    LinkedMap.walkThread r (e edge) start fuel =
      some (rows.map (fun row => (row.1, geometry v e row.2))) := by
  induction fuel generalizing start rows with
  | zero => contradiction
  | succ fuel ih =>
    simp only [thread] at ran
    obtain ⟨c, hc, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨wall, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
    have hr : r.history.cell? start = some (geometry v e c) := by simp [← cells, hc]
    have topOf : (geometry v e c).top = some (v wall) := by simp [geometry, ht]
    simp only [LinkedMap.walkThread, hr, upper, topOf, bind, Option.bind]
    by_cases done : wall = finish
    · subst wall
      simp only [ite_true] at rest
      cases rest
      simp
    · have wallDistinct : (v wall).y ≠ (v finish).y := fun h => done (ids hc ht h)
      simp only [done, ite_false] at rest
      obtain ⟨earlier, hearly, rest⟩ := Option.bind_eq_some_iff.mp rest
      cases earlier
      · contradiction
      · simp only [ite_true] at rest
        obtain ⟨next, hn, rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨more, hm, rest⟩ := Option.bind_eq_some_iff.mp rest
        cases rest
        have move := nextCell_refines he hb m r links cells edge wall start true hn
        have below := (hv hearly).mp rfl
        have nextAt : r.nextAbove start (v wall).y ((e edge).xAt (v wall).y) = some next :=
          (nextAbove_eq_up ..).trans move
        simp [wallDistinct, below, nextAt, ih next hm]

open LinkedMap.SweepDir

private theorem crossed_wall (v : Nat → Point ℝ) (e : Nat → Segment ℝ)
    (edge finish : Nat) (up : Bool)
    (ending : (if up then .up else .down : LinkedMap.SweepDir).finish (e edge) = v finish)
    (c : GuardedCell) :
    (if up then .up else .down : LinkedMap.SweepDir).crossingWall (e edge) (geometry v e c) =
      ((if up then c.top else c.bottom).bind fun i =>
        if (if up then (v i).y < (v finish).y else (v finish).y < (v i).y)
        then some (v i) else none) := by
  cases up <;> simp [LinkedMap.SweepDir.finish] at ending
  all_goals
    cases ht : c.top <;> cases hb : c.bottom <;>
      simp [crossingWall, exitWall, level, LinkedMap.SweepDir.finish, geometry, ht, hb, ending, Option.bind]

/-- The read-only traversal agrees with the reference destination. Its
row counter is used solely by the reference cost model. -/
theorem trace_refines {es : Array Edge} {boxes : Array Box} {v : Nat → Point ℝ}
    {e : Nat → Segment ℝ} (he : EdgeGeometry es v e) (hb : BoxGeometry boxes v)
    {points : Array (Point Float)} (hv : HeightGeometry points v)
    (m : GuardedMap) (r : LinkedMap ℝ) (links : m.links = r.links)
    (cells : ∀ i, (m.cell i).map (geometry v e) = r.history.cell? i)
    (edge finish : Nat) (up : Bool)
    (ending : (if up then .up else .down : LinkedMap.SweepDir).finish (e edge) = v finish)
    (fuel start count : Nat) {id : Nat}
    (ran : trace m points es boxes edge finish up fuel start = some id) :
    (LinkedMap.SweepDir.walkTo (if up then .up else .down) r (e edge) fuel start count).map
        Prod.fst = some id := by
  induction fuel generalizing start count with
  | zero => contradiction
  | succ fuel ih =>
    simp only [trace] at ran
    obtain ⟨c, hc, rest⟩ := Option.bind_eq_some_iff.mp ran
    have hr : r.history.cell? start = some (geometry v e c) := by simp [← cells, hc]
    simp only [LinkedMap.SweepDir.walkTo, hr, bind, Option.bind,
      crossed_wall v e edge finish up ending c]
    cases wall : (if up then c.top else c.bottom) with
    | none => simpa [wall] using rest
    | some w =>
      rw [wall] at rest
      obtain ⟨crosses, checked, rest⟩ := Option.bind_eq_some_iff.mp rest
      have condition : crosses = true ↔
          (if up then (v w).y < (v finish).y else (v finish).y < (v w).y) := by
        cases up <;> exact hv checked
      cases crosses
      · have stop : ¬ (if up then (v w).y < (v finish).y else (v finish).y < (v w).y) :=
          fun crossed => Bool.false_ne_true (condition.mpr crossed)
        simpa [stop, Option.bind] using rest
      · have goes := condition.mp rfl
        simp only [ite_true] at rest
        obtain ⟨next, found, tail⟩ := Option.bind_eq_some_iff.mp rest
        have linked := nextCell_refines he hb m r links cells edge w start up found
        simp only [goes, ite_true, linked]
        exact ih next (count + 1) tail

theorem foldlM_refines {α β : Type} {f : α → β → Option α} {g : α → β → α}
    (step : ∀ {a b c}, f a b = some c → c = g a b)
    (xs : List β) (state : α) {result : α} (ran : xs.foldlM f state = some result) :
    result = xs.foldl g state := by
  induction xs generalizing state with
  | nil => exact (Option.some.inj ran).symm
  | cons x xs ih =>
    simp only [List.foldlM_cons] at ran
    obtain ⟨new, h, tail⟩ := Option.bind_eq_some_iff.mp ran
    rw [List.foldl_cons, ih new tail, step h]

private theorem connect_refines {es : Array Edge} {boxes : Array Box} {v : Nat → Point ℝ}
    {e : Nat → Segment ℝ} (he : EdgeGeometry es v e) (hb : BoxGeometry boxes v)
    (m : GuardedMap) (h : TrapezoidMap ℝ)
    (cells : ∀ i, (m.cell i).map (geometry v e) = h.cell? i)
    (ids : ∀ {lo hi a b i j}, m.cell lo = some a → m.cell hi = some b →
      a.top = some i → b.bottom = some j → v i = v j → i = j)
    (links : Array NeighborLinks) (lo hi : Nat) {result : Array NeighborLinks}
    (ran : connect m es boxes links lo hi = some result) :
    result = LinkedMap.connectIfShared h links lo hi := by
  unfold connect at ran
  unfold LinkedMap.connectIfShared
  rw [← cells lo, ← cells hi]
  cases a : m.cell lo <;> cases b : m.cell hi <;> simp only [Option.map_none, Option.map_some, a, b] at ran ⊢
  all_goals try solve | exact (Option.some.inj ran).symm
  by_cases diff : lo = hi
  · subst hi
    simpa using (Option.some.inj (by simpa using ran)).symm
  · simp [diff] at ran
    obtain ⟨answer, got, rest⟩ := Option.bind_eq_some_iff.mp ran
    have same := sharesWall_sound he hb (ids a b) got
    rw [← same]
    cases answer <;> simpa [diff] using (Option.some.inj rest).symm

/-- On a represented history, a completed fixed-width repair restores the
same links as the exact open-wall overlap test. -/
theorem repair_refines {es : Array Edge} {boxes : Array Box} {v : Nat → Point ℝ}
    {e : Nat → Segment ℝ} (he : EdgeGeometry es v e) (hb : BoxGeometry boxes v)
    (m : GuardedMap) (h : TrapezoidMap ℝ)
    (cells : ∀ i, (m.cell i).map (geometry v e) = h.cell? i)
    (exits : ∀ i, successors m i = LinkedMap.liveSuccessors h i)
    (ids : ∀ {lo hi a b i j}, m.cell lo = some a → m.cell hi = some b →
      a.top = some i → b.bottom = some j → v i = v j → i = j)
    (links : Array NeighborLinks) (lo hi : Nat) {result : Array NeighborLinks}
    (ran : repair m es boxes links lo hi = some result) :
    result = LinkedMap.repairEdge h links lo hi := by
  unfold repair at ran
  unfold LinkedMap.repairEdge
  simp only [exits] at ran
  refine foldlM_refines (fun {_ _ _} ok => ?_) _ _ ran
  exact foldlM_refines (fun {_ _ _} ok => connect_refines he hb m h cells ids _ _ _ ok) _ _ ok

end Seidel.IEEE.Binary64.GuardedMap
