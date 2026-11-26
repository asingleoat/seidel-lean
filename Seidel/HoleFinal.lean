import Seidel.HoleFinalGeometry
import Seidel.HoleFinalGrid
import Seidel.IEEE.GuardedSweep
import Chazelle.Final.Interface
import Chazelle.Mountain.BaseSign

namespace Seidel.HoleFinal

open IEEE.Binary64
open Chazelle.Polygon (Triangle)

private def sameScalar (a b : Float) : Bool :=
  a.isFinite && b.isFinite && decide (¬ a < b ∧ ¬ b < a)

private def axial (a b c : Point Float) : Bool :=
  (sameScalar a.x b.x && sameScalar b.x c.x) ||
  (sameScalar a.y b.y && sameScalar b.y c.y)

/-- An axis-parallel straight corner has an exact equality certificate even
when outward rounding would make the determinant interval straddle zero. -/
private def turn (vertices : Array (Point Float)) (i j k : Nat) : Option Ordering := do
  let a ← vertices[i]?
  let b ← vertices[j]?
  let c ← vertices[k]?
  if axial a b c then return .eq
  match guardedOrientation a b c with
  | some s => return s
  | none => Grid.orientation a b c

private def pop (vertices : Array (Point Float)) (winding : Ordering) (k : Nat) :
    List Nat → Option (List Triangle × List Nat)
  | c :: b :: rest => do
    if (← turn vertices b c k) = winding then
      let (ears, stack) ← pop vertices winding k (b :: rest)
      return ((b, c, k) :: ears, stack)
    else return ([], c :: b :: rest)
  | s => some ([], s)

private def walk (vertices : Array (Point Float)) (winding : Ordering) :
    Nat → Nat → List Nat → Option (List Triangle)
  | 0, _, _ => some []
  | fuel + 1, k, stack => do
    let (ears, rest) ← pop vertices winding k stack
    let later ← walk vertices winding fuel (k + 1) (k :: rest)
    return ears ++ later

private def ascending (vertices : Array (Point Float)) (i : Nat) : Option Bool := do
  let a ← vertices[i]?
  let b ← vertices[i+1]?
  guardedHeightLess a b

private def checkChain (v : Array (Point Float)) (w : Ordering) : Bool :=
  (List.range (v.size - 1)).all (fun i => ascending v i == some true) &&
  (List.range (v.size - 2)).all (fun i => turn v (v.size - 1) 0 (i+1) == some w)

/-- Triangulate a mountain whose chain is in increasing sweep order. The
result uses local vertex IDs in the winding of this face. -/
def mountain (vertices : Array (Point Float)) : Option (Ordering × List Triangle) := do
  guard (3 ≤ vertices.size)
  let winding ← turn vertices (vertices.size - 1) 0 1
  guard (winding ≠ .eq)
  guard (checkChain vertices winding)
  let triangles ← walk vertices winding (vertices.size - 2) 2 [1, 0]
  return (winding, triangles)

private structure WallLinks where
  next : Array (List (Nat × Nat))
  counts : Array Nat

private def addLink (s : WallLinks) (edge bot top : Nat) : Option WallLinks := do
  let count ← s.counts[edge]?
  let entries ← s.next[bot]?
  -- At a degree-two input vertex, at most three cells have this bottom.
  -- Each cell contributes one entry per support.
  guard (entries.length < 6 && !(entries.any (fun e => e.1 == edge)))
  return ⟨s.next.setIfInBounds bot ((edge, top) :: entries), s.counts.set! edge (count + 1)⟩

private def indexWalls (n : Nat) (table : Chazelle.Final.TrapTable) : Option WallLinks :=
  table.foldlM (init := ⟨Array.replicate n [], Array.replicate n 0⟩) fun s t => do
    let s ← addLink s t.left t.bot t.top
    addLink s t.right t.bot t.top

private def follow (links : WallLinks) (edge upper : Nat) :
    Nat → Nat → Array Nat → Option (Array Nat)
  | 0, v, chain => if v = upper then some chain else none
  | count + 1, v, chain => do
    guard (v ≠ upper)
    let entries ← links.next[v]?
    let (_, next) ← entries.find? (fun e => e.1 == edge)
    follow links edge upper count next (chain.push next)

/-- Reassemble each upward chain from its successive bottom/top records.
The same wall origin occurs once on each side of a trapezoid diagonal.
A two-vertex chain is a diagonal coincident with the base and has zero area. -/
def chains (edges : Array (Nat × Nat)) (table : Chazelle.Final.TrapTable) :
    Option (List (Array Nat)) := do
  let links ← indexWalls edges.size table
  (List.range edges.size).mapM fun e => do
    let (low, high) ← edges[e]?
    let count ← links.counts[e]?
    guard (0 < count)
    follow links e high count low #[low]

def localPoints (points : Array (Point Float)) (ids : Array Nat) : Array (Point Float) :=
  ids.map fun i => points[i]?.getD ⟨0,0⟩

private def reverseWinding (winding : Ordering) (t : Triangle) : Triangle :=
  if winding = .lt then (t.2.2, t.2.1, t.1) else t

def liftTriangle (ids : Array Nat) (winding : Ordering) (t : Triangle) : Triangle :=
  let u := reverseWinding winding t
  (ids[u.1]?.getD 0, ids[u.2.1]?.getD 0, ids[u.2.2]?.getD 0)

/-- Emit counterclockwise triangles with original, flattened input vertex IDs. -/
def finishChain (points : Array (Point Float)) (ids : Array Nat) : Option (List Triangle) := do
  guard (ids.all fun i => i < points.size)
  if ids.size = 2 then return []
  let (winding, triangles) ← mountain (localPoints points ids)
  return triangles.map (liftTriangle ids winding)

/-- Draw the top-to-bottom diagonal of each supplied interior trapezoid,
group its halves by their input boundary edge, and triangulate the
resulting mountains. Edge endpoints are supplied in increasing sweep order. -/
def finish (points : Array (Point Float)) (edges : Array (Nat × Nat))
    (table : Chazelle.Final.TrapTable) : Option (List Triangle) := do
  let faces ← chains edges table
  return (← faces.mapM (finishChain points)).flatten

private noncomputable abbrev original := GuardedSweep.original

private noncomputable def sign : Ordering → ℝ
  | .lt => -1
  | .eq => 0
  | .gt => 1

private theorem sameScalar_sound {a b : Float} (same : sameScalar a b = true) :
    Interval.modelValue a = Interval.modelValue b := by
  simp only [sameScalar, Bool.and_eq_true, decide_eq_true_eq] at same
  have ab := Interval.modelValue_lt same.1.1 same.1.2
  have ba := Interval.modelValue_lt same.1.2 same.1.1
  exact le_antisymm (le_of_not_gt (fun h => same.2.2 (ba.mpr h)))
    (le_of_not_gt (fun h => same.2.1 (ab.mpr h)))

private theorem vertex_of_read {v : Array (Point Float)} {i : Nat} {p : Point Float}
    (read : v[i]? = some p) :
    (original v).vtx i = (Interval.modelValue p.x, Interval.modelValue p.y) := by
  simp [GuardedSweep.original, Chazelle.Polygon.vtx, List.getD_eq_getElem?_getD, read,
    Barish.point, Box.coords]

private theorem turn_sound {v : Array (Point Float)} {i j k : Nat} {o : Ordering}
    (ran : turn v i j k = some o) :
    let d := Chazelle.det ((original v).vtx i) ((original v).vtx j) ((original v).vtx k)
    match o with
    | .lt => d < 0
    | .eq => d = 0
    | .gt => 0 < d := by
  obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨c, hc, rest⟩ := Option.bind_eq_some_iff.mp rest
  rw [vertex_of_read ha, vertex_of_read hb, vertex_of_read hc]
  split at rest
  · rename_i flat
    cases rest
    simp only [axial, Bool.or_eq_true, Bool.and_eq_true] at flat
    rcases flat with flat | flat <;>
      simp [Chazelle.det, sameScalar_sound flat.1, sameScalar_sound flat.2]
  · cases hi : guardedOrientation a b c with
    | some s =>
      simp only [hi] at rest
      cases rest
      have cert := guardedOrientation_sound Interval.nativeContract a b c hi
      rcases cert with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simpa [Chazelle.det, mul_comm] using h
    | none =>
      simp only [hi] at rest
      have cert := Grid.orientation_sound a b c rest
      cases o <;> exact cert

private theorem should_pop {v : Array (Point Float)} {i j k : Nat} {o w : Ordering}
    (nonzero : w ≠ .eq) (ran : turn v i j k = some o) :
    o = w ↔ 0 < sign w * Chazelle.det ((original v).vtx i) ((original v).vtx j) ((original v).vtx k) := by
  have h := turn_sound ran
  cases w <;> cases o <;> simp_all [sign] <;> linarith

open Chazelle.Mountain

private theorem pop_refines (v : Array (Point Float)) {w : Ordering} (nz : w ≠ .eq)
    (k : Nat) (stack : List Nat) {result : List Triangle × List Nat}
    (ran : pop v w k stack = some result) :
    result.1 = (popLoop (original v) (sign w) k stack).1 ∧
    result.2 = (popLoop (original v) (sign w) k stack).2.1 := by
  match stack with
  | [] | [_] => cases ran; simp [popLoop]
  | c :: b :: rest =>
    rw [pop] at ran
    obtain ⟨o, ho, run⟩ := Option.bind_eq_some_iff.mp ran
    rw [popLoop_cons_cons]
    by_cases h : o = w
    · rw [ite_eq_left ((should_pop nz ho).mp h)]
      rw [ite_eq_left h] at run
      obtain ⟨⟨ears, remaining⟩, hr, hl⟩ := Option.bind_eq_some_iff.mp run
      cases hl
      obtain ⟨e, r⟩ := pop_refines v nz k (b :: rest) hr
      exact ⟨congrArg ((b,c,k) :: ·) e, r⟩
    · rw [ite_eq_right (fun e => h ((should_pop nz ho).mpr e))]
      rw [ite_eq_right h] at run
      cases run
      exact ⟨rfl, rfl⟩
termination_by stack.length

private theorem walk_refines (v : Array (Point Float)) {w : Ordering} (nz : w ≠ .eq)
    (fuel k : Nat) (stack : List Nat) (remaining : fuel + k = (original v).n)
    {ts : List Triangle} (ran : walk v w fuel k stack = some ts) :
    ts = (Chazelle.Mountain.walk (original v) (sign w) k stack).1 := by
  induction fuel generalizing k stack ts with
  | zero =>
    rw [walk_of_le _ _ (by omega)]
    cases ran
    rfl
  | succ fuel ih =>
    rw [walk_of_lt _ _ (by omega)]
    obtain ⟨⟨ears, rest⟩, hr, later⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨ts', ht, done⟩ := Option.bind_eq_some_iff.mp later
    cases done
    obtain ⟨e, s⟩ := pop_refines v nz k stack hr
    have laterEq := ih _ _ (by omega) ht
    dsimp at e s
    rw [e, laterEq, s]

private theorem checkChain_sound (v : Array (Point Float)) {w : Ordering} (nz : w ≠ .eq)
    (enough : 3 ≤ v.size) (checked : checkChain v w = true) :
    IsMountain (original v) := by
  obtain ⟨heights, signs⟩ := Bool.and_eq_true_iff.mp checked
  have size : (original v).n = v.size := by simp [GuardedSweep.original, Chazelle.Polygon.n]
  refine mountain_of_chain (original v) (by omega) (sign w) ?_ ?_
  · intro i hi
    have mem : i ∈ List.range (v.size - 1) := List.mem_range.mpr (by omega)
    have step : ascending v i = some true := eq_of_beq (List.all_eq_true.mp heights i mem)
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨b, hb, lt⟩ := Option.bind_eq_some_iff.mp rest
    rw [vertex_of_read ha, vertex_of_read hb]
    exact (guardedHeightLess_sound Interval.nativeContract lt).mp rfl
  · intro i ilo ihi
    have mem : i-1 ∈ List.range (v.size - 2) := List.mem_range.mpr (by omega)
    have corner : turn v (v.size-1) 0 ((i-1)+1) = some w :=
      eq_of_beq (List.all_eq_true.mp signs (i-1) mem)
    rw [show i-1+1 = i by omega] at corner
    rw [size]
    exact (should_pop nz corner).mp rfl

/-- Every successful guarded mountain triangulation covers its face in the
original binary64 coordinates, with conforming triangles of disjoint interiors.
The linear chain checks establish simplicity and monotonicity. -/
theorem mountain_correct (v : Array (Point Float))
    {w : Ordering} {ts : List Triangle} (ran : mountain v = some (w, ts)) :
    (GuardedSweep.original v).Triangulates ts := by
  have size : (original v).n = v.size := by simp [GuardedSweep.original, Chazelle.Polygon.n]
  unfold mountain at ran
  by_cases enough : 3 ≤ v.size
  · simp [enough, guard] at ran
    obtain ⟨o, ho, run⟩ := Option.bind_eq_some_iff.mp ran
    by_cases nz : o = .eq
    · simp [nz] at run
    · by_cases ok : checkChain v o = true
      · simp [nz, ok] at run
        obtain ⟨ears, he, out⟩ := Option.bind_eq_some_iff.mp run
        cases out
        have eq := walk_refines v nz (v.size - 2) 2 [1, 0] (by omega) he
        have good : 0 < sign w * Chazelle.det ((original v).vtx ((original v).n - 1))
            ((original v).vtx 0) ((original v).vtx 1) := by
          rw [size]
          exact (should_pop nz ho).mp rfl
        rw [eq]
        apply (mountain_triangulates_of_sign (original v) (checkChain_sound v nz enough ok) _ good).1
        cases w <;> simp_all [sign]
      · simp [nz, ok] at run
  · simp [enough] at ran

end Seidel.HoleFinal
