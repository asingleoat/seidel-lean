import Seidel.IEEE.GuardedPredicates

namespace Seidel.IEEE.Binary64

/-- All branch keys are vertex IDs, including both endpoints of a support.
In particular the execution learns endpoint incidence by identity. -/
inductive GuardedNode
  | sink
  | wall (vertex below above : Nat)
  | side (lower upper left right : Nat)

namespace GuardedNode

def select (points : Nat → Option (Point Float)) (q toward : Nat) :
    GuardedNode → Option CellId
  | .sink => none
  | .wall v below above => do
    let base ← points q
    let destination ← points (if q = v then toward else v)
    let ascending ← guardedHeightLess base destination
    return if q = v then (if ascending then above else below)
      else if ascending then below else above
  | .side lower upper left right => do
    let a ← points lower
    let b ← points upper
    let base ← points q
    let destination ← points (if q = lower ∨ q = upper then toward else q)
    match ← guardedDirectionalSide a b base destination (decide (q = lower ∨ q = upper)) with
    | .gt => some left
    | .lt => some right
    | .eq => none

def walk (points : Nat → Option (Point Float)) (nodes : Array GuardedNode)
    (q toward : Nat) : Nat → CellId → Option CellId
  | 0, _ => none
  | fuel + 1, id => do
    match ← nodes[id]? with
    | .sink => some id
    | other =>
      let next ← select points q toward other
      walk points nodes q toward fuel next

/-- Directional vertex lookup from a root or cached history node. A run can
only reach a leaf if every visited branch was resolved. -/
def locateAlong (points : Array (Point Float)) (nodes : Array GuardedNode)
    (q toward : Nat) (start : CellId) : Option CellId :=
  if q = toward then none else walk (points[·]?) nodes q toward nodes.size start

def sweepPoint (value : Float → ℝ) (ε : ℝ) (p : Point Float) : Point ℝ :=
  ⟨value p.x, value p.y + ε * value p.x⟩

/-- The tagged representation of an exact history decision. -/
inductive Presents (xy : Nat → Point ℝ) : GuardedNode → Node ℝ → Prop
  | sink (c : Trapezoid ℝ) : Presents xy .sink (.sink c)
  | wall (v below above : Nat) : Presents xy (.wall v below above) (.y (xy v).y below above)
  | side (l u left right : Nat) (h : (xy l).y < (xy u).y) :
      Presents xy (.side l u left right) (.x ⟨xy l, xy u, h⟩ left right)

variable {value : Float → ℝ} (ieee : Interval.RoundingContract value)
variable {ε : ℝ} {points : Nat → Option (Point Float)} {xy : Nat → Point ℝ}
include ieee

private theorem select_refines
    (coord : ∀ {i p}, points i = some p → xy i = sweepPoint value ε p)
    (height : ∀ {i j a b}, points i = some a → points j = some b →
      ((xy i).y < (xy j).y ↔
        value a.y < value b.y ∨ value a.y = value b.y ∧ value a.x < value b.x))
    (distinct : ∀ {i j a b}, points i = some a → points j = some b → (xy i).y = (xy j).y → i = j)
    {q toward : Nat} (direction : q ≠ toward)
    {g : GuardedNode} {n : Node ℝ} (related : Presents xy g n)
    {next : CellId} (ran : select points q toward g = some next) :
    n.select (xy q) (Node.tieAlong ⟨(xy toward).x - (xy q).x, (xy toward).y - (xy q).y⟩)
      some = some next := by
  cases related with
  | sink => contradiction
  | wall v below above =>
    simp only [select] at ran
    by_cases same : q = v
    · subst v
      simp only [ite_true] at ran
      obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨asc, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
      have upward := (guardedHeightLess_sound ieee hy).trans (height ha hb).symm
      have diff : (xy q).y ≠ (xy toward).y := fun h => direction (distinct ha hb h)
      rcases lt_or_gt_of_ne diff with up | down
      · have yes : asc = true := upward.mpr up
        simpa [Node.select, Node.tieAlong, Option.bind, yes, sub_neg, sub_pos, up, up.not_gt] using rest
      · have no : asc = false := Bool.eq_false_iff.mpr (fun yes => down.not_gt (upward.mp yes))
        simpa [Node.select, Node.tieAlong, Option.bind, no, sub_neg, down] using rest
    · simp only [same, ite_false] at ran
      obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨asc, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
      have upward := (guardedHeightLess_sound ieee hy).trans (height ha hb).symm
      have diff : (xy q).y ≠ (xy v).y := fun h => same (distinct ha hb h)
      rcases lt_or_gt_of_ne diff with up | down
      · have yes : asc = true := upward.mpr up
        simpa [Node.select, yes, up] using rest
      · have no : asc = false := Bool.eq_false_iff.mpr (fun yes => down.not_gt (upward.mp yes))
        simpa [Node.select, no, down, down.not_gt] using rest
  | side l u left right h =>
    let s : Segment ℝ := ⟨xy l, xy u, h⟩
    have tested {p : Nat} {a b v : Point Float} {sign : Ordering}
        (ha : points l = some a) (hb : points u = some b) (hv : points p = some v)
        (hs : guardedOrientation a b v = some sign) :
        (sign = .lt ∧ s.orient (xy p) < 0) ∨ (sign = .gt ∧ 0 < s.orient (xy p)) := by
      have d := guardedOrientation_sound ieee a b v hs
      have eq : s.orient (xy p) =
          (value b.x - value a.x) * (value v.y - value a.y) -
            (value b.y - value a.y) * (value v.x - value a.x) := by
        simp only [s, Segment.orient, coord ha, coord hb, coord hv, sweepPoint]
        ring
      rw [eq]
      exact d
    simp only [select] at ran
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨base, hbase, rest⟩ := Option.bind_eq_some_iff.mp rest
    by_cases hit : q = l ∨ q = u
    · simp only [hit, ite_true, decide_true, guardedDirectionalSide] at rest
      obtain ⟨dest, hd, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨sign, hs, rest⟩ := Option.bind_eq_some_iff.mp rest
      have tested := tested ha hb hd hs
      have zero : s.orient (xy q) = 0 := by
        rcases hit with rfl | rfl <;> simp [s, Segment.orient]
        ring
      have eq : s.orientDir ⟨(xy toward).x - (xy q).x, (xy toward).y - (xy q).y⟩ =
          s.orient (xy toward) := by
        rw [← sub_zero (s.orient (xy toward)), ← zero]
        simp only [Segment.orientDir, Segment.orient]
        ring
      change Node.select (.x s left right) _ _ _ = _
      rcases tested with ⟨rfl, neg⟩ | ⟨rfl, pos⟩
      · simpa [Node.select, Node.tieAlong, Option.bind, zero, eq, neg, neg.not_gt] using rest
      · simpa [Node.select, Node.tieAlong, Option.bind, zero, eq, pos] using rest
    · simp only [hit, ite_false, decide_false, guardedDirectionalSide] at rest
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨sign, hs, rest⟩ := Option.bind_eq_some_iff.mp rest
      have tested := tested ha hb hbase hs
      change Node.select (.x s left right) _ _ _ = _
      rcases tested with ⟨rfl, neg⟩ | ⟨rfl, pos⟩
      · simpa [Node.select, neg, neg.not_gt] using rest
      · simpa [Node.select, pos] using rest

private theorem walk_refines
    (coord : ∀ {i p}, points i = some p → xy i = sweepPoint value ε p)
    (height : ∀ {i j a b}, points i = some a → points j = some b →
      ((xy i).y < (xy j).y ↔
        value a.y < value b.y ∨ value a.y = value b.y ∧ value a.x < value b.x))
    (distinct : ∀ {i j a b}, points i = some a → points j = some b → (xy i).y = (xy j).y → i = j)
    (nodes : Array GuardedNode) (m : TrapezoidMap ℝ)
    (rep : ∀ {i : Nat} {g}, nodes[i]? = some g → ∃ n, m.nodes[i]? = some n ∧ Presents xy g n)
    {q toward : Nat} (direction : q ≠ toward) (fuel start : Nat) {id : CellId}
    (ran : walk points nodes q toward fuel start = some id) :
    m.walk (xy q) (Node.tieAlong ⟨(xy toward).x - (xy q).x, (xy toward).y - (xy q).y⟩)
      start fuel = some id := by
  induction fuel generalizing start with
  | zero => contradiction
  | succ fuel ih =>
    unfold walk at ran
    obtain ⟨g, stored, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨n, exactStored, rel⟩ := rep stored
    rw [m.walk_at_node _ _ exactStored]
    cases rel
    · exact ran
    all_goals
      obtain ⟨next, branch, tail⟩ := Option.bind_eq_some_iff.mp ran
      rw [select_refines ieee coord height distinct direction (by constructor) branch,
        Option.bind_some]
      exact ih _ tail

/-- A successful directional walk takes the same route as the exact
sheared history. The geometry of the real-valued reference is used solely
in the relation, which links stored vertex IDs to exact sheared vertices. -/
theorem locateAlong_refines (vertices : Array (Point Float))
    (coord : ∀ {i p}, vertices[i]? = some p → xy i = sweepPoint value ε p)
    (height : ∀ {i j a b}, vertices[i]? = some a → vertices[j]? = some b →
      ((xy i).y < (xy j).y ↔
        value a.y < value b.y ∨ value a.y = value b.y ∧ value a.x < value b.x))
    (distinct : ∀ {i j a b}, vertices[i]? = some a → vertices[j]? = some b →
      (xy i).y = (xy j).y → i = j)
    (nodes : Array GuardedNode) (m : TrapezoidMap ℝ)
    (size : nodes.size = m.nodes.size)
    (rep : ∀ {i : Nat} {g}, nodes[i]? = some g → ∃ n, m.nodes[i]? = some n ∧ Presents xy g n)
    {q toward start id : Nat} (ran : locateAlong vertices nodes q toward start = some id) :
    m.locateAlongFrom start (xy q) ⟨(xy toward).x - (xy q).x, (xy toward).y - (xy q).y⟩ =
      some id := by
  unfold locateAlong at ran
  split at ran
  · contradiction
  · unfold TrapezoidMap.locateAlongFrom
    rw [← size]
    exact walk_refines ieee coord height distinct nodes m rep ‹_› _ _ ran

-- The side support is horizontal in the original input. The wall through
-- its endpoint is resolved first by the outgoing ray's lexicographic height.
#guard locateAlong #[⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩]
  #[.wall 0 1 2, .sink, .side 0 1 3 4, .sink, .sink] 0 2 0 == some 3

end GuardedNode
end Seidel.IEEE.Binary64
