import Seidel.IEEE.GuardedHistory
import Seidel.SearchPath

namespace Seidel.IEEE.Binary64.GuardedNode

open private select_refines from Seidel.IEEE.GuardedHistory

/-- Count attempted internal decisions in the executable lookup. An
unresolved predicate is charged once before the lookup stops. -/
def walkDecisions (points : Nat → Option (Point Float)) (nodes : Array GuardedNode)
    (q toward : Nat) : Nat → CellId → Nat
  | 0, _ => 0
  | fuel + 1, id =>
    match nodes[id]? with
    | none | some .sink => 0
    | some node =>
      match select points q toward node with
      | none => 1
      | some next => walkDecisions points nodes q toward fuel next + 1

def locateDecisions (points : Array (Point Float)) (nodes : Array GuardedNode)
    (q toward : Nat) (start : CellId) : Nat :=
  if q = toward then 0 else walkDecisions (points[·]?) nodes q toward nodes.size start

private theorem walkDecisions_spec {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    {ε : ℝ} {points : Nat → Option (Point Float)} {xy : Nat → Point ℝ}
    (coord : ∀ {i p}, points i = some p → xy i = sweepPoint value ε p)
    (height : ∀ {i j a b}, points i = some a → points j = some b →
      ((xy i).y < (xy j).y ↔
        value a.y < value b.y ∨ value a.y = value b.y ∧ value a.x < value b.x))
    (distinct : ∀ {i j a b}, points i = some a → points j = some b →
      (xy i).y = (xy j).y → i = j)
    (nodes : Array GuardedNode) (m : TrapezoidMap ℝ)
    (rep : ∀ {i : Nat} {g}, nodes[i]? = some g → ∃ n, m.nodes[i]? = some n ∧ Presents xy g n)
    {q toward : Nat} (different : q ≠ toward) (fuel start : Nat) {leaf cost : Nat}
    (ref : m.walkCount (xy q)
      (Node.tieAlong ⟨(xy toward).x - (xy q).x, (xy toward).y - (xy q).y⟩)
      start fuel = some (leaf, cost)) :
    walkDecisions points nodes q toward fuel start ≤ cost ∧
      ∀ actual, walk points nodes q toward fuel start = some actual →
        actual = leaf ∧ walkDecisions points nodes q toward fuel start = cost := by
  induction fuel generalizing start leaf cost with
  | zero => contradiction
  | succ fuel ih =>
    cases stored : nodes[start]? with
    | none => simp [walkDecisions, walk, stored]
    | some node =>
      obtain ⟨n, exactStored, matching⟩ := rep stored
      have branch := fun {next : CellId} =>
        select_refines ieee coord height distinct different matching (next := next)
      cases matching
      · simp only [TrapezoidMap.walkCount, exactStored, Option.some.injEq, Prod.mk.injEq] at ref
        obtain ⟨rfl, rfl⟩ := ref
        simp [walkDecisions, walk, stored]
      all_goals
        simp only [TrapezoidMap.walkCount, exactStored] at ref
        obtain ⟨j, atJ, rest⟩ := Option.bind_eq_some_iff.mp ref
        obtain ⟨⟨target, count⟩, later, equal⟩ := Option.map_eq_some_iff.mp rest
        cases equal
        simp only [walkDecisions, walk, stored, bind, Option.bind]
        split
        next rejected => simp [rejected]
        next hit accepted =>
          have same := Option.some.inj (atJ.symm.trans (branch accepted))
          subst hit
          obtain ⟨le, eq⟩ := ih j later
          refine ⟨Nat.add_le_add_right le 1, ?_⟩
          intro actual run
          obtain ⟨found, counted⟩ := eq actual (by simpa [accepted] using run)
          exact ⟨found, congrArg (· + 1) counted⟩

/-- An attempted guarded query costs at most the exact successful replay.
A completed guarded query has precisely the replay's decision count. -/
theorem locateDecisions_spec {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    {ε : ℝ} {xy : Nat → Point ℝ} (points : Array (Point Float))
    (coord : ∀ {i p}, points[i]? = some p → xy i = sweepPoint value ε p)
    (height : ∀ {i j a b}, points[i]? = some a → points[j]? = some b →
      ((xy i).y < (xy j).y ↔
        value a.y < value b.y ∨ value a.y = value b.y ∧ value a.x < value b.x))
    (distinct : ∀ {i j a b}, points[i]? = some a → points[j]? = some b →
      (xy i).y = (xy j).y → i = j)
    (nodes : Array GuardedNode) (m : TrapezoidMap ℝ) (size : nodes.size = m.nodes.size)
    (rep : ∀ {i : Nat} {g}, nodes[i]? = some g → ∃ n, m.nodes[i]? = some n ∧ Presents xy g n)
    {q toward start leaf cost : Nat}
    (ref : m.walkCount (xy q)
      (Node.tieAlong ⟨(xy toward).x - (xy q).x, (xy toward).y - (xy q).y⟩)
      start m.nodes.size = some (leaf, cost)) :
    locateDecisions points nodes q toward start ≤ cost ∧
      ∀ actual, locateAlong points nodes q toward start = some actual →
        actual = leaf ∧ locateDecisions points nodes q toward start = cost := by
  unfold locateDecisions locateAlong
  by_cases same : q = toward
  · simp [same]
  · rw [← size] at ref
    simpa only [same, ite_false] using
      walkDecisions_spec ieee coord height distinct nodes m rep same nodes.size start ref

end Seidel.IEEE.Binary64.GuardedNode
