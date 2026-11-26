import Seidel.CutNeighbors
import Seidel.SearchUpdates
import Mathlib.Algebra.BigOperators.Ring.List

namespace Seidel.LinkedMap

variable {K : Type} [Field K] [LinearOrder K]

private theorem sum_map_le_mul {A : Type} (xs : List A) (cost : A → Nat) (limit : Nat)
    (bounded : ∀ x ∈ xs, cost x ≤ limit) : (xs.map cost).sum ≤ limit * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have first := bounded x List.mem_cons_self
    have next := ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy))
    simpa [Nat.mul_succ, add_comm] using Nat.add_le_add first next

omit [Field K] in
theorem liveSuccessors_length_le (history : TrapezoidMap K) (id : CellId) :
    (liveSuccessors history id).length ≤ 2 := by
  unfold liveSuccessors
  split <;> simp

/-- Count each old reciprocal adjacency visited by the two repair loops
in `cutThread`. A pair is counted twice if both its old cells are cut. -/
def cutNeighborRepairCount (m : LinkedMap K) (rows : List (CellId × Trapezoid K)) : Nat :=
  (rows.map fun row =>
    let links := m.links[row.1]?.getD {}
    links.below.length + links.above.length).sum

theorem cutNeighborRepairCount_le {m : LinkedMap K} {rows : List (CellId × Trapezoid K)}
    (neighbors : m.NeighborsCorrect) (live : ∀ row ∈ rows, m.history.cell? row.1 = some row.2) :
    m.cutNeighborRepairCount rows ≤ 4 * rows.length := by
  apply sum_map_le_mul
  intro row mem
  obtain ⟨links, present, _, _, below, above, _, _⟩ := neighbors row.1 ⟨row.2, live row mem⟩
  simp only [present, Option.getD_some]
  omega

omit [Field K] in
/-- Each invocation of `repairEdge` tests the cross product of the two
lists of successors. -/
def repairPairTests (history : TrapezoidMap K) (lower upper : CellId) : Nat :=
  (liveSuccessors history lower).length * (liveSuccessors history upper).length

omit [Field K] in
theorem repairPairTests_le (history : TrapezoidMap K) (lower upper : CellId) :
    repairPairTests history lower upper ≤ 4 :=
  Nat.mul_le_mul (liveSuccessors_length_le history lower) (liveSuccessors_length_le history upper)

/-- Count the calls to `connectIfShared` in the nested repair loops. -/
def cutNeighborPairTests (m : LinkedMap K) (s : Segment K) (rows : List (CellId × Trapezoid K)) : Nat :=
  let result := m.history.applyThread s rows
  (rows.map fun row =>
    let links := m.links[row.1]?.getD {}
    (links.below.map (fun lower => repairPairTests result lower row.1)).sum +
      (links.above.map (fun upper => repairPairTests result row.1 upper)).sum).sum

theorem cutNeighborPairTests_le {m : LinkedMap K} (s : Segment K) {rows : List (CellId × Trapezoid K)}
    (neighbors : m.NeighborsCorrect) (live : ∀ row ∈ rows, m.history.cell? row.1 = some row.2) :
    m.cutNeighborPairTests s rows ≤ 16 * rows.length := by
  apply sum_map_le_mul
  intro row mem
  obtain ⟨links, present, _, _, below, above, _, _⟩ := neighbors row.1 ⟨row.2, live row mem⟩
  simp only [present, Option.getD_some]
  have low := sum_map_le_mul links.below
    (fun lower => repairPairTests (m.history.applyThread s rows) lower row.1) 4
    (fun lower _ => repairPairTests_le _ lower row.1)
  have high := sum_map_le_mul links.above
    (fun upper => repairPairTests (m.history.applyThread s rows) row.1 upper) 4
    (fun upper _ => repairPairTests_le _ row.1 upper)
  omega

omit [Field K] in
theorem repairEdgeActions_length_le (history : TrapezoidMap K) (lower upper : CellId) :
    (repairEdgeActions history lower upper).length ≤ 5 := by
  have h := sum_map_le_mul (liveSuccessors history lower)
    (fun id => ((liveSuccessors history upper).map (CutLinkAction.connect id)).length) 2
    (fun _ _ => by simpa using liveSuccessors_length_le history upper)
  simp only [repairEdgeActions, List.length_cons, List.length_flatMap]
  exact Nat.succ_le_succ (h.trans (Nat.mul_le_mul_left 2 (liveSuccessors_length_le history lower)))

/-- At most four repairs of five actions each, and one clear per row. -/
theorem cutLinkActions_length_le {m : LinkedMap K} (s : Segment K) {rows : List (CellId × Trapezoid K)}
    (neighbors : m.NeighborsCorrect) (live : ∀ row ∈ rows, m.history.cell? row.1 = some row.2) :
    (m.cutLinkActions s rows).length ≤ 21 * rows.length := by
  simp only [cutLinkActions, List.length_flatMap]
  apply sum_map_le_mul
  intro row mem
  obtain ⟨links, present, _, _, below, above, _, _⟩ := neighbors row.1 ⟨row.2, live row mem⟩
  let h := m.history.applyThread s rows
  have low := sum_map_le_mul links.below (fun id => (repairEdgeActions h id row.1).length) 5
    (fun id _ => repairEdgeActions_length_le h id row.1)
  have high := sum_map_le_mul links.above (fun id => (repairEdgeActions h row.1 id).length) 5
    (fun id _ => repairEdgeActions_length_le h row.1 id)
  simp only [present, Option.getD_some, cutRowActions, List.length_append, List.length_flatMap,
    List.length_cons, List.length_nil]
  dsimp only [h] at low high
  omega

variable [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
private theorem oldRow_bound {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    {rows : List (CellId × Trapezoid K)} (threaded : m.Threaded edges s rows)
    (aligned : m.links.size = m.history.nodes.size) (side : LinkSide) {id : CellId}
    (tracked : (∃ c, m.history.cell? id = some c) ∨ (∃ c, (m.cutThread s rows).history.cell? id = some c)) :
    (side.entries m.links id id).Nodup ∧ (side.entries m.links id id).length ≤ 2 := by
  have old (before : ∃ c, m.history.cell? id = some c) :
      (side.entries m.links id id).Nodup ∧ (side.entries m.links id id).length ≤ 2 := by
    obtain ⟨links, present, noBelow, noAbove, below, above, _, _⟩ := threaded.prepared.neighbors id before
    cases side <;> simp_all [LinkSide.entries]
  rcases tracked with before | ⟨c, live⟩
  · exact old before
  rcases m.history.applyThread_cell_cases s rows threaded.sources_in_bounds threaded.unique_sources live with
    ⟨before, _⟩ | ⟨i, _, _, slot, _⟩ | ⟨i, _, _, slot, _⟩
  · exact old ⟨c, before⟩
  all_goals
    have gone : m.links.size ≤ id := by rw [aligned, slot]; omega
    have missing : m.links[id]? = none := Array.getElem?_eq_none gone
    cases side <;> simp [LinkSide.entries, missing]

/-- During the actual repair sequence, a tracked row has at most two stale
entries and at most two final entries on either side. This bounds the list
scans made by erase and duplicate checks, even in the middle of a repair. -/
theorem Threaded.cutLinkActions_row_length_le {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    {rows : List (CellId × Trapezoid K)} (threaded : m.Threaded edges s rows)
    (aligned : m.links.size = m.history.nodes.size) (side : LinkSide) {id : CellId}
    (tracked : (∃ c, m.history.cell? id = some c) ∨ (∃ c, (m.cutThread s rows).history.cell? id = some c))
    (count : Nat) :
    let h := m.history.applyThread s rows
    let t := ((m.cutLinkActions s rows).take count).foldl (CutLinkAction.apply h) (m.cutLinkSeed s rows)
    (side.entries t id id).length ≤ 4 := by
  let n := m.cutThread s rows
  let watched (i : CellId) := (∃ c, m.history.cell? i = some c) ∨ (∃ c, n.history.cell? i = some c)
  have inv := m.cutLinkActions_prefix_invariant s rows aligned watched
    (fun side _ hi => (oldRow_bound threaded aligned side hi).1) count
  obtain ⟨noRepeat, entries⟩ := inv.row side id tracked
  have old := (oldRow_bound threaded aligned side tracked).2
  by_cases after : ∃ c, n.history.cell? id = some c
  · obtain ⟨ls, stored, _, _, below, above, edgeBelow, edgeAbove⟩ :=
      threaded.cut_neighborsCorrect aligned id after
    change n.links[id]? = some ls at stored
    have finalLen : (side.entries n.links id id).length ≤ 2 := by
      cases side <;> simp_all [LinkSide.entries]
    have finalEntry (j : CellId) (adj : side.adjacent n.history id j) : j ∈ side.entries n.links id id := by
      cases side with
      | above => simpa [LinkSide.entries, stored] using (edgeAbove j).mpr adj.2
      | below => simpa [LinkSide.entries, stored] using (edgeBelow j).mpr adj.2
    have length := noRepeat.length_le_of_subset
      (l₂ := side.entries m.links id id ++ side.entries n.links id id)
      (fun j hj => List.mem_append.mpr ((entries j hj).imp (fun h => h) (finalEntry j)))
    rw [List.length_append] at length
    exact length.trans (by omega)
  · have length := noRepeat.length_le_of_subset
      (l₂ := side.entries m.links id id) (fun j hj => (entries j hj).resolve_right (fun adj => after (by
        cases side with
        | above => obtain ⟨_, c, _, live, _, _⟩ := adj; exact ⟨c, live⟩
        | below => obtain ⟨_, _, c, _, live, _⟩ := adj; exact ⟨c, live⟩)))
    exact length.trans (by omega)

/-- Addresses of the rows read or changed by this repair action. -/
def CutLinkAction.addresses : CutLinkAction → List CellId
  | .erase lo hi | .connect lo hi => [lo, hi]
  | .clear id => [id]

omit [IsStrictOrderedRing K] in
private theorem Threaded.successor_live {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    {rows : List (CellId × Trapezoid K)} (threaded : m.Threaded edges s rows)
    {id next : CellId} (before : ∃ c, m.history.cell? id = some c)
    (mem : next ∈ liveSuccessors (m.history.applyThread s rows) id) :
    ∃ c, (m.history.applyThread s rows).cell? next = some c := by
  obtain ⟨cell, live⟩ := before
  rcases threaded.cut_oneLayer.sinks id cell (sink_node live) with saved | ⟨fork, existsFork, children⟩
  · rw [cutThread_history] at saved
    simp only [liveSuccessors, saved, List.mem_singleton] at mem
    subst next
    exact ⟨cell, by simp [TrapezoidMap.cell?, saved]⟩
  · rw [cutThread_history] at existsFork children
    cases fork with
    | sink c =>
      simp only [liveSuccessors, existsFork, List.mem_singleton] at mem
      subst next
      exact ⟨c, by simp [TrapezoidMap.cell?, existsFork]⟩
    | y y lo hi => simp [liveSuccessors, existsFork] at mem
    | x edge lo hi =>
      have child : next ∈ (Node.x edge lo hi).children := by
        simpa [liveSuccessors, existsFork, Node.children] using mem
      obtain ⟨c, stored⟩ := children _ child
      exact ⟨c, by simp [TrapezoidMap.cell?, stored]⟩

omit [IsStrictOrderedRing K] in
/-- Each address used by the repair loop is either a live pre-cut row or
a live post-cut row. Thus every list scan in a link action obeys the
transient four-entry bound. -/
theorem Threaded.cutLinkActions_addresses_live {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    {rows : List (CellId × Trapezoid K)} (threaded : m.Threaded edges s rows)
    {op : CutLinkAction} (ran : op ∈ m.cutLinkActions s rows) {id : CellId} (read : id ∈ op.addresses) :
    (∃ c, m.history.cell? id = some c) ∨ (∃ c, (m.cutThread s rows).history.cell? id = some c) := by
  let h := m.history.applyThread s rows
  have repair {lower upper : CellId}
      (lo : ∃ c, m.history.cell? lower = some c) (hi : ∃ c, m.history.cell? upper = some c)
      (active : op ∈ repairEdgeActions h lower upper) :
      (∃ c, m.history.cell? id = some c) ∨ (∃ c, h.cell? id = some c) := by
    rcases List.mem_cons.mp active with rfl | inner
    · simp only [CutLinkAction.addresses, List.mem_cons, List.not_mem_nil, or_false] at read
      rcases read with rfl | rfl
      · exact Or.inl lo
      · exact Or.inl hi
    · obtain ⟨a, srcA, foundA⟩ := List.mem_flatMap.mp inner
      obtain ⟨b, srcB, rfl⟩ := List.mem_map.mp foundA
      simp only [CutLinkAction.addresses, List.mem_cons, List.not_mem_nil, or_false] at read
      rcases read with rfl | rfl
      · exact Or.inr (threaded.successor_live lo srcA)
      · exact Or.inr (threaded.successor_live hi srcB)
  obtain ⟨row, mem, used⟩ := List.mem_flatMap.mp ran
  have live : ∃ c, m.history.cell? row.1 = some c := ⟨row.2, threaded.live row mem⟩
  obtain ⟨links, stored, _, _, _, _, below, above⟩ := threaded.prepared.neighbors row.1 live
  change op ∈ cutRowActions h row.1 (m.links[row.1]?.getD {}) at used
  simp only [cutRowActions, stored, Option.getD_some, List.mem_append, List.mem_singleton] at used
  rcases used with (lo | hi) | rfl
  · obtain ⟨lower, mem, considered⟩ := List.mem_flatMap.mp lo
    obtain ⟨c, _, hc, _, _⟩ := (below lower).mp mem
    exact repair ⟨c, hc⟩ live considered
  · obtain ⟨upper, mem, considered⟩ := List.mem_flatMap.mp hi
    obtain ⟨_, c, _, hc, _⟩ := (above upper).mp mem
    exact repair live ⟨c, hc⟩ considered
  · simp only [CutLinkAction.addresses, List.mem_singleton] at read
    subst id
    exact Or.inl live

/-- Before an individual repair action, each addressed neighbor list has
at most four entries. -/
theorem Threaded.cutLinkActions_address_length_le {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    {rows : List (CellId × Trapezoid K)} (threaded : m.Threaded edges s rows)
    (aligned : m.links.size = m.history.nodes.size) (side : LinkSide) {count : Nat} {op : CutLinkAction}
    (ran : (m.cutLinkActions s rows)[count]? = some op) {id : CellId} (read : id ∈ op.addresses) :
    let h := m.history.applyThread s rows
    let t := ((m.cutLinkActions s rows).take count).foldl (CutLinkAction.apply h) (m.cutLinkSeed s rows)
    (side.entries t id id).length ≤ 4 :=
  threaded.cutLinkActions_row_length_le aligned side
    (threaded.cutLinkActions_addresses_live (List.mem_of_getElem? ran) read) count

end Seidel.LinkedMap
