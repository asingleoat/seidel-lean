import Seidel.UpdateWork
import Seidel.IndexedMap
import Seidel.SearchUpdates
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace Seidel.LinkedMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Bound stored neighbor lists even in slots whose history node has been retired. -/
def LinkRowsBounded (m : LinkedMap K) : Prop :=
  ∀ (side : LinkSide) (id : CellId),
    (side.entries m.links id id).Nodup ∧ (side.entries m.links id id).length ≤ 2

omit [Field K] [IsStrictOrderedRing K] in
theorem empty_linkRowsBounded : (empty : LinkedMap K).LinkRowsBounded := by
  intro side i
  by_cases atRoot : i = 0
  · subst i; cases side <;> simp [LinkSide.entries, empty]
  · have outside : (#[{}] : Array NeighborLinks)[i]? = none :=
      Array.getElem?_eq_none (show 1 ≤ i from Nat.one_le_iff_ne_zero.mpr atRoot)
    cases side <;> simp [LinkSide.entries, empty, outside]

omit [IsStrictOrderedRing K] in
private theorem bounded_of_live {m : LinkedMap K} (good : m.NeighborsCorrect) (side : LinkSide) (id : CellId)
    (live : ∃ c, m.history.cell? id = some c) :
    (side.entries m.links id id).Nodup ∧ (side.entries m.links id id).length ≤ 2 := by
  obtain ⟨links, stored, ndLo, ndHi, lenLo, lenHi, _, _⟩ := good id live
  cases side with
  | above => simpa [LinkSide.entries, stored] using And.intro ndHi lenHi
  | below => simpa [LinkSide.entries, stored] using And.intro ndLo lenLo

private theorem Threaded.cut_linkRowsBounded {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    {rows : List (CellId × Trapezoid K)} (threaded : m.Threaded edges s rows)
    (aligned : m.links.size = m.history.nodes.size) (old : m.LinkRowsBounded) :
    (m.cutThread s rows).LinkRowsBounded := by
  intro side id
  by_cases live : ∃ c, (m.cutThread s rows).history.cell? id = some c
  · exact bounded_of_live (threaded.cut_neighborsCorrect aligned) side id live
  · have saved := m.cutLinkActions_prefix_invariant s rows aligned (fun _ => True)
      (fun side id _ => (old side id).1) (m.cutLinkActions s rows).length
    simp only [List.take_length] at saved
    have row := saved.row side id (by trivial)
    rw [← cutThread_links_eq_actions] at row
    refine ⟨row.1, (row.1.length_le_of_subset (l₂ := side.entries m.links id id) (fun j mem => ?_)).trans (old side id).2⟩
    rcases row.2 j mem with before | adj
    · exact before
    · exfalso
      apply live
      rw [cutThread_history]
      cases side with
      | above => obtain ⟨_, c, _, hc, _, _⟩ := adj; exact ⟨c, hc⟩
      | below => obtain ⟨_, _, c, _, hc, _⟩ := adj; exact ⟨c, hc⟩

private theorem redirectSweep_at_other (side : LinkSide) (old dest i : CellId)
    (links : Array NeighborLinks) (ids : List CellId) (other : i ∉ ids) :
    (redirectSweep side old dest links ids)[i]? = links[i]? := by
  induction ids generalizing links with
  | nil => rfl
  | cons j rest ih =>
    have neq : j ≠ i := fun h => other (by simp [h])
    change (redirectSweep side old dest (links.modify j (redirected side old dest)) rest)[i]? = _
    rw [ih _ (fun h => other (List.mem_cons_of_mem _ h)), Array.getElem?_modify, ite_eq_right neq]

private theorem redirectSweep_size (side : LinkSide) (old dest : CellId) (links : Array NeighborLinks)
    (ids : List CellId) : (redirectSweep side old dest links ids).size = links.size := by
  induction ids generalizing links with
  | nil => rfl
  | cons i rest ih =>
    change (redirectSweep side old dest (links.modify i (redirected side old dest)) rest).size = _
    rw [ih, Array.size_modify]

omit [IsStrictOrderedRing K] in
private theorem openWall_linkRowsBounded {m n : LinkedMap K} {id : CellId} {p : Point K} {c : Trapezoid K}
    (aligned : m.links.size = m.history.nodes.size) (hc : m.history.cell? id = some c)
    (opened : m.openWall id p = some n) (before : m.NeighborsCorrect) (after : n.NeighborsCorrect)
    (oldRows : m.LinkRowsBounded) : n.LinkRowsBounded := by
  intro side i
  by_cases live : ∃ cell, n.history.cell? i = some cell
  · exact bounded_of_live after side i live
  obtain ⟨old, stored, _, _, _, _, below, above⟩ := before id ⟨c, hc⟩
  let N := m.history.nodes.size
  let low := redirectSweep .above id N m.links old.below
  let high := redirectSweep .below id (N + 1) low old.above
  let cleared := high.setIfInBounds id {}
  have snapshot : n.links = (cleared.push { below := old.below, above := [N + 1] }).push
      { below := [N], above := old.above } := by
    have proof := openWall_sweeps m id p old c hc stored aligned
    rw [opened, Option.map_some] at proof
    exact Option.some.inj proof
  have lowSize : low.size = N := (redirectSweep_size _ _ _ _ _).trans aligned
  have highSize : high.size = N := (redirectSweep_size _ _ _ _ _).trans lowSize
  have clearSize : cleared.size = N := by simp [cleared, highSize]
  have noHigh : i ≠ N + 1 := fun same =>
    live ⟨{ c with bottom := some p }, by simp [openWall_cells aligned hc opened, same, N]⟩
  have noLow : i ≠ N := fun same =>
    live ⟨{ c with top := some p }, by simp [openWall_cells aligned hc opened, same, N]⟩
  have rows : n.links[i]? = cleared[i]? := by
    rw [snapshot, Array.getElem?_push, Array.getElem?_push]
    simp [clearSize, noLow, noHigh]
  by_cases split : i = id
  · subst i
    have fits : id < cleared.size := by rw [clearSize]; exact TrapezoidMap.cell_lt_size hc
    have nul : n.links[id]? = some {} := by
      rw [rows]
      exact Array.getElem?_setIfInBounds_self_of_lt (by simpa [cleared] using fits)
    cases side <;> simp [LinkSide.entries, nul]
  · have dead : ¬ ∃ cell, m.history.cell? i = some cell := by
      rintro ⟨cell, present⟩
      apply live
      exact ⟨cell, by simp [openWall_cells aligned hc opened, ← show N = m.history.nodes.size from rfl,
        noLow, noHigh, split, present]⟩
    have notBelow : i ∉ old.below := by
      intro mem
      obtain ⟨cell, _, found, _, _⟩ := (below i).mp mem
      exact dead ⟨cell, found⟩
    have notAbove : i ∉ old.above := by
      intro mem
      obtain ⟨_, cell, _, found, _⟩ := (above i).mp mem
      exact dead ⟨cell, found⟩
    have same : n.links[i]? = m.links[i]? := by
      rw [rows]
      unfold cleared
      rw [Array.getElem?_setIfInBounds_ne (Ne.symm split)]
      exact (redirectSweep_at_other _ _ _ _ _ _ notAbove).trans (redirectSweep_at_other _ _ _ _ _ _ notBelow)
    cases side with
    | above => simpa only [LinkSide.entries, same] using oldRows .above i
    | below => simpa only [LinkSide.entries, same] using oldRows .below i

omit [IsStrictOrderedRing K] in
private theorem WallUpdate.linkRowsBounded {m n : LinkedMap K} {p : Point K} (update : WallUpdate m n p)
    (aligned : m.links.size = m.history.nodes.size) (before : m.NeighborsCorrect) (after : n.NeighborsCorrect)
    (old : m.LinkRowsBounded) : n.LinkRowsBounded := by
  rcases update with rfl | ⟨id, c, hc, _, opened⟩
  · exact old
  · exact openWall_linkRowsBounded aligned hc opened before after old

theorem insert_linkRowsBounded {m n : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (old : m.LinkRowsBounded) (base : m.CorrectPrefix edges) (freshEdge : s ∉ edges)
    (nc : NonCrossingPrefix (s :: edges)) (heights : DistinctVertexHeights (s :: edges))
    {u l : Bool} (upperFlag : u = true ↔ ¬ IsVertex edges s.upper) (lowerFlag : l = true ↔ ¬ IsVertex edges s.lower)
    (ran : m.insert s u l = some n) : n.LinkRowsBounded := by
  obtain ⟨_, _, _, up, lo, upperStage, stage, thread, rfl⟩ := insert_layers base freshEdge nc heights upperFlag lowerFlag ran
  exact thread.cut_linkRowsBounded stage.aligned (lo.linkRowsBounded upperStage.aligned upperStage.neighbors stage.neighbors
    (up.linkRowsBounded base.aligned base.neighbors upperStage.neighbors old))

theorem insertAll_linkRowsBounded {m n : LinkedMap K} {edges : List (Segment K)} {commands : List (Insertion K)}
    (old : m.LinkRowsBounded) (base : m.CorrectPrefix edges) (flags : Insertion.CorrectFlags edges commands)
    (distinct : ((commands.map (·.edge)).reverse ++ edges).Nodup)
    (nc : NonCrossingPrefix ((commands.map (·.edge)).reverse ++ edges))
    (heights : DistinctVertexHeights ((commands.map (·.edge)).reverse ++ edges))
    (ran : m.insertAll commands = some n) : n.LinkRowsBounded := by
  induction commands generalizing m edges with
  | nil => cases Option.some.inj ran; exact old
  | cons ins rest ih =>
    have assembled : (((ins :: rest).map (·.edge)).reverse ++ edges) =
        (rest.map (·.edge)).reverse ++ ins.edge :: edges := by simp [List.reverse_cons, List.append_assoc]
    rw [assembled] at distinct nc heights
    have within (t : Segment K) (mem : t ∈ ins.edge :: edges) :
        t ∈ (rest.map (·.edge)).reverse ++ ins.edge :: edges := List.mem_append_right _ mem
    have fresh := (List.nodup_cons.mp distinct.of_append_right).1
    obtain ⟨next, ranFirst, stage⟩ := insert_correct base fresh (nc.mono within) (heights.mono within) flags.1 flags.2.1
    have first := insert_linkRowsBounded old base fresh (nc.mono within) (heights.mono within) flags.1 flags.2.1 ranFirst
    have remaining : next.insertAll rest = some n := by simpa [insertAll, ranFirst, Option.bind] using ran
    exact ih first stage flags.2.2 distinct nc heights remaining

/-- Total list entries stored alongside the indexed history, including
retired cells. Each row stores at most four neighboring IDs. -/
def linkEntries (m : LinkedMap K) : Nat := (m.links.toList.map (fun r => r.below.length + r.above.length)).sum

omit [Field K] [IsStrictOrderedRing K] in
theorem linkEntries_le {m : LinkedMap K} (bounded : m.LinkRowsBounded) : m.linkEntries ≤ 4 * m.links.size := by
  have row (r : NeighborLinks) (mem : r ∈ m.links.toList) : r.below.length + r.above.length ≤ 4 := by
    obtain ⟨i, stored⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp mem)
    have below := (bounded .below i).2
    have above := (bounded .above i).2
    simp only [LinkSide.entries, stored, Option.getD_some] at below above
    omega
  unfold linkEntries
  apply (List.sum_le_sum (g := Function.const _ (4 : Nat)) row).trans_eq
  simp [List.map_const, List.sum_replicate, nsmul_eq_mul, Nat.mul_comm]

omit [IsStrictOrderedRing K] in
theorem Threaded.rowCount_le_history {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    {rows : List (CellId × Trapezoid K)} (threaded : m.Threaded edges s rows) :
    rows.length ≤ m.history.nodes.size := by
  have within : rows.map Prod.fst ⊆ List.range m.history.nodes.size := by
    intro id mem
    obtain ⟨row, there, rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (TrapezoidMap.cell_lt_size (threaded.live row there))
  simpa using threaded.unique_sources.length_le_of_subset within

end Seidel.LinkedMap

namespace Seidel.Polygon.IndexedMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {P : Polygon K}

/-- Fixed-sized records in the stored indexed map, plus list entries. -/
def storedRecords (m : P.IndexedMap) : Nat :=
  m.map.history.nodes.size + m.map.links.size + m.indices.size + m.map.linkEntries

omit [Field K] [IsStrictOrderedRing K] in
theorem storedRecords_le {m : P.IndexedMap} (verified : m.Verified)
    (aligned : m.map.links.size = m.map.history.nodes.size) (bounded : m.map.LinkRowsBounded) :
    m.storedRecords ≤ 7 * m.map.history.nodes.size := by
  have entries := LinkedMap.linkEntries_le bounded
  simp only [storedRecords, verified.1, aligned]
  omega

theorem prefix_storedRecords_le (P : Polygon K) (simple : P.Simple) {order : List P.Index}
    (perm : (order.map P.edge).Perm P.edges) (rank : Nat) :
    ∃ m, P.trapezoidateIndexed (order.take rank) = some m ∧ P.trapezoidate (order.take rank) = some m.map ∧
      m.storedRecords ≤ 7 * m.map.history.nodes.size := by
  obtain ⟨m, ran, raw, verified, valid⟩ := P.trapezoidateIndexed_prefix_correct simple perm rank
  obtain ⟨matching, flags⟩ := P.annotate_spec (order.take rank)
  have subset (s : Segment K) (mem : s ∈ ((order.take rank).map P.edge).reverse) : s ∈ P.edges :=
    perm.mem_iff.mp (((List.take_sublist rank order).map P.edge).subset (List.mem_reverse.mp mem))
  have nd := ((List.take_sublist rank order).map P.edge).nodup (perm.nodup_iff.mpr P.edges_nodup)
  have bounded := LinkedMap.insertAll_linkRowsBounded LinkedMap.empty_linkRowsBounded (LinkedMap.empty_endpointStage (K := K))
    flags (by simpa [matching] using nd) (by simpa [matching] using (P.noncrossing_edges simple).mono subset)
    (by simpa [matching] using P.distinct_edge_heights.mono subset) raw
  exact ⟨m, ran, raw, storedRecords_le verified valid.aligned bounded⟩

end Seidel.Polygon.IndexedMap
