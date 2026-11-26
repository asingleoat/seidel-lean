import Seidel.HistoryRefinement
import Seidel.Thread

namespace Seidel.TrapezoidMap

variable {K : Type} [Ring K] [LinearOrder K]

omit [Ring K] in
private theorem applyThread_preserves_decisions (m : TrapezoidMap K) (s : Segment K)
    (rows : List (CellId × Trapezoid K))
    (live : ∀ i ∈ rows.map Prod.fst, ∃ c, m.cell? i = some c)
    (i : Nat) (node : Node K) : m.nodes[i]? = some node →
    match node with
    | .sink _ => True
    | _ => (m.applyThread s rows).nodes[i]? = some node := by
  intro old
  have fits : i < m.nodes.size := (Array.getElem?_eq_some_iff.mp old).1
  cases node with
  | sink => trivial
  | y | x =>
    have outside : i ∉ rows.map Prod.fst := by
      intro member
      obtain ⟨c, hc⟩ := live i member
      simp [cell?, old] at hc
    exact (applyThread_other_node m s rows fits outside).trans old

omit [Ring K] in
private theorem sources_in_bounds {m : TrapezoidMap K} {rows : List (CellId × Trapezoid K)}
    (live : ∀ i ∈ rows.map Prod.fst, ∃ c, m.cell? i = some c) :
    ∀ i ∈ rows.map Prod.fst, i < m.nodes.size := by
  intro i member
  obtain ⟨_, h⟩ := live i member
  exact cell_lt_size h

/-- When the old search reaches a threaded row, the new search follows its
X decision to the sink allocated for that side's coalesced run. -/
theorem applyThread_walk_at_source (m : TrapezoidMap K) (s : Segment K)
    (rows : List (CellId × Trapezoid K)) (q : Point K) (tie : Node K → Option Nat)
    (live : ∀ i ∈ rows.map Prod.fst, ∃ c, m.cell? i = some c) (unique : (rows.map Prod.fst).Nodup)
    {start i leftIndex rightIndex : Nat} {lo hi : CutRun K}
    (leftRun : (cutRuns s .left rows)[leftIndex]? = some lo)
    (rightRun : (cutRuns s .right rows)[rightIndex]? = some hi)
    (fromLeft : i ∈ lo.sourcesRev) (fromRight : i ∈ hi.sourcesRev)
    (prior : m.walk q tie start m.nodes.size = some i) (offLine : s.orient q ≠ 0) :
    let updated := m.applyThread s rows
    updated.walk q tie start updated.nodes.size = some (if 0 < s.orient q then
      m.nodes.size + leftIndex else m.nodes.size + (cutRuns s .left rows).length + rightIndex) := by
  intro updated
  obtain ⟨c, hc⟩ := m.walk_returns_cell q tie prior
  have leftSink := m.applyThread_left_run s rows leftRun (sources_in_bounds live)
  have rightSink := m.applyThread_right_run s rows rightRun (sources_in_bounds live)
  have cut := m.applyThread_at_source s rows leftRun rightRun fromLeft fromRight (cell_lt_size hc) unique
  let extra := (cutRuns s .left rows).length + (cutRuns s .right rows).length
  have enough : 2 ≤ extra := by
    have l := (List.getElem?_eq_some_iff.mp leftRun).1
    have r := (List.getElem?_eq_some_iff.mp rightRun).1
    dsimp [extra]
    omega
  have suffix : updated.walk q tie i 2 = some (if 0 < s.orient q then
      m.nodes.size + leftIndex else m.nodes.size + (cutRuns s .left rows).length + rightIndex) := by
    rcases lt_or_gt_of_ne offLine with negative | positive
    · simp [walk, updated, cut, Node.select, negative, negative.not_gt, rightSink]
    · simp [walk, updated, cut, Node.select, positive, leftSink]
  have hSize : updated.nodes.size = m.nodes.size + extra := by
    rw [applyThread_nodes_size]
    exact Nat.add_assoc _ _ _
  rw [hSize]
  exact m.walk_refine updated q tie (m.applyThread_preserves_decisions s rows live) prior
    (updated.walk_some_of_more_fuel q tie suffix enough)

/-- A query whose old sink was outside the thread keeps that sink. -/
theorem applyThread_walk_stays (m : TrapezoidMap K) (s : Segment K)
    (rows : List (CellId × Trapezoid K)) (q : Point K) (tie : Node K → Option Nat)
    (live : ∀ i ∈ rows.map Prod.fst, ∃ c, m.cell? i = some c)
    {start i : Nat} (prior : m.walk q tie start m.nodes.size = some i)
    (outside : i ∉ rows.map Prod.fst) :
    let updated := m.applyThread s rows
    updated.walk q tie start updated.nodes.size = some i := by
  intro updated
  cases rows with
  | nil => exact prior
  | cons row rest =>
    obtain ⟨c, hc⟩ := m.walk_returns_cell q tie prior
    have oldSink : m.nodes[i]? = some (.sink c) := by
      simp only [cell?] at hc
      split at hc <;> simp_all
    have saved := (m.applyThread_other_node s (row :: rest) (cell_lt_size hc) outside).trans oldSink
    let extra := (cutRuns s .left (row :: rest)).length + (cutRuns s .right (row :: rest)).length
    obtain ⟨l, _, atIndex, _⟩ := source_in_cutRuns s .left (row :: rest) (i := row.1) (by simp)
    have lFits := (List.getElem?_eq_some_iff.mp atIndex).1
    have enough : 1 ≤ extra := by
      dsimp [extra]
      omega
    have suffix : updated.walk q tie i 1 = some i := by simp [walk, updated, saved]
    have hSize : updated.nodes.size = m.nodes.size + extra := by
      rw [applyThread_nodes_size]
      exact Nat.add_assoc _ _ _
    rw [hSize]
    exact m.walk_refine updated q tie (m.applyThread_preserves_decisions s (row :: rest) live) prior
      (updated.walk_some_of_more_fuel q tie suffix enough)

end Seidel.TrapezoidMap
