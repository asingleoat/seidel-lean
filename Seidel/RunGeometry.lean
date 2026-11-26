import Seidel.CellBounds
import Seidel.CutGeometry
import Seidel.Thread

namespace Seidel.TrapezoidMap.CutRun

variable {K : Type} [Field K] [LinearOrder K]

omit [Field K] in
theorem FormedFrom.bottom_row {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : FormedFrom s side block run) :
    ∃ row ∈ block, run.cell.bottom = row.2.bottom := by
  induction formed with
  | single row => exact ⟨row, List.mem_cons_self, by cases side <;> rfl⟩
  | joined _ _ _ ih =>
    obtain ⟨row, mem, bottom⟩ := ih
    exact ⟨row, List.mem_append_left _ mem, bottom⟩

omit [Field K] in
theorem FormedFrom.top_row {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : FormedFrom s side block run) :
    ∃ row ∈ block, run.cell.top = row.2.top := by
  cases formed with
  | single row => exact ⟨row, List.mem_cons_self, by cases side <;> rfl⟩
  | joined _ row _ => exact ⟨row, List.mem_append_right _ List.mem_cons_self, by cases side <;> rfl⟩

omit [Field K] in
theorem FormedFrom.top_last {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : FormedFrom s side block run) {row} (last : block.getLast? = some row) :
    run.cell.top = row.2.top := by
  cases formed with
  | single first =>
    have eq : first = row := Option.some.inj last
    subst first
    cases side <;> rfl
  | joined _ final _ =>
    have eq : final = row := by simpa using last
    subst final
    cases side <;> rfl

omit [Field K] in
/-- The reversed source list names the last row first and the first row last.
These rows supply the run's two horizontal bounds. -/
theorem FormedFrom.bound_sources {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : FormedFrom s side block run) :
    ∃ lo ∈ block, ∃ hi ∈ block, run.sourcesRev.getLast? = some lo.1 ∧ run.sourcesRev.head? = some hi.1 ∧
      run.cell.bottom = lo.2.bottom ∧ run.cell.top = hi.2.top := by
  induction formed with
  | single row =>
    exact ⟨row, List.mem_cons_self, row, List.mem_cons_self, rfl, rfl, by cases side <;> rfl, by cases side <;> rfl⟩
  | @joined prior run previous row same ih =>
    obtain ⟨lo, loMem, hi, _, last, _, bottom, _⟩ := ih
    have newLast : (row.1 :: run.sourcesRev).getLast? = some lo.1 := by
      cases rs : run.sourcesRev with
      | nil => simp [rs] at last
      | cons head tail => simpa [rs] using last
    exact ⟨lo, List.mem_append_left _ loMem, row, List.mem_append_right _ List.mem_cons_self,
      newLast, rfl, bottom, by cases side <;> rfl⟩

omit [Field K] in
private theorem half_bottom (s : Segment K) (side : CutSide) (c : Trapezoid K) :
    (cutHalf s side c).bottom = c.bottom := by cases side <;> rfl

omit [Field K] in
private theorem half_top (s : Segment K) (side : CutSide) (c : Trapezoid K) :
    (cutHalf s side c).top = c.top := by cases side <;> rfl

omit [Field K] in
/-- Two consecutive compatible halves belong to one output run. -/
theorem Partition.joined_pair {s : Segment K} {side : CutSide} {rows : List (CellId × Trapezoid K)}
    {runs : List (CutRun K)} (partition : Partition s side rows runs)
    {i : Nat} {lo hi : CellId × Trapezoid K}
    (lower : rows[i]? = some lo) (upper : rows[i + 1]? = some hi)
    (compatible : let a := cutHalf s side lo.2; let b := cutHalf s side hi.2
      a.top = b.bottom ∧ a.left = b.left ∧ a.right = b.right) :
    ∃ (run : CutRun K) (block : List (CellId × Trapezoid K)),
      run ∈ runs ∧ FormedFrom s side block run ∧ block ⊆ rows ∧ lo ∈ block ∧ hi ∈ block := by
  induction partition generalizing i with
  | nil => simp at lower
  | @cons block rest run runs formed tail separated ih =>
    by_cases lowerIn : i < block.length
    · rw [List.getElem?_append_left lowerIn] at lower
      have loMem := List.mem_of_getElem? lower
      by_cases upperIn : i + 1 < block.length
      · rw [List.getElem?_append_left upperIn] at upper
        exact ⟨run, block, List.mem_cons_self, formed, fun _ hm => List.mem_append_left _ hm,
          loMem, List.mem_of_getElem? upper⟩
      · have first := Nat.le_of_not_gt upperIn
        rw [List.getElem?_append_right first] at upper
        have sameIndex : i + 1 - block.length = 0 := by omega
        rw [sameIndex, ← List.head?_eq_getElem?] at upper
        have last : block.getLast? = some lo := by
          rw [List.getLast?_eq_getElem?, show block.length - 1 = i by omega]
          exact lower
        have hp : run.cell.top = (cutHalf s side lo.2).top := by
          rw [formed.top_last last, half_top]
        obtain ⟨left, right⟩ := formed.supports lo loMem
        exact (separated hi upper ⟨hp.trans compatible.1, left.trans compatible.2.1,
          right.trans compatible.2.2⟩).elim
    · have past := Nat.le_of_not_gt lowerIn
      rw [List.getElem?_append_right past] at lower
      rw [List.getElem?_append_right (show block.length ≤ i + 1 by omega),
        show i + 1 - block.length = (i - block.length) + 1 by omega] at upper
      obtain ⟨r, part, mem, rel, sub, a, b⟩ := ih lower upper
      exact ⟨r, part, List.mem_cons_of_mem _ mem, rel, fun _ h => List.mem_append_right _ (sub h), a, b⟩

omit [Field K] in
/-- A run of vertically nonempty and bounded rows has strictly ordered
finite bottom and top walls. -/
theorem FormedFrom.finite_walls {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : FormedFrom s side block run)
    (finiteRows : ∀ row ∈ block, ∃ b p, row.2.bottom = some b ∧ row.2.top = some p ∧ b.y < p.y) :
    ∃ b p, run.cell.bottom = some b ∧ run.cell.top = some p ∧ b.y < p.y := by
  induction formed with
  | single row => simpa [half_top, half_bottom] using finiteRows row List.mem_cons_self
  | @joined prior run formed row same ih =>
    obtain ⟨b, w, hb, hw, below⟩ := ih (fun r member => finiteRows r (List.mem_append_left _ member))
    obtain ⟨v, p, hv, hp, above⟩ := finiteRows row (List.mem_append_right _ List.mem_cons_self)
    have middle := same.1
    rw [hw, half_bottom, hv] at middle
    have eq := Option.some.inj middle
    subst v
    exact ⟨b, p, hb, (half_top s side row.2).trans hp, below.trans above⟩

omit [Field K] in
theorem FormedFrom.closed_heights_of_row {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : FormedFrom s side block run)
    (finiteRows : ∀ row ∈ block, ∃ b p, row.2.bottom = some b ∧ row.2.top = some p ∧ b.y < p.y)
    {row : CellId × Trapezoid K} (mem : row ∈ block) {y : K} (height : row.2.BetweenWallsClosed y) :
    run.cell.BetweenWallsClosed y := by
  induction formed with
  | single first =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨by simpa [half_bottom] using height.1, by simpa [half_top] using height.2⟩
  | @joined prior run formed next same ih =>
    have finitePrior r hm := finiteRows r (List.mem_append_left _ hm)
    obtain ⟨b, wall, hb, ht, below⟩ := formed.finite_walls finitePrior
    obtain ⟨wall', p, hb', ht', above⟩ := finiteRows next (List.mem_append_right _ List.mem_cons_self)
    have middle := same.1
    rw [ht, half_bottom, hb'] at middle
    have eq := Option.some.inj middle
    subst wall'
    rcases List.mem_append.mp mem with earlier | last
    · have old := ih finitePrior earlier
      refine ⟨old.1, ?_⟩
      have h : y ≤ p.y := (show y ≤ wall.y by simpa [ht] using old.2).trans above.le
      simpa [half_top, ht'] using h
    · obtain rfl := List.mem_singleton.mp last
      have h : b.y ≤ y := below.le.trans (show wall.y ≤ y by simpa [hb'] using height.1)
      exact ⟨by simpa [hb] using h, by simpa [half_top] using height.2⟩

/-- If both incident halves belong to one run, their common open wall
slice is in the interior of that run. -/
theorem FormedFrom.interior_on_join {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : FormedFrom s side block run)
    (finiteRows : ∀ row ∈ block, ∃ b p, row.2.bottom = some b ∧ row.2.top = some p ∧ b.y < p.y)
    {lo hi : CellId × Trapezoid K} (loMem : lo ∈ block) (hiMem : hi ∈ block) {wall q : Point K}
    (top : lo.2.top = some wall) (bottom : hi.2.bottom = some wall) (level : q.y = wall.y)
    (slice : (cutHalf s side lo.2).OpenSlice q.y q.x) : run.cell.Interior q := by
  obtain ⟨b, pl, hb, ht, loBefore⟩ := finiteRows lo loMem
  obtain ⟨ph, p, hb', ht', hiAfter⟩ := finiteRows hi hiMem
  have eq := Option.some.inj (ht.symm.trans top)
  subst pl
  have eq := Option.some.inj (hb'.symm.trans bottom)
  subst ph
  have runLo := (formed.closed_heights_of_row finiteRows loMem
    (y := b.y) ⟨by simp [hb], by simpa [top] using loBefore.le⟩).1
  have runHi := (formed.closed_heights_of_row finiteRows hiMem
    (y := p.y) ⟨by simpa [bottom] using hiAfter.le, by simp [ht']⟩).2
  obtain ⟨left, right⟩ := formed.supports lo loMem
  refine ⟨?_, ?_, by simpa [Trapezoid.OpenSlice, left, right] using slice⟩
  · cases h : run.cell.bottom with
    | none => trivial
    | some v => exact (show v.y ≤ b.y by simpa [h] using runLo).trans_lt (level ▸ loBefore)
  · cases h : run.cell.top with
    | none => trivial
    | some v => exact (show q.y < p.y by simpa [level] using hiAfter).trans_le (by simpa [h] using runHi)

private theorem interior_joined {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : FormedFrom s side block run)
    (finiteRows : ∀ row ∈ block, ∃ b p, row.2.bottom = some b ∧ row.2.top = some p ∧ b.y < p.y)
    (row : CellId × Trapezoid K)
    (rowWalls : ∃ b p, row.2.bottom = some b ∧ row.2.top = some p ∧ b.y < p.y)
    (same : let next := cutHalf s side row.2
      run.cell.top = next.bottom ∧ run.cell.left = next.left ∧ run.cell.right = next.right)
    (q : Point K) :
    ∃ wall, run.cell.top = some wall ∧ row.2.bottom = some wall ∧
      (({ run.cell with top := (cutHalf s side row.2).top } : Trapezoid K).Interior q ↔
        run.cell.Interior q ∨ (cutHalf s side row.2).Interior q ∨
        (q.y = wall.y ∧ run.cell.OpenSlice q.y q.x)) := by
  obtain ⟨b, w, hb, hw, below⟩ := formed.finite_walls finiteRows
  obtain ⟨v, p, hv, hp, above⟩ := rowWalls
  have middle := same.1
  rw [hw, half_bottom, hv] at middle
  have eq := Option.some.inj middle
  subst v
  refine ⟨w, hw, hv, run.cell.interior_join (cutHalf s side row.2) w q hw
    ((half_bottom s side row.2).trans hv) same.2.1 same.2.2 ?_ ?_⟩
  · simpa [hb] using below
  · simpa [half_top, hp] using above

/-- Coalescing preserves the interior of every constituent half-cell. -/
theorem FormedFrom.interior_of_half {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : FormedFrom s side block run)
    (finiteRows : ∀ row ∈ block, ∃ b p, row.2.bottom = some b ∧ row.2.top = some p ∧ b.y < p.y)
    {q : Point K} {row : CellId × Trapezoid K} (mem : row ∈ block) (inside : (cutHalf s side row.2).Interior q) :
    run.cell.Interior q := by
  induction formed with
  | single r =>
    obtain rfl := List.mem_singleton.mp mem
    exact inside
  | joined prior next same ih =>
    have finitePrior r hm := finiteRows r (List.mem_append_left _ hm)
    obtain ⟨_, _, _, joined⟩ := interior_joined prior finitePrior next
      (finiteRows next (List.mem_append_right _ List.mem_cons_self)) same q
    apply joined.mpr
    rcases List.mem_append.mp mem with before | final
    · exact Or.inl (ih finitePrior before)
    · have eq := List.mem_singleton.mp final
      subst row
      exact Or.inr (Or.inl inside)

/-- Every point interior to a coalesced run was either inside a constituent
half or on the open slice of a wall removed by joining two compatible halves. -/
theorem FormedFrom.interior_cases {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : FormedFrom s side block run)
    (finiteRows : ∀ row ∈ block, ∃ b p, row.2.bottom = some b ∧ row.2.top = some p ∧ b.y < p.y)
    {q : Point K} (inside : run.cell.Interior q) :
    (∃ row ∈ block, (cutHalf s side row.2).Interior q) ∨
      ∃ lo ∈ block, ∃ hi ∈ block, ∃ wall, lo.2.top = some wall ∧ hi.2.bottom = some wall ∧
        (cutHalf s side lo.2).left = (cutHalf s side hi.2).left ∧
        (cutHalf s side lo.2).right = (cutHalf s side hi.2).right ∧
        q.y = wall.y ∧ (cutHalf s side lo.2).OpenSlice q.y q.x := by
  induction formed with
  | single row => exact Or.inl ⟨row, List.mem_cons_self, inside⟩
  | joined prior next same ih =>
    have finitePrior r hm := finiteRows r (List.mem_append_left _ hm)
    obtain ⟨wall, wallA, wallB, joined⟩ := interior_joined prior finitePrior next
      (finiteRows next (List.mem_append_right _ List.mem_cons_self)) same q
    rcases joined.mp inside with old | nextInside | ⟨level, slice⟩
    · rcases ih finitePrior old with ⟨row, mem, hint⟩ | ⟨lo, hlo, hi, hhi, wall, data⟩
      · exact Or.inl ⟨row, List.mem_append_left _ mem, hint⟩
      · exact Or.inr ⟨lo, List.mem_append_left _ hlo, hi, List.mem_append_left _ hhi, wall, data⟩
    · exact Or.inl ⟨next, List.mem_append_right _ List.mem_cons_self, nextInside⟩
    · obtain ⟨row, mem, top⟩ := prior.top_row
      obtain ⟨sameLeft, sameRight⟩ := prior.supports row mem
      refine Or.inr ⟨row, List.mem_append_left _ mem, next, List.mem_append_right _ List.mem_cons_self,
        wall, top.symm.trans wallA, wallB, sameLeft.symm.trans same.2.1, sameRight.symm.trans same.2.2,
        level, ?_⟩
      simpa [Trapezoid.OpenSlice, sameLeft, sameRight] using slice

end Seidel.TrapezoidMap.CutRun
