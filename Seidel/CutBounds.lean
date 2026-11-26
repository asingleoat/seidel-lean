import Seidel.CutCorrectness

namespace Seidel.LinkedMap

open TrapezoidMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
  {rows : List (CellId × Trapezoid K)}

private theorem Threaded.run_nonempty (threaded : m.Threaded edges s rows) (side : CutSide)
    {run : CutRun K} (member : run ∈ cutRuns s side rows) : ∃ q, run.cell.Interior q := by
  obtain ⟨block, formed, sub⟩ := (cutRuns_partition s side rows).member member
  obtain ⟨row, mem, _⟩ := formed.bottom_row
  obtain ⟨b, p, _, _, _, range, _, across⟩ := threaded.row_geometry row (sub mem)
  obtain ⟨y, lower, upper⟩ := exists_between range
  have cut := across y lower upper
  have halfNonempty : ∃ q, (cutHalf s side row.2).Interior q := by
    cases side with
    | left =>
      cases left : row.2.left with
      | none => exact ⟨⟨s.xAt y - 1, y⟩, cut.1, cut.2.1, by simp [cutHalf, left], sub_lt_self _ zero_lt_one⟩
      | some t =>
        have apart : t.xAt y < s.xAt y := by simpa [Segment.pointAt, left] using cut.2.2.1
        obtain ⟨x, lo, hi⟩ := exists_between apart
        exact ⟨⟨x, y⟩, cut.1, cut.2.1, by simpa [cutHalf, left] using lo, hi⟩
    | right =>
      cases right : row.2.right with
      | none => exact ⟨⟨s.xAt y + 1, y⟩, cut.1, cut.2.1, lt_add_one _, by simp [cutHalf, right]⟩
      | some t =>
        have apart : s.xAt y < t.xAt y := by simpa [Segment.pointAt, right] using cut.2.2.2
        obtain ⟨x, lo, hi⟩ := exists_between apart
        exact ⟨⟨x, y⟩, cut.1, cut.2.1, lo, by simpa [cutHalf, right] using hi⟩
  obtain ⟨q, inside⟩ := halfNonempty
  exact ⟨q, formed.interior_of_half (fun r hm => threaded.finite_rows r (sub hm)) mem inside⟩

/-- Every post-cut live cell has nonempty interior. -/
theorem Threaded.cut_nonempty (threaded : m.Threaded edges s rows) {id : CellId} {c : Trapezoid K}
    (live : (m.cutThread s rows).history.cell? id = some c) : ∃ q, c.Interior q := by
  rcases m.history.applyThread_cell_cases s rows threaded.sources_in_bounds threaded.unique_sources live with
    ⟨saved, _⟩ | ⟨_, _, atIndex, _, rfl⟩ | ⟨_, _, atIndex, _, rfl⟩
  · exact threaded.prepared.realizes.nonempty saved
  · exact threaded.run_nonempty .left (List.mem_of_getElem? atIndex)
  · exact threaded.run_nonempty .right (List.mem_of_getElem? atIndex)

private theorem Threaded.run_bounds (threaded : m.Threaded edges s rows) (side : CutSide)
    {run : CutRun K} (member : run ∈ cutRuns s side rows) :
    run.cell.BoundsFrom (s :: edges) (IsVertex (s :: edges)) := by
  obtain ⟨block, formed, sub⟩ := (cutRuns_partition s side rows).member member
  obtain ⟨first, firstIn, firstWall⟩ := formed.bottom_row
  obtain ⟨last, lastIn, lastWall⟩ := formed.top_row
  have firstLive := threaded.live first (sub firstIn)
  have lastLive := threaded.live last (sub lastIn)
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases hp with below | above
    · exact (threaded.prepared.bounds firstLive).wall p (Or.inl (firstWall.symm.trans below))
    · exact (threaded.prepared.bounds lastLive).wall p (Or.inr (lastWall.symm.trans above))
  · intro t support
    obtain ⟨b, p₁, hb, ht₁, below, between₁, _, _⟩ := threaded.row_geometry first (sub firstIn)
    obtain ⟨b₂, p, hb₂, ht, _, between₂, above, _⟩ := threaded.row_geometry last (sub lastIn)
    have runLo := firstWall.trans hb
    have runHi := lastWall.trans ht
    have boundOfHeight (y : K) (hy : run.cell.BetweenWallsClosed y) : b.y ≤ y ∧ y ≤ p.y :=
      ⟨by simpa [runLo] using hy.1, by simpa [runHi] using hy.2⟩
    by_cases same : t = s
    · subst t
      exact ⟨by simp, fun y hy =>
        ⟨below.trans (boundOfHeight y hy).1, (boundOfHeight y hy).2.trans above⟩⟩
    · have supports (r : CellId × Trapezoid K) (hr : r ∈ block) :
          r.2.left = some t ∨ r.2.right = some t := by
        obtain ⟨eqL, eqR⟩ := formed.supports r hr
        rcases support with left | right
        · have h := eqL.symm.trans left
          cases side with
          | left => exact Or.inl h
          | right => exact (same (Option.some.inj h).symm).elim
        · have h := eqR.symm.trans right
          cases side with
          | left => exact (same (Option.some.inj h).symm).elim
          | right => exact Or.inr h
      obtain ⟨mem, spanBelow⟩ := (threaded.prepared.bounds firstLive).side t (supports first firstIn)
      have spanAbove := ((threaded.prepared.bounds lastLive).side t (supports last lastIn)).2
      have lo := (spanBelow b.y ⟨by simp [hb], by simpa [ht₁] using between₁.le⟩).1
      have hi := (spanAbove p.y ⟨by simpa [hb₂] using between₂.le, by simp [ht]⟩).2
      exact ⟨List.mem_cons_of_mem s mem, fun y hy =>
        ⟨lo.trans (boundOfHeight y hy).1, (boundOfHeight y hy).2.trans hi⟩⟩

/-- Each post-cut horizontal bound names a vertex of the new prefix, and
its lateral supports are inserted edges spanning its entire height range. -/
theorem Threaded.cut_bounds (threaded : m.Threaded edges s rows) {id : CellId} {c : Trapezoid K}
    (live : (m.cutThread s rows).history.cell? id = some c) : c.BoundsFrom (s :: edges) (IsVertex (s :: edges)) := by
  rcases m.history.applyThread_cell_cases s rows threaded.sources_in_bounds threaded.unique_sources live with
    ⟨saved, _⟩ | ⟨_, _, atIndex, _, rfl⟩ | ⟨_, _, atIndex, _, rfl⟩
  · have bounds := threaded.prepared.bounds saved
    exact ⟨bounds.wall, fun t ht =>
      ⟨List.mem_cons_of_mem s (bounds.side t ht).1, (bounds.side t ht).2⟩⟩
  · exact threaded.run_bounds .left (List.mem_of_getElem? atIndex)
  · exact threaded.run_bounds .right (List.mem_of_getElem? atIndex)

end Seidel.LinkedMap
