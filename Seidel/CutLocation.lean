import Seidel.CutUniqueness

namespace Seidel.LinkedMap

open TrapezoidMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
  {rows : List (CellId × Trapezoid K)}

private theorem weak_in_run (threaded : m.Threaded edges s rows) (side : CutSide)
    {run : CutRun K} (member : run ∈ cutRuns s side rows) {row : CellId × Trapezoid K}
    (source : row.1 ∈ run.sourcesRev) (rowIn : row ∈ rows) {q : Point K}
    (near : (cutHalf s side row.2).WeakInterior q) : run.cell.WeakInterior q := by
  obtain ⟨block, formed, sub⟩ := (cutRuns_partition s side rows).member member
  rw [formed.sources] at source
  obtain ⟨r, hr, key⟩ := List.mem_map.mp (List.mem_reverse.mp source)
  have old := threaded.live r (sub hr)
  rw [key] at old
  have same := Prod.ext key (Option.some.inj (old.symm.trans (threaded.live row rowIn)))
  subst r
  have height : row.2.BetweenWallsClosed q.y := by cases side <;> exact ⟨near.1, near.2.1⟩
  have runHeight := formed.closed_heights_of_row
    (fun r mem => threaded.finite_rows r (sub mem)) hr height
  obtain ⟨left, right⟩ := formed.supports row hr
  refine ⟨runHeight.1, runHeight.2, ?_, ?_⟩
  · simpa only [left] using near.2.2.1
  · simpa only [right] using near.2.2.2

/-- After the cut, root search still succeeds at every query off the
inserted segments and returns a live cell whose closure contains it. -/
theorem Threaded.cut_weakLocates (threaded : m.Threaded edges s rows)
    (weak : m.history.WeakLocates edges) : (m.cutThread s rows).history.WeakLocates (s :: edges) := by
  intro q off
  obtain ⟨id, cell, prior, live, nearby⟩ := weak q (fun t ht => off t (List.mem_cons_of_mem s ht))
  have threadLive (i : CellId) (mem : i ∈ rows.map Prod.fst) : ∃ c, m.history.cell? i = some c := by
    obtain ⟨row, rowIn, rfl⟩ := List.mem_map.mp mem
    exact ⟨row.2, threaded.live row rowIn⟩
  by_cases visited : id ∈ rows.map Prod.fst
  · obtain ⟨l, lo, leftRun, fromLeft⟩ := source_in_cutRuns s .left rows visited
    obtain ⟨r, hi, rightRun, fromRight⟩ := source_in_cutRuns s .right rows visited
    obtain ⟨row, rowIn, key⟩ := List.mem_map.mp visited
    have rLive := threaded.live row rowIn
    rw [key] at rLive
    have eq := Option.some.inj (live.symm.trans rLive)
    subst cell
    obtain ⟨b, p, hb, hp, low, _, high, _⟩ := threaded.row_geometry row rowIn
    have sRange : s.SpansHeight q.y :=
      ⟨low.trans (by simpa [hb] using nearby.1), (show q.y ≤ p.y by simpa [hp] using nearby.2.1).trans high⟩
    have offLine : s.orient q ≠ 0 := fun eq => off s (by simp)
      ⟨sRange.1, sRange.2, (s.orient_zero_iff q).mp eq⟩
    have routed := m.history.applyThread_walk_at_source s rows q Node.tieUp threadLive threaded.unique_sources
      leftRun rightRun fromLeft fromRight prior offLine
    rcases lt_or_gt_of_ne offLine with negative | positive
    · have x := (s.orient_neg_iff q).mp negative
      have nearHalf : (cutHalf s .right row.2).WeakInterior q :=
        ⟨nearby.1, nearby.2.1, x.le, nearby.2.2.2⟩
      have rightSink := m.history.applyThread_right_run s rows rightRun threaded.sources_in_bounds
      exact ⟨m.history.nodes.size + (cutRuns s .left rows).length + r, hi.cell,
        by simpa [TrapezoidMap.locateUp, TrapezoidMap.locateUpFrom, negative.not_gt] using routed,
        by simp only [cutThread_history, cell?, rightSink],
        weak_in_run threaded .right (List.mem_of_getElem? rightRun) (key.symm ▸ fromRight) rowIn nearHalf⟩
    · have x := (s.orient_pos_iff q).mp positive
      have nearHalf : (cutHalf s .left row.2).WeakInterior q :=
        ⟨nearby.1, nearby.2.1, nearby.2.2.1, x.le⟩
      have leftSink := m.history.applyThread_left_run s rows leftRun threaded.sources_in_bounds
      exact ⟨m.history.nodes.size + l, lo.cell,
        by simpa [TrapezoidMap.locateUp, TrapezoidMap.locateUpFrom, positive] using routed,
        by simp only [cutThread_history, cell?, leftSink],
        weak_in_run threaded .left (List.mem_of_getElem? leftRun) (key.symm ▸ fromLeft) rowIn nearHalf⟩
  · have saved := m.history.applyThread_other_node s rows (cell_lt_size live) visited
    have walk := m.history.applyThread_walk_stays s rows q Node.tieUp threadLive prior visited
    exact ⟨id, cell, walk, by simpa only [cutThread_history, cell?, saved] using live, nearby⟩

/-- The same history locates every open live cell, even for queries at an
old horizontal decision height that is now interior to a coalesced cell. -/
theorem Threaded.cut_locates (threaded : m.Threaded edges s rows)
    (weak : m.history.WeakLocates edges) : (m.cutThread s rows).history.Locates :=
  TrapezoidMap.WeakLocates.locates (threaded.cut_weakLocates weak) threaded.cut_realizes threaded.cut_unique

end Seidel.LinkedMap
