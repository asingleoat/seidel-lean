import Seidel.CutBounds

namespace Seidel.LinkedMap

open TrapezoidMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
  {rows : List (CellId × Trapezoid K)}

private def onCutSide (side : CutSide) (x cut : K) : Prop :=
  match side with
  | .left => x < cut
  | .right => cut < x

private theorem Threaded.run_predecessor (threaded : m.Threaded edges s rows) (side : CutSide)
    {run : CutRun K} (member : run ∈ cutRuns s side rows) {q : Point K} (inside : run.cell.Interior q) :
    ∃ row ∈ rows, row.1 ∈ run.sourcesRev ∧
      (row.2.Interior q ∨ (BeforeCutBoundary edges s q ∧ ∃ p, row.2.top = some p ∧ p.y = q.y)) ∧
      onCutSide side q.x (s.xAt q.y) := by
  obtain ⟨block, formed, sub⟩ := (cutRuns_partition s side rows).member member
  have source (row : CellId × Trapezoid K) (mem : row ∈ block) : row.1 ∈ run.sourcesRev := by
    rw [formed.sources]
    exact List.mem_reverse.mpr (List.mem_map.mpr ⟨row, mem, rfl⟩)
  have sideAt (row : CellId × Trapezoid K) (slice : (cutHalf s side row.2).OpenSlice q.y q.x) :
      onCutSide side q.x (s.xAt q.y) := by
    cases side with
    | left => exact slice.2
    | right => exact slice.1
  rcases formed.interior_cases (fun row mem => threaded.finite_rows row (sub mem)) inside with
      ⟨row, mem, half⟩ | ⟨lo, hLo, hi, hHi, p, top, bottom, left, right, level, slice⟩
  · obtain ⟨b, p, hb, hp, _, _, _, along⟩ := threaded.row_geometry row (sub mem)
    have bot : row.2.bottom.elim True (fun v => v.y < q.y) := by cases side <;> exact half.1
    have top : row.2.top.elim True (fun v => q.y < v.y) := by cases side <;> exact half.2.1
    have cut := (along q.y (by simpa [hb] using bot) (by simpa [hp] using top)).2.2
    exact ⟨row, sub mem, source row mem, Or.inl ⟨bot, top, openSlice_of_cutHalf side cut half.2.2⟩,
      sideAt row half.2.2⟩
  · have erased := threaded.erased_seam (sub hLo) (sub hHi) top bottom level left right slice
    exact ⟨lo, sub hLo, source lo hLo, Or.inr ⟨erased.1, p, top, level.symm⟩, sideAt lo slice⟩

omit [IsStrictOrderedRing K] in
private theorem Threaded.same_predecessor (threaded : m.Threaded edges s rows)
    {lo hi : CellId × Trapezoid K} (loIn : lo ∈ rows) (hiIn : hi ∈ rows) {q : Point K}
    (sourceA : lo.2.Interior q ∨ (BeforeCutBoundary edges s q ∧ ∃ p, lo.2.top = some p ∧ p.y = q.y))
    (sourceB : hi.2.Interior q ∨ (BeforeCutBoundary edges s q ∧ ∃ p, hi.2.top = some p ∧ p.y = q.y)) :
    lo.1 = hi.1 := by
  have liveA := threaded.live lo loIn
  have liveB := threaded.live hi hiIn
  rcases sourceA with a | ⟨wallA, p, topA, levelA⟩ <;> rcases sourceB with b | ⟨wallB, r, topB, levelB⟩
  · exact TrapezoidMap.Locates.unique threaded.locates q lo.1 hi.1 ⟨lo.2, liveA, a⟩ ⟨hi.2, liveB, b⟩
  · exact (threaded.prepared.realizes.interiorOff liveA a wallB).elim
  · exact (threaded.prepared.realizes.interiorOff liveB b wallA).elim
  · obtain ⟨_, _, _, _, _, _, _, trace⟩ := threaded.seed
    let height (row : CellId × Trapezoid K) : K := row.2.top.elim 0 Point.y
    have ordered := (findThreadFrom_spec.mp trace).1.top_heights_increasing threaded.prepared.neighbors
      (fun _ _ hc => threaded.prepared.realizes.nonempty hc)
    have unique : (rows.map height).Nodup := List.pairwise_map.mpr (ordered.imp fun h => h.ne)
    have h : height lo = height hi := by simp [height, topA, topB, levelA, levelB]
    exact congrArg Prod.fst (List.inj_on_of_nodup_map unique loIn hiIn h)

private def runAddress (m : LinkedMap K) (s : Segment K) (rows : List (CellId × Trapezoid K))
    (side : CutSide) (j : Nat) : CellId :=
  match side with
  | .left => m.history.nodes.size + j
  | .right => m.history.nodes.size + (cutRuns s .left rows).length + j

private theorem Threaded.interior_origin (threaded : m.Threaded edges s rows) {id : CellId} {q : Point K}
    (inside : (m.cutThread s rows).history.Contains id q) :
    (m.history.Contains id q ∧ id ∉ rows.map Prod.fst) ∨
      ∃ (side : CutSide) (j : Nat) (run : CutRun K) (row : CellId × Trapezoid K),
        (cutRuns s side rows)[j]? = some run ∧ id = runAddress m s rows side j ∧
        row ∈ rows ∧ row.1 ∈ run.sourcesRev ∧
        (row.2.Interior q ∨ (BeforeCutBoundary edges s q ∧ ∃ p, row.2.top = some p ∧ p.y = q.y)) ∧
        onCutSide side q.x (s.xAt q.y) := by
  obtain ⟨c, live, int⟩ := inside
  rcases m.history.applyThread_cell_cases s rows threaded.sources_in_bounds threaded.unique_sources live with
    ⟨saved, outside⟩ | ⟨j, run, atRun, address, rfl⟩ | ⟨j, run, atRun, address, rfl⟩
  · exact Or.inl ⟨⟨c, saved, int⟩, outside⟩
  · obtain ⟨row, mem, source, p, h⟩ := threaded.run_predecessor .left (List.mem_of_getElem? atRun) int
    exact Or.inr ⟨.left, j, run, row, atRun, address, mem, source, p, h⟩
  · obtain ⟨row, mem, source, p, h⟩ := threaded.run_predecessor .right (List.mem_of_getElem? atRun) int
    exact Or.inr ⟨.right, j, run, row, atRun, address, mem, source, p, h⟩

omit [IsStrictOrderedRing K] in
private theorem Threaded.same_run_address (threaded : m.Threaded edges s rows) (side : CutSide)
    {i j k : CellId} (source : i ∈ rows.map Prod.fst) {a b : CutRun K}
    (atA : (cutRuns s side rows)[j]? = some a) (atB : (cutRuns s side rows)[k]? = some b)
    (fromA : i ∈ a.sourcesRev) (fromB : i ∈ b.sourcesRev) :
    runAddress m s rows side j = runAddress m s rows side k := by
  have fits := threaded.sources_in_bounds i source
  have unique := threaded.unique_sources
  cases side with
  | left =>
    obtain ⟨_, _, other, mem⟩ := source_in_cutRuns s .right rows source
    have routeA := m.history.applyThread_at_source s rows atA other fromA mem fits unique
    have routeB := m.history.applyThread_at_source s rows atB other fromB mem fits unique
    exact (Node.x.inj (Option.some.inj (routeA.symm.trans routeB))).2.1
  | right =>
    obtain ⟨_, _, other, mem⟩ := source_in_cutRuns s .left rows source
    have routeA := m.history.applyThread_at_source s rows other atA mem fromA fits unique
    have routeB := m.history.applyThread_at_source s rows other atB mem fromB fits unique
    exact (Node.x.inj (Option.some.inj (routeA.symm.trans routeB))).2.2

/-- A point belongs to at most one live open cell after the cut and coalescing. -/
theorem Threaded.cut_unique (threaded : m.Threaded edges s rows) (q : Point K) (i j : CellId)
    (atI : (m.cutThread s rows).history.Contains i q) (atJ : (m.cutThread s rows).history.Contains j q) : i = j := by
  have excludes (id : CellId) (h : m.history.Contains id q) (outside : id ∉ rows.map Prod.fst)
      (row : CellId × Trapezoid K) (mem : row ∈ rows)
      (source : row.2.Interior q ∨ (BeforeCutBoundary edges s q ∧ ∃ p, row.2.top = some p ∧ p.y = q.y)) : False := by
    rcases source with same | ⟨wall, _⟩
    · have eq := TrapezoidMap.Locates.unique threaded.locates q row.1 id ⟨row.2, threaded.live row mem, same⟩ h
      exact outside (List.mem_map.mpr ⟨row, mem, eq⟩)
    · obtain ⟨_, live, inside⟩ := h
      exact threaded.prepared.realizes.interiorOff live inside wall
  rcases threaded.interior_origin atI with ⟨oldI, outsideI⟩ | ⟨sideI, a, lo, rowA, inA, addrA, memA, srcA, pA, signA⟩ <;>
    rcases threaded.interior_origin atJ with ⟨oldJ, outsideJ⟩ | ⟨sideJ, b, hi, rowB, inB, addrB, memB, srcB, pB, signB⟩
  · exact TrapezoidMap.Locates.unique threaded.locates q i j oldI oldJ
  · exact (excludes i oldI outsideI rowB memB pB).elim
  · exact (excludes j oldJ outsideJ rowA memA pA).elim
  · have side : sideI = sideJ := by
      cases sideI <;> cases sideJ <;> first | rfl | exact (lt_asymm signA signB).elim
    subst sideJ
    have source := threaded.same_predecessor memA memB pA pB
    have mem : rowA.1 ∈ rows.map Prod.fst := List.mem_map.mpr ⟨rowA, memA, rfl⟩
    exact addrA.trans ((threaded.same_run_address sideI mem inA inB srcA (source.symm ▸ srcB)).trans addrB.symm)

/-- Cutting and coalescing preserve the independent geometric specification of
live cells, including the boundary and nonempty interior of each new cell. -/
theorem Threaded.cut_realizes (threaded : m.Threaded edges s rows) :
    (m.cutThread s rows).history.Realizes (s :: edges) :=
  realizesBoundary_of_partition (fun _ => threaded.cut_covers) threaded.cut_interior_off
    threaded.cut_nonempty threaded.cut_unique

end Seidel.LinkedMap
