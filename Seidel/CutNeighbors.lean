import Seidel.CutUniqueness
import Seidel.NeighborDegree
import Seidel.ThreadNeighbors

namespace Seidel.LinkedMap

open TrapezoidMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
  {rows : List (CellId × Trapezoid K)}

private theorem cutPoint_in_row (threaded : m.Threaded edges s rows)
    {row : CellId × Trapezoid K} (member : row ∈ rows) {y : K} (closed : row.2.BetweenWallsClosed y) :
    row.2.WeakInterior (s.pointAt y) := by
  obtain ⟨b, p, hb, hp, low, between, high, along⟩ := threaded.row_geometry row member
  obtain ⟨a, ha, ap⟩ := exists_between between
  have span : s.SpansHeight y :=
    ⟨low.trans (by simpa [hb] using closed.1), (show y ≤ p.y by simpa [hp] using closed.2).trans high⟩
  exact threaded.prepared.cut_on_closed_row threaded.disjoint ⟨low.trans_lt ha, ap.trans_le high⟩
    (along a ha ap) (threaded.live row member) span closed

omit [IsStrictOrderedRing K] in
private theorem slice_in_old_of_cut {c : Trapezoid K} (side : CutSide) {y x : K}
    (cut : c.WeakInterior (s.pointAt y)) (slice : (cutHalf s side c).OpenSlice y x) :
    c.OpenSlice y x := by
  cases side with
  | left =>
    refine ⟨slice.1, ?_⟩
    cases hr : c.right with
    | none => trivial
    | some t =>
      exact (show x < s.xAt y from slice.2).trans_le (by simpa [hr, Segment.pointAt] using cut.2.2.2)
  | right =>
    refine ⟨?_, slice.2⟩
    cases hl : c.left with
    | none => trivial
    | some t =>
      exact (show t.xAt y ≤ s.xAt y by simpa [hl, Segment.pointAt] using cut.2.2.1).trans_lt
        (show s.xAt y < x from slice.1)

private def wallBound (upper : Bool) (c : Trapezoid K) : Option (Point K) :=
  if upper then c.top else c.bottom

private theorem run_wall_row (threaded : m.Threaded edges s rows) (upper : Bool) (side : CutSide)
    {run : CutRun K} (member : run ∈ cutRuns s side rows) {p : Point K} (wall : wallBound upper run.cell = some p) :
    ∃ row ∈ rows, row.1 ∈ run.sourcesRev ∧ wallBound upper row.2 = some p ∧
      row.2.BetweenWallsClosed p.y ∧ run.cell.left = (cutHalf s side row.2).left ∧
      run.cell.right = (cutHalf s side row.2).right := by
  obtain ⟨block, formed, sub⟩ := (cutRuns_partition s side rows).member member
  have source (r : CellId × Trapezoid K) (hr : r ∈ block) : r.1 ∈ run.sourcesRev := by
    rw [formed.sources]
    exact List.mem_reverse.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have finiteRows : ∀ row ∈ block, ∃ b w, row.2.bottom = some b ∧ row.2.top = some w ∧ b.y < w.y :=
    fun row hm => threaded.finite_rows row (sub hm)
  cases upper with
  | false =>
    obtain ⟨r, hr, bound⟩ := formed.bottom_row
    obtain ⟨b, w, hb, hw, between⟩ := finiteRows r hr
    have same : r.2.bottom = some p := bound.symm.trans wall
    have be := Option.some.inj (hb.symm.trans same)
    subst b
    exact ⟨r, sub hr, source r hr, same, ⟨by simp [same], by simpa [hw] using between.le⟩,
      formed.supports r hr⟩
  | true =>
    obtain ⟨r, hr, bound⟩ := formed.top_row
    obtain ⟨b, w, hb, hw, between⟩ := finiteRows r hr
    have same : r.2.top = some p := bound.symm.trans wall
    have we := Option.some.inj (hw.symm.trans same)
    subst w
    exact ⟨r, sub hr, source r hr, same, ⟨by simpa [hb] using between.le, by simp [same]⟩,
      formed.supports r hr⟩

private theorem wall_ancestry (threaded : m.Threaded edges s rows) (upper : Bool)
    {id : CellId} {c : Trapezoid K} (live : (m.cutThread s rows).history.cell? id = some c)
    {p : Point K} (wall : wallBound upper c = some p) {x : K} (slice : c.OpenSlice p.y x) :
    ∃ prev old, m.history.cell? prev = some old ∧ wallBound upper old = some p ∧ old.OpenSlice p.y x ∧
      id ∈ liveSuccessors (m.cutThread s rows).history prev ∧ (prev ∈ rows.map Prod.fst ∨ prev = id) := by
  rcases m.history.applyThread_cell_cases s rows threaded.sources_in_bounds threaded.unique_sources live with
    ⟨old, outside⟩ | ⟨j, run, atRun, address, rfl⟩ | ⟨j, run, atRun, address, rfl⟩
  · have sink : (m.cutThread s rows).history.nodes[id]? = some (.sink c) := by
      simp only [cell?] at live
      split at live <;> simp_all
    exact ⟨id, c, old, wall, slice, by simp only [liveSuccessors, sink, List.mem_cons_self], Or.inr rfl⟩
  · obtain ⟨row, hm, source, cap, closed, left, right⟩ := run_wall_row threaded upper .left
      (List.mem_of_getElem? atRun) wall
    have rowLive := threaded.live row hm
    have mem : row.1 ∈ rows.map Prod.fst := List.mem_map.mpr ⟨row, hm, rfl⟩
    obtain ⟨_, _, other, hr⟩ := source_in_cutRuns s .right rows mem
    have node := m.history.applyThread_at_source s rows atRun other source hr (cell_lt_size rowLive)
      threaded.unique_sources
    refine ⟨row.1, row.2, rowLive, cap, ?_, ?_, Or.inl mem⟩
    · apply slice_in_old_of_cut .left (cutPoint_in_row threaded hm closed)
      simpa only [Trapezoid.OpenSlice, left, right] using slice
    · simp only [cutThread_history, liveSuccessors, address, node, List.mem_cons_self]
  · obtain ⟨row, hm, source, cap, closed, left, right⟩ := run_wall_row threaded upper .right
      (List.mem_of_getElem? atRun) wall
    have rowLive := threaded.live row hm
    have mem : row.1 ∈ rows.map Prod.fst := List.mem_map.mpr ⟨row, hm, rfl⟩
    obtain ⟨_, _, other, hl⟩ := source_in_cutRuns s .left rows mem
    have node := m.history.applyThread_at_source s rows other atRun hl source (cell_lt_size rowLive)
      threaded.unique_sources
    refine ⟨row.1, row.2, rowLive, cap, ?_, ?_, Or.inl mem⟩
    · apply slice_in_old_of_cut .right (cutPoint_in_row threaded hm closed)
      simpa only [Trapezoid.OpenSlice, left, right] using slice
    · simp [liveSuccessors, address, node]

omit [IsStrictOrderedRing K] in
private theorem survived_geometry (threaded : m.Threaded edges s rows) {id : CellId} {c d : Trapezoid K}
    (old : m.history.cell? id = some c) (new : (m.cutThread s rows).history.cell? id = some d) : c = d := by
  have bound := cell_lt_size old
  rcases m.history.applyThread_cell_cases s rows threaded.sources_in_bounds threaded.unique_sources new with
    ⟨before, _⟩ | ⟨j, _, _, addr, _⟩ | ⟨j, _, _, addr, _⟩
  · exact Option.some.inj (old.symm.trans before)
  · rw [addr] at bound
    exact (Nat.not_lt_of_ge (Nat.le_add_right _ _) bound).elim
  · rw [addr] at bound
    exact ((Nat.not_lt_of_ge ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) bound).elim

omit [IsStrictOrderedRing K] in
private theorem old_records (neighbors : m.NeighborsCorrect) (side : LinkSide) {a b : CellId}
    (edge : m.IsAboveNeighbor a b) : side.Records m.links a b := by
  have data := edge
  obtain ⟨c, d, lo, hi, _⟩ := data
  cases side with
  | above =>
    obtain ⟨row, atRow, _, _, _, _, _, above⟩ := neighbors a ⟨c, lo⟩
    simpa [LinkSide.Records, LinkSide.target, LinkSide.entries, atRow] using (above b).mpr edge
  | below =>
    obtain ⟨row, atRow, _, _, _, _, below, _⟩ := neighbors b ⟨d, hi⟩
    simpa [LinkSide.Records, LinkSide.target, LinkSide.entries, atRow] using (below a).mpr edge

private theorem cut_record_iff (threaded : m.Threaded edges s rows)
    (aligned : m.links.size = m.history.nodes.size) (side : LinkSide) (a b : CellId)
    (liveSource : ∃ c, (m.cutThread s rows).history.cell? (side.source a b) = some c) :
    side.Records (m.cutThread s rows).links a b ↔ (m.cutThread s rows).IsAboveNeighbor a b := by
  let n := m.cutThread s rows
  let old := threaded.prepared.neighbors
  constructor
  · intro stored
    have liveTarget := cutThread_record_target_live m s rows aligned threaded.live threaded.unique_sources
      old side a b liveSource stored
    have ha : ∃ c, n.history.cell? a = some c := by cases side <;> assumption
    have hb : ∃ c, n.history.cell? b = some c := by cases side <;> assumption
    have record := (cutThread_records_live m s rows aligned threaded.live threaded.unique_sources
      old side a b ha hb).mp stored
    rcases record with prev | ⟨⟨_, adj⟩, _⟩
    · obtain ⟨c, d, hc, hd, share⟩ := cutThread_old_record_sound m s rows aligned threaded.live
        threaded.unique_sources old side a b ha hb prev
      obtain ⟨e, he⟩ := ha
      obtain ⟨f, hf⟩ := hb
      have eq := survived_geometry threaded hc he
      subst e
      have eq := survived_geometry threaded hd hf
      subst f
      exact ⟨c, d, he, hf, share⟩
    · exact adj
  · rintro ⟨c, d, hc, hd, p, top, bottom, x, sliceC, sliceD⟩
    obtain ⟨l, lo, hl, lTop, lSlice, la, lKind⟩ := wall_ancestry threaded true hc top sliceC
    obtain ⟨u, hi, hu, uBottom, uSlice, ub, uKind⟩ := wall_ancestry threaded false hd bottom sliceD
    have prev : m.IsAboveNeighbor l u := ⟨lo, hi, hl, hu, p, lTop, uBottom, x, lSlice, uSlice⟩
    apply (cutThread_records_live m s rows aligned threaded.live threaded.unique_sources
      old side a b ⟨c, hc⟩ ⟨d, hd⟩).mpr
    have ne : a ≠ b := by
      intro eq
      subst b
      have same := Option.some.inj (hc.symm.trans hd)
      subst d
      obtain ⟨q, hq⟩ := threaded.cut_nonempty hc
      exact lt_asymm (show p.y < q.y by simpa [bottom] using hq.1)
        (show q.y < p.y by simpa [top] using hq.2.1)
    have adj : CutAdjacency n.history a b := ⟨ne, c, d, hc, hd, p, top, bottom, x, sliceC, sliceD⟩
    rcases lKind with touched | saved
    · obtain ⟨row, hm, he⟩ := List.mem_map.mp touched
      exact Or.inr ⟨adj, l, u, ⟨row, hm, Or.inr ⟨he, old_records old .above prev⟩⟩, la, ub⟩
    · rcases uKind with touched | other
      · obtain ⟨row, hm, he⟩ := List.mem_map.mp touched
        exact Or.inr ⟨adj, l, u, ⟨row, hm, Or.inl ⟨he, old_records old .below prev⟩⟩, la, ub⟩
      · subst l
        subst u
        exact Or.inl (old_records old side prev)

/-- The repair loop records exactly the geometric neighbors of every live
cell, without retired references or duplicates, with degree at most two
across either horizontal side. -/
theorem Threaded.cut_neighborsCorrect (threaded : m.Threaded edges s rows)
    (aligned : m.links.size = m.history.nodes.size) : (m.cutThread s rows).NeighborsCorrect := by
  let n := m.cutThread s rows
  intro id live
  obtain ⟨c, hc⟩ := live
  have fits : id < n.links.size := by rw [cutThread_aligned m s rows aligned]; exact cell_lt_size hc
  let row := n.links[id]'fits
  have atRow : n.links[id]? = some row := Array.getElem?_eq_getElem fits
  have below (i : CellId) : i ∈ row.below ↔ n.IsAboveNeighbor i id := by
    simpa [LinkSide.Records, LinkSide.entries, LinkSide.target, n, atRow] using
      cut_record_iff threaded aligned .below i id ⟨c, hc⟩
  have above (i : CellId) : i ∈ row.above ↔ n.IsAboveNeighbor id i := by
    simpa [LinkSide.Records, LinkSide.entries, LinkSide.target, n, atRow] using
      cut_record_iff threaded aligned .above id i ⟨c, hc⟩
  have noDupBelow : row.below.Nodup := by
    simpa [LinkSide.entries, n, atRow] using cutThread_nodup_live m s rows aligned threaded.live
      threaded.unique_sources threaded.prepared.neighbors .below id id ⟨c, hc⟩
  have noDupAbove : row.above.Nodup := by
    simpa [LinkSide.entries, n, atRow] using cutThread_nodup_live m s rows aligned threaded.live
      threaded.unique_sources threaded.prepared.neighbors .above id id ⟨c, hc⟩
  exact ⟨row, atRow, noDupBelow, noDupAbove,
    belowNeighbor_degree_le_two threaded.cut_realizes threaded.cut_bounds threaded.cut_unique
      threaded.heights id row.below noDupBelow (fun i hi => (below i).mp hi),
    aboveNeighbor_degree_le_two threaded.cut_realizes threaded.cut_bounds threaded.cut_unique
      threaded.heights id row.above noDupAbove (fun i hi => (above i).mp hi), below, above⟩

end Seidel.LinkedMap
