import Seidel.CoalescingCriterion
import Seidel.InsertionProgress
import Seidel.RunGeometry
import Seidel.ThreadHistory

namespace Seidel.LinkedMap

open TrapezoidMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A completed traversal starting at the lower endpoint, with the prepared
map and admissible input used to obtain it. -/
structure Threaded (m : LinkedMap K) (edges : List (Segment K)) (s : Segment K)
    (rows : List (CellId × Trapezoid K)) : Prop where
  prepared : m.PreparedGeometry edges s
  locates : m.history.Locates
  oldNonCrossing : NonCrossingPrefix edges
  disjoint : ∀ t ∈ edges, s.NonCrossing t
  heights : DistinctVertexHeights (s :: edges)
  seed : ∃ (id : CellId) (c : Trapezoid K) (a : K), m.history.cell? id = some c ∧
    c.bottom = some s.lower ∧ s.StrictHeight a ∧ c.Interior (s.pointAt a) ∧
    m.findThreadFrom s id = some rows

variable {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
  {rows : List (CellId × Trapezoid K)}

omit [IsStrictOrderedRing K] in
theorem Threaded.live (threaded : m.Threaded edges s rows) :
    ∀ row ∈ rows, m.history.cell? row.1 = some row.2 := by
  obtain ⟨_, _, _, _, _, _, _, trace⟩ := threaded.seed
  exact (findThreadFrom_spec.mp trace).1.all_live

omit [IsStrictOrderedRing K] in
theorem Threaded.sources_in_bounds (threaded : m.Threaded edges s rows) :
    ∀ id ∈ rows.map Prod.fst, id < m.history.nodes.size := by
  intro id mem
  obtain ⟨row, present, rfl⟩ := List.mem_map.mp mem
  exact cell_lt_size (threaded.live row present)

omit [IsStrictOrderedRing K] in
theorem Threaded.unique_sources (threaded : m.Threaded edges s rows) : (rows.map Prod.fst).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, trace⟩ := threaded.seed
  exact (findThreadFrom_spec.mp trace).1.nodup_sources threaded.prepared.neighbors
    (fun _ _ hc => threaded.prepared.realizes.nonempty hc)

theorem Threaded.row_geometry (threaded : m.Threaded edges s rows) :
    ∀ row ∈ rows, ∃ b p, row.2.bottom = some b ∧ row.2.top = some p ∧
      s.lower.y ≤ b.y ∧ b.y < p.y ∧ p.y ≤ s.upper.y ∧
      ∀ y, b.y < y → y < p.y → row.2.Interior (s.pointAt y) := by
  obtain ⟨_, c, _, hc, _, ha, inside, trace⟩ := threaded.seed
  exact findThreadFrom_rows_of_geometry threaded.prepared threaded.disjoint threaded.heights ha ⟨c, hc, inside⟩ trace

theorem Threaded.finite_rows (threaded : m.Threaded edges s rows) :
    ∀ row ∈ rows, ∃ b p, row.2.bottom = some b ∧ row.2.top = some p ∧ b.y < p.y := by
  intro row member
  obtain ⟨b, p, hb, hp, _, lt, _, _⟩ := threaded.row_geometry row member
  exact ⟨b, p, hb, hp, lt⟩

omit [IsStrictOrderedRing K] in
private theorem after_boundary {q : Point K} (h : OnMapBoundary (s :: edges) q) :
    s.OnSegment q ∨ BeforeCutBoundary edges s q := by
  rcases (onMapBoundary_iff_vertices (s :: edges) q).mp h with ⟨t, ht, hit⟩ | ⟨p, origin, wall⟩
  · rcases List.mem_cons.mp ht with rfl | old
    · exact Or.inl hit
    · exact Or.inr (Or.inl ⟨t, old, hit⟩)
  · exact Or.inr (Or.inr ⟨p, origin, ((onExtension_cons_iff edges s p q).mp wall).1⟩)

omit [IsStrictOrderedRing K] in
theorem openSlice_of_cutHalf {c : Trapezoid K} (side : CutSide) {y x : K}
    (cut : c.OpenSlice y (s.xAt y)) (half : (cutHalf s side c).OpenSlice y x) : c.OpenSlice y x := by
  cases side with
  | left =>
    refine ⟨half.1, ?_⟩
    cases hr : c.right with
    | none => trivial
    | some t => exact (show x < s.xAt y from half.2).trans (by simpa [hr] using cut.2)
  | right =>
    refine ⟨?_, half.2⟩
    cases hl : c.left with
    | none => trivial
    | some t => exact (show t.xAt y < s.xAt y by simpa [hl] using cut.1).trans (show s.xAt y < x from half.1)

/-- A point in the open slice of an erased seam lies beyond the inserted
edge as seen from the old wall origin. It is off the new boundary. -/
theorem Threaded.erased_seam (threaded : m.Threaded edges s rows) {side : CutSide}
    {lo hi : CellId × Trapezoid K} (loIn : lo ∈ rows) (hiIn : hi ∈ rows) {p q : Point K}
    (top : lo.2.top = some p) (bottom : hi.2.bottom = some p) (level : q.y = p.y)
    (sameLeft : (cutHalf s side lo.2).left = (cutHalf s side hi.2).left)
    (sameRight : (cutHalf s side lo.2).right = (cutHalf s side hi.2).right)
    (inside : (cutHalf s side lo.2).OpenSlice q.y q.x) :
    BeforeCutBoundary edges s q ∧ ¬ OnMapBoundary (s :: edges) q := by
  obtain ⟨lb, cap, hLb, hCap, low, beforeP, _, acrossLo⟩ := threaded.row_geometry lo loIn
  obtain ⟨base, ht, hBase, hHt, _, pastP, high, acrossHi⟩ := threaded.row_geometry hi hiIn
  have capEq := Option.some.inj (hCap.symm.trans top)
  have baseEq := Option.some.inj (hBase.symm.trans bottom)
  subst cap
  subst base
  have pHeight : s.StrictHeight p.y := ⟨low.trans_lt beforeP, pastP.trans_le high⟩
  obtain ⟨a, ha, ap⟩ := exists_between beforeP
  obtain ⟨b, pb, hb⟩ := exists_between pastP
  have loLive := threaded.live lo loIn
  have hiLive := threaded.live hi hiIn
  have loSlice := threaded.prepared.open_slice_closed threaded.disjoint
    ⟨low.trans_lt ha, ap.trans pHeight.2⟩ (acrossLo a ha ap) loLive pHeight
    ⟨by simpa [hLb] using beforeP.le, by simp [top]⟩
  have hiSlice := threaded.prepared.open_slice_closed threaded.disjoint
    ⟨pHeight.1.trans pb, hb.trans_le high⟩ (acrossHi b pb hb) hiLive pHeight
    ⟨by simp [bottom], by simpa [hHt] using pastP.le⟩
  have merged := threaded.prepared.coalescing_iff threaded.oldNonCrossing threaded.disjoint threaded.heights
    loLive hiLive top bottom pHeight loSlice hiSlice
  have loAt : (cutHalf s side lo.2).OpenSlice p.y q.x := by simpa only [level] using inside
  have hiAt : (cutHalf s side hi.2).OpenSlice p.y q.x := by
    simpa only [Trapezoid.OpenSlice, sameLeft, sameRight] using loAt
  have oldLo := openSlice_of_cutHalf side loSlice loAt
  have oldHi := openSlice_of_cutHalf side hiSlice hiAt
  have cutOrder : q.x ≠ s.xAt p.y ∧ StrictlyBetween p.x q.x (s.xAt p.y) := by
    cases side with
    | left =>
      have left : q.x < s.xAt p.y := loAt.2
      exact ⟨left.ne, Or.inr ⟨left, merged.2.mp sameLeft⟩⟩
    | right =>
      have right : s.xAt p.y < q.x := loAt.1
      exact ⟨right.ne', Or.inl ⟨merged.1.mp sameRight, right⟩⟩
  have closed : lo.2.BetweenWallsClosed q.y :=
    ⟨by simpa [hLb, level] using beforeP.le, by simp [top, level]⟩
  have weak := Trapezoid.weakInterior_of_slice closed (by simpa only [level] using oldLo)
  refine ⟨threaded.prepared.realizes.facetOn loLive ((lo.2.onFacet_iff q).mpr ⟨weak, ?_⟩), ?_⟩
  · exact fun h => (lt_irrefl p.y) (by simpa [top, level] using h.2.1)
  intro newBoundary
  rcases (onMapBoundary_iff_vertices (s :: edges) q).mp newBoundary with ⟨t, ht, hit⟩ | ⟨v, hv, wall⟩
  · rcases List.mem_cons.mp ht with rfl | member
    · exact cutOrder.1 (by simpa only [level] using hit.2.2)
    · have span : t.SpansHeight p.y := by simpa only [Segment.SpansHeight, level] using And.intro hit.1 hit.2.1
      have x : q.x = t.xAt p.y := by simpa only [level] using hit.2.2
      by_cases fromBelow : t.lower.y < p.y
      · exact threaded.prepared.clear_top_slice loLive top member fromBelow span.2 (x ▸ oldLo)
      · have same := le_antisymm span.1 (le_of_not_gt fromBelow)
        exact threaded.prepared.clear_bottom_slice hiLive bottom member span.1
          (same ▸ t.lower_lt_upper) (x ▸ oldHi)
  · have pVertex := (threaded.prepared.bounds loLive).wall p (Or.inr top)
    have eq := threaded.heights v p hv pVertex (wall.1.symm.trans level)
    subst v
    exact ((onExtension_cons_iff edges s p q).mp wall).2 ⟨⟨pHeight.1.le, pHeight.2.le⟩, cutOrder.2⟩

private theorem Threaded.run_off (threaded : m.Threaded edges s rows) (side : CutSide)
    {run : CutRun K} (member : run ∈ cutRuns s side rows) {q : Point K} (inside : run.cell.Interior q) :
    ¬ OnMapBoundary (s :: edges) q := by
  obtain ⟨block, formed, sub⟩ := (cutRuns_partition s side rows).member member
  rcases formed.interior_cases (fun row mem => threaded.finite_rows row (sub mem)) inside with
    ⟨row, mem, hHalf⟩ | ⟨lo, hLo, hi, hHi, p, top, bottom, left, right, level, slice⟩
  · have rowIn := sub mem
    obtain ⟨b, p, hb, hp, low, _, high, across⟩ := threaded.row_geometry row rowIn
    have allSlice (y : K) (lower : row.2.bottom.elim True (fun v => v.y < y))
        (upper : row.2.top.elim True (fun v => y < v.y)) : row.2.OpenSlice y (s.xAt y) :=
      (across y (by simpa [hb] using lower) (by simpa [hp] using upper)).2.2
    have within (h : row.2.Interior q) : s.lower.y ≤ q.y ∧ q.y ≤ s.upper.y :=
      ⟨low.trans (show b.y < q.y by simpa [hb] using h.1).le,
        (show q.y < p.y by simpa [hp] using h.2.1).le.trans high⟩
    have old := (row.2.interior_cut_covers s q allSlice within).mp (by
      cases side with
      | left => exact Or.inl hHalf
      | right => exact Or.inr hHalf)
    intro boundary
    exact (after_boundary boundary).elim old.2 (threaded.prepared.realizes.interiorOff (threaded.live row rowIn) old.1)
  · exact (threaded.erased_seam (sub hLo) (sub hHi) top bottom level left right slice).2

/-- The newly installed cells and cells surviving the cut have interiors
entirely in the complement of the new clipped-wall boundary. -/
theorem Threaded.cut_interior_off (threaded : m.Threaded edges s rows)
    {id : CellId} {c : Trapezoid K} (live : (m.cutThread s rows).history.cell? id = some c)
    {q : Point K} (inside : c.Interior q) : ¬ OnMapBoundary (s :: edges) q := by
  rcases m.history.applyThread_cell_cases s rows threaded.sources_in_bounds threaded.unique_sources live with
      ⟨saved, unvisited⟩ | ⟨j, run, atIndex, _, rfl⟩ | ⟨j, run, atIndex, _, rfl⟩
  · obtain ⟨_, _, _, seedLive, seedBottom, ha, seed, trace⟩ := threaded.seed
    have offSegment := findThreadFrom_avoids_unvisited threaded.prepared threaded.locates threaded.disjoint
      threaded.heights seedLive seedBottom ha seed trace saved unvisited inside
    intro boundary
    exact (after_boundary boundary).elim offSegment (threaded.prepared.realizes.interiorOff saved inside)
  · exact threaded.run_off .left (List.mem_of_getElem? atIndex) inside
  · exact threaded.run_off .right (List.mem_of_getElem? atIndex) inside

omit [IsStrictOrderedRing K] in
private theorem Threaded.contains_run (threaded : m.Threaded edges s rows) (side : CutSide)
    {run : CutRun K} (member : run ∈ cutRuns s side rows) {q : Point K} (inside : run.cell.Interior q) :
    ∃ id, (m.cutThread s rows).history.Contains id q := by
  obtain ⟨j, hRun⟩ := List.mem_iff_getElem?.mp member
  cases side with
  | left =>
    have sink := m.history.applyThread_left_run s rows hRun threaded.sources_in_bounds
    exact ⟨m.history.nodes.size + j, run.cell, by simp only [cutThread_history, cell?, sink], inside⟩
  | right =>
    have sink := m.history.applyThread_right_run s rows hRun threaded.sources_in_bounds
    exact ⟨m.history.nodes.size + (cutRuns s .left rows).length + j, run.cell,
      by simp only [cutThread_history, cell?, sink], inside⟩

private theorem Threaded.cover_half (threaded : m.Threaded edges s rows) (side : CutSide)
    {row : CellId × Trapezoid K} (member : row ∈ rows) {q : Point K} (inside : (cutHalf s side row.2).Interior q) :
    ∃ id, (m.cutThread s rows).history.Contains id q := by
  have source : row.1 ∈ rows.map Prod.fst := List.mem_map.mpr ⟨row, member, rfl⟩
  obtain ⟨_, run, atIndex, sourceInRun⟩ := source_in_cutRuns s side rows source
  have inRuns := List.mem_of_getElem? atIndex
  obtain ⟨block, formed, sub⟩ := (cutRuns_partition s side rows).member inRuns
  rw [formed.sources] at sourceInRun
  obtain ⟨r, inBlock, key⟩ := List.mem_map.mp (List.mem_reverse.mp sourceInRun)
  have rLive := threaded.live r (sub inBlock)
  rw [key] at rLive
  have eq := Prod.ext key (Option.some.inj (rLive.symm.trans (threaded.live row member)))
  subst r
  exact threaded.contains_run side inRuns (formed.interior_of_half
    (fun r mem => threaded.finite_rows r (sub mem)) inBlock inside)

private theorem Threaded.cover_at_join (threaded : m.Threaded edges s rows) (side : CutSide)
    {i : Nat} {lo hi : CellId × Trapezoid K} (atLo : rows[i]? = some lo) (atHi : rows[i + 1]? = some hi)
    {p q : Point K} (top : lo.2.top = some p) (bottom : hi.2.bottom = some p) (level : q.y = p.y)
    (left : (cutHalf s side lo.2).left = (cutHalf s side hi.2).left)
    (right : (cutHalf s side lo.2).right = (cutHalf s side hi.2).right)
    (slice : (cutHalf s side lo.2).OpenSlice p.y q.x) :
    ∃ id, (m.cutThread s rows).history.Contains id q := by
  have close : (cutHalf s side lo.2).top = (cutHalf s side hi.2).bottom := by
    cases side <;> exact top.trans bottom.symm
  obtain ⟨run, block, member, formed, sub, a, b⟩ := (cutRuns_partition s side rows).joined_pair
    atLo atHi ⟨close, left, right⟩
  exact threaded.contains_run side member (formed.interior_on_join
    (fun r mem => threaded.finite_rows r (sub mem)) a b top bottom level (by simpa only [level] using slice))

private theorem Threaded.cover_removed_wall (threaded : m.Threaded edges s rows) {p q : Point K}
    (pVertex : IsVertex (s :: edges) p) (oldWall : OnExtension edges p q)
    (off : ¬ OnMapBoundary (s :: edges) q) : ∃ id, (m.cutThread s rows).history.Contains id q := by
  have clipped : s.SpansHeight p.y ∧ StrictlyBetween p.x q.x (s.xAt p.y) := by
    by_contra clear
    have still := (onExtension_cons_iff edges s p q).mpr ⟨oldWall, clear⟩
    exact off ((onMapBoundary_iff_vertices (s :: edges) q).mpr (Or.inr ⟨p, pVertex, still⟩))
  have neLower : p ≠ s.lower := by
    intro eq
    subst p
    simpa [StrictlyBetween] using clipped.2
  have neUpper : p ≠ s.upper := by
    intro eq
    subst p
    simpa [StrictlyBetween] using clipped.2
  have old := ((isVertex_cons edges s p).mp pVertex).resolve_left neLower |>.resolve_left neUpper
  have strict : s.StrictHeight p.y :=
    ⟨lt_of_le_of_ne clipped.1.1 (fun eq => neLower
      (threaded.heights p s.lower pVertex ⟨s, by simp, Or.inl rfl⟩ eq.symm)),
      lt_of_le_of_ne clipped.1.2 (fun eq => neUpper
      (threaded.heights p s.upper pVertex ⟨s, by simp, Or.inr rfl⟩ eq))⟩
  have atIntercept : OnExtension edges p (s.pointAt p.y) := by
    refine ⟨rfl, ?_⟩
    rintro ⟨t, mem, spans, before⟩
    exact oldWall.2 ⟨t, mem, spans, clipped.2.before before⟩
  obtain ⟨_, c, _, live, bottom, ha, seed, trace⟩ := threaded.seed
  obtain ⟨lo, loIn, top, _⟩ := (findThreadFrom_crossesExtension_iff threaded.prepared threaded.disjoint
    threaded.heights live bottom ha seed trace p).mpr ⟨old, strict, atIntercept⟩
  obtain ⟨i, atLo⟩ := List.mem_iff_getElem?.mp loIn
  have path := (findThreadFrom_spec.mp trace).1
  obtain ⟨hi, atHi, botHi, hiSlice⟩ := path.next_row threaded.prepared.neighbors atLo top strict.2
  have hiIn := List.mem_of_getElem? atHi
  obtain ⟨low, w, lowWall, topWall, rangeLo, beforeP, _, alongLo⟩ := threaded.row_geometry lo loIn
  have wEq := Option.some.inj (topWall.symm.trans top)
  subst w
  have oldHeight : lo.2.BetweenWallsClosed p.y := ⟨by simpa [lowWall] using beforeP.le, by simp [top]⟩
  obtain ⟨y, loY, yP⟩ := exists_between beforeP
  have cLo := threaded.live lo loIn
  have cHi := threaded.live hi hiIn
  have loSlice := threaded.prepared.open_slice_closed threaded.disjoint
    ⟨rangeLo.trans_lt loY, yP.trans strict.2⟩ (alongLo y loY yP) cLo strict oldHeight
  have matchSides := threaded.prepared.coalescing_iff threaded.oldNonCrossing threaded.disjoint
    threaded.heights cLo cHi top botHi strict loSlice hiSlice
  have skipSegment {t : Segment K} (mem : t ∈ edges) (span : t.SpansHeight p.y) :
      q.x ≠ t.xAt p.y := by
    intro eq
    have atQ : t.OnSegment q := by
      unfold Segment.OnSegment
      rw [oldWall.1]
      exact ⟨span.1, span.2, eq⟩
    exact off (Or.inl ⟨t, List.mem_cons_of_mem s mem, atQ⟩)
  rcases clipped.2 with ⟨pCut, cutQ⟩ | ⟨qCut, cutP⟩
  · have inside : (cutHalf s .right lo.2).OpenSlice p.y q.x := by
      refine ⟨cutQ, ?_⟩
      change lo.2.right.elim True (fun t => q.x < t.xAt p.y)
      cases support : lo.2.right with
      | none => trivial
      | some t =>
        obtain ⟨mem, spans⟩ := (threaded.prepared.bounds cLo).side t (Or.inr support)
        have active := spans p.y oldHeight
        have afterCut : s.xAt p.y < t.xAt p.y := by simpa [support] using loSlice.2
        change q.x < t.xAt p.y
        by_contra! past
        rcases eq_or_lt_of_le past with eq | lt
        · exact skipSegment mem active eq.symm
        · exact oldWall.2 ⟨t, mem, active, Or.inl ⟨pCut.trans afterCut, lt⟩⟩
    exact threaded.cover_at_join .right atLo atHi top botHi oldWall.1 rfl (matchSides.1.mpr pCut) inside
  · have inside : (cutHalf s .left lo.2).OpenSlice p.y q.x := by
      refine ⟨?_, qCut⟩
      change lo.2.left.elim True (fun t => t.xAt p.y < q.x)
      cases support : lo.2.left with
      | none => trivial
      | some t =>
        obtain ⟨mem, spans⟩ := (threaded.prepared.bounds cLo).side t (Or.inl support)
        have active := spans p.y oldHeight
        have beforeCut : t.xAt p.y < s.xAt p.y := by simpa [support] using loSlice.1
        change t.xAt p.y < q.x
        by_contra! past
        rcases eq_or_lt_of_le past with eq | lt
        · exact skipSegment mem active eq
        · exact oldWall.2 ⟨t, mem, active, Or.inr ⟨lt, beforeCut.trans cutP⟩⟩
    exact threaded.cover_at_join .left atLo atHi top botHi oldWall.1 (matchSides.2.mpr cutP) rfl inside

/-- The cut covers every point off the new boundary, including points on
the portions of old walls that it erases. -/
theorem Threaded.cut_covers (threaded : m.Threaded edges s rows) {q : Point K}
    (off : ¬ OnMapBoundary (s :: edges) q) : ∃ id, (m.cutThread s rows).history.Contains id q := by
  by_cases before : BeforeCutBoundary edges s q
  · rcases before with ⟨t, ht, onOld⟩ | ⟨p, vertex, wall⟩
    · exact (off (Or.inl ⟨t, List.mem_cons_of_mem s ht, onOld⟩)).elim
    · exact threaded.cover_removed_wall vertex wall off
  · obtain ⟨id, c, live, inside⟩ := threaded.prepared.realizes.covers q before
    by_cases inThread : id ∈ rows.map Prod.fst
    · obtain ⟨row, member, rfl⟩ := List.mem_map.mp inThread
      have eq := Option.some.inj (live.symm.trans (threaded.live row member))
      subst c
      obtain ⟨b, p, hb, hp, lo, _, hi, across⟩ := threaded.row_geometry row member
      have allSlice (y : K) (lower : row.2.bottom.elim True (fun v => v.y < y))
          (upper : row.2.top.elim True (fun v => y < v.y)) : row.2.OpenSlice y (s.xAt y) :=
        (across y (by simpa [hb] using lower) (by simpa [hp] using upper)).2.2
      have height (h : row.2.Interior q) : s.lower.y ≤ q.y ∧ q.y ≤ s.upper.y :=
        ⟨lo.trans (show b.y < q.y by simpa [hb] using h.1).le,
          (show q.y < p.y by simpa [hp] using h.2.1).le.trans hi⟩
      have noHit : ¬ s.OnSegment q := fun hit => off (Or.inl ⟨s, by simp, hit⟩)
      rcases (row.2.interior_cut_covers s q allSlice height).mpr ⟨inside, noHit⟩ with left | right
      · exact threaded.cover_half .left member left
      · exact threaded.cover_half .right member right
    · have stays := m.history.applyThread_other_node s rows (cell_lt_size live) inThread
      exact ⟨id, c, by simpa only [cutThread_history, cell?, stays] using live, inside⟩

end Seidel.LinkedMap
