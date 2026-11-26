import Seidel.FirstInsertion
import Seidel.Neighbors
import Seidel.Walls

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K]

/-- The new segment `t` starts to the right of `s` in its open height range and
crosses the upper wall of `s`. Over their common heights their abscissae are ordered. -/
structure CrossesUpperRight (s t : Segment K) : Prop where
  bottom : s.lower.y < t.lower.y
  crosses : t.lower.y < s.upper.y
  top : s.upper.y < t.upper.y
  right : ∀ y, t.lower.y ≤ y → y ≤ s.upper.y → s.xAt y < t.xAt y

/-- The two outer walls span the plane. The wall from `t.lower` stops at `s` on
the left, and the wall from `s.upper` stops at `t` on the right. -/
def OffCrossingBoundary (s t : Segment K) (q : Point K) : Prop :=
  q.y ≠ s.lower.y ∧ q.y ≠ t.upper.y ∧
    (q.y = t.lower.y → q.x < s.xAt q.y) ∧
    (q.y = s.upper.y → t.xAt q.y < q.x) ∧
    ¬ s.OnSegment q ∧ ¬ t.OnSegment q

theorem offCrossingBoundary_iff [IsStrictOrderedRing K] {s t : Segment K}
    (h : CrossesUpperRight s t) (q : Point K) :
    OffCrossingBoundary s t q ↔ ¬ OnMapBoundary [s, t] q := by
  have belowNew : ¬ t.lower.y ≤ s.lower.y := not_le.mpr h.bottom
  have aboveOld : ¬ t.upper.y ≤ s.upper.y := not_le.mpr h.top
  have lowerIntercept : s.xAt t.lower.y < t.lower.x := by
    simpa using h.right t.lower.y le_rfl h.crosses.le
  have upperIntercept : s.upper.x < t.xAt s.upper.y := by
    simpa using h.right s.upper.y h.crosses.le le_rfl
  have outerBottom : OnExtension [s, t] s.lower q ↔ q.y = s.lower.y := by
    simp [OnExtension, Segment.SpansHeight, StrictlyBetween, belowNew]
  have outerTop : OnExtension [s, t] t.upper q ↔ q.y = t.upper.y := by
    simp [OnExtension, Segment.SpansHeight, StrictlyBetween, aboveOld]
  have innerBottom : OnExtension [s, t] t.lower q ↔
      q.y = t.lower.y ∧ s.xAt t.lower.y ≤ q.x := by
    simp [OnExtension, Segment.SpansHeight, StrictlyBetween, h.bottom.le, h.crosses.le,
      lowerIntercept, not_lt_of_gt lowerIntercept, not_lt]
  have innerTop : OnExtension [s, t] s.upper q ↔
      q.y = s.upper.y ∧ q.x ≤ t.xAt s.upper.y := by
    simp [OnExtension, Segment.SpansHeight, StrictlyBetween, h.crosses.le, h.top.le,
      upperIntercept, not_lt_of_gt upperIntercept, not_lt]
  simp [OnMapBoundary, outerBottom, outerTop, innerBottom, innerTop, OffCrossingBoundary]
  grind

namespace TrapezoidMap

section Graph

variable {R : Type} [LT R] [DecidableEq R]

private def crossingLower (s t : Segment R) : Trapezoid R :=
  { bottom := some t.lower, top := some s.upper, left := some s }

private def crossingUpper (s t : Segment R) : Trapezoid R :=
  { bottom := some s.upper, top := some t.upper }

private def upperAcrossHistory (s t : Segment R) : TrapezoidMap R :=
  (insertFirst s).split 2 (.y t.upper.y) (crossingUpper s t)
    { bottom := some t.upper }

private def prepareAcross (s t : Segment R) : TrapezoidMap R :=
  (upperAcrossHistory s t).split 6 (.y t.lower.y)
    { bottom := some s.lower, top := some t.lower, left := some s } (crossingLower s t)

omit [DecidableEq R] in
private theorem upperAcrossHistory_nodes (s t : Segment R) :
    (upperAcrossHistory s t).nodes = #[.y s.upper.y 1 2, .y s.lower.y 3 4, .y t.upper.y 7 8,
      .sink { top := some s.lower }, .x s 5 6,
      .sink { bottom := some s.lower, top := some s.upper, right := some s },
      .sink { bottom := some s.lower, top := some s.upper, left := some s },
      .sink (crossingUpper s t), .sink { bottom := some t.upper }] := by
  simp only [upperAcrossHistory, split, insertFirst_nodes]
  rfl

omit [DecidableEq R] in
private theorem prepareAcross_nodes (s t : Segment R) :
    (prepareAcross s t).nodes = #[.y s.upper.y 1 2, .y s.lower.y 3 4, .y t.upper.y 7 8,
      .sink { top := some s.lower }, .x s 5 6,
      .sink { bottom := some s.lower, top := some s.upper, right := some s }, .y t.lower.y 9 10,
      .sink (crossingUpper s t), .sink { bottom := some t.upper },
      .sink { bottom := some s.lower, top := some t.lower, left := some s },
      .sink (crossingLower s t)] := by
  simp only [prepareAcross, split, upperAcrossHistory_nodes]
  rfl

/-- Insert along the two-cell thread of the upper-right crossing case. -/
def insertAcross (s t : Segment R) : TrapezoidMap R :=
  (prepareAcross s t).applyThread t [(10, crossingLower s t), (7, crossingUpper s t)]

private theorem insertAcross_nodes (s t : Segment R) :
    (insertAcross s t).nodes = #[.y s.upper.y 1 2, .y s.lower.y 3 4, .y t.upper.y 7 8,
      .sink { top := some s.lower }, .x s 5 6,
      .sink { bottom := some s.lower, top := some s.upper, right := some s },
      .y t.lower.y 9 10, .x t 12 13,
      .sink { bottom := some t.upper },
      .sink { bottom := some s.lower, top := some t.lower, left := some s }, .x t 11 13,
      .sink { bottom := some t.lower, top := some s.upper, left := some s, right := some t },
      .sink { bottom := some s.upper, top := some t.upper, right := some t },
      .sink { bottom := some t.lower, top := some t.upper, left := some t }] := by
  simp only [insertAcross]
  rw [applyThread_two_merge_right]
  · rw [prepareAcross_nodes]
    rfl
  · rfl
  · simp [crossingLower, crossingUpper]
  · rfl

end Graph

private def upperAcrossLinked (s t : Segment K) : LinkedMap K :=
  ⟨upperAcrossHistory s t, #[{}, {}, {}, { above := [5, 6] }, {}, { below := [3], above := [7] },
    { below := [3], above := [7] }, { below := [5, 6], above := [8] }, { below := [7] }]⟩

private def prepareAcrossLinked (s t : Segment K) : LinkedMap K :=
  ⟨prepareAcross s t, #[{}, {}, {}, { above := [5, 9] }, {}, { below := [3], above := [7] }, {},
    { below := [5, 10], above := [8] }, { below := [7] }, { below := [3], above := [10] },
    { below := [9], above := [7] }]⟩

private def prepareAcrossByOpening (s t : Segment K) : Option (LinkedMap K) := do
  let upperStage ← (LinkedMap.insertFirst s).openWall 2 t.upper
  upperStage.openWall 6 t.lower

omit [Field K] in
private theorem openUpperAcross_eq (s t : Segment K) :
    (LinkedMap.insertFirst s).openWall 2 t.upper = some (upperAcrossLinked s t) := by
  simp [LinkedMap.openWall, LinkedMap.insertFirst, cell?, insertFirst_nodes, Option.bind,
    upperAcrossLinked, upperAcrossHistory, crossingUpper]
  rfl

omit [Field K] in
private theorem openLowerAcross_eq (s t : Segment K) :
    (upperAcrossLinked s t).openWall 6 t.lower = some (prepareAcrossLinked s t) := by
  simp [LinkedMap.openWall, upperAcrossLinked, cell?, upperAcrossHistory_nodes, Option.bind,
    prepareAcrossLinked, prepareAcross, crossingLower]
  exact ⟨rfl, rfl⟩

omit [Field K] in
private theorem prepareAcrossByOpening_eq (s t : Segment K) :
    prepareAcrossByOpening s t = some (prepareAcrossLinked s t) := by
  change ((LinkedMap.insertFirst s).openWall 2 t.upper).bind
    (fun upperStage => upperStage.openWall 6 t.lower) = _
  rw [openUpperAcross_eq, Option.bind_some, openLowerAcross_eq]

/-- Run the crossing instance by following the upper neighbor link after the
endpoint splits. The two visited cells then go through the reusable cut. -/
def insertAcrossWithLinks (s t : Segment K) : Option (LinkedMap K) := do
  let prepared ← prepareAcrossByOpening s t
  let thread ← prepared.findThreadFrom t 10
  some (prepared.cutThread t thread)

def insertAcrossByNeighbors (s t : Segment K) : Option (TrapezoidMap K) :=
  (insertAcrossWithLinks s t).map LinkedMap.history

theorem insertAcrossByNeighbors_eq {s t : Segment K} (h : CrossesUpperRight s t) :
    insertAcrossByNeighbors s t = some (insertAcross s t) := by
  have trace : (prepareAcrossLinked s t).findThreadFrom t 10 =
      some [(10, crossingLower s t), (7, crossingUpper s t)] := by
    apply LinkedMap.findThreadFrom_of_path
    · apply LinkedMap.ThreadPath.step (top := s.upper) (next := 7)
      · simp [prepareAcrossLinked, cell?, prepareAcross_nodes]
      · rfl
      · exact h.top
      · simp [LinkedMap.nextAbove, prepareAcrossLinked, cell?, prepareAcross_nodes, Option.bind,
          crossingUpper, Trapezoid.OpenSlice]
      · exact LinkedMap.ThreadPath.last (top := t.upper)
          (by simp [prepareAcrossLinked, cell?, prepareAcross_nodes]) rfl rfl
    · simp [prepareAcrossLinked, prepareAcross_nodes]
  change ((prepareAcrossByOpening s t).bind (fun prepared =>
    (prepared.findThreadFrom t 10).bind (some ∘ prepared.cutThread t))).map LinkedMap.history = _
  rw [prepareAcrossByOpening_eq, Option.bind_some, trace, Option.bind_some]
  rfl

/-- The seven live cells described by their strict geometric bounds. -/
theorem insertAcross_contains_iff (s t : Segment K) (q : Point K) (id : CellId) :
    (insertAcross s t).Contains id q ↔
      (id = 3 ∧ q.y < s.lower.y) ∨
      (id = 5 ∧ s.lower.y < q.y ∧ q.y < s.upper.y ∧ q.x < s.xAt q.y) ∨
      (id = 8 ∧ t.upper.y < q.y) ∨
      (id = 9 ∧ s.lower.y < q.y ∧ q.y < t.lower.y ∧ s.xAt q.y < q.x) ∨
      (id = 12 ∧ s.upper.y < q.y ∧ q.y < t.upper.y ∧ q.x < t.xAt q.y) ∨
      (id = 13 ∧ t.lower.y < q.y ∧ q.y < t.upper.y ∧ t.xAt q.y < q.x) ∨
      (id = 11 ∧ t.lower.y < q.y ∧ q.y < s.upper.y ∧ s.xAt q.y < q.x ∧ q.x < t.xAt q.y) := by
  match id with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
    simp [Contains, cell?, insertAcross_nodes, Trapezoid.Interior, Trapezoid.OpenSlice]
  | n + 14 =>
    have size : (insertAcross s t).nodes.size ≤ n + 14 := by simp [insertAcross_nodes]
    have past (j : Nat) (hj : j < 14) : n + 14 ≠ j :=
      ne_of_gt (hj.trans_le (Nat.le_add_left 14 n))
    simp [Contains, cell?, Array.getElem?_eq_none size, past 3 (by decide), past 5 (by decide),
      past 8 (by decide), past 9 (by decide), past 11 (by decide), past 12 (by decide),
      past 13 (by decide)]

private def wallBranch (y wall : K) (below above : Option CellId) : Option CellId :=
  if y < wall then below else if wall < y then above else above

private def sideBranch (side : K) (left right : Option CellId) : Option CellId :=
  if 0 < side then left else if side < 0 then right else none

private theorem insertAcross_evaluate (s t : Segment K) (q : Point K) :
    (insertAcross s t).locateUp q =
      wallBranch q.y s.upper.y
        (wallBranch q.y s.lower.y (some 3)
          (sideBranch (s.orient q) (some 5)
            (wallBranch q.y t.lower.y (some 9) (sideBranch (t.orient q) (some 11) (some 13)))))
        (wallBranch q.y t.upper.y (sideBranch (t.orient q) (some 12) (some 13)) (some 8)) := by
  rw [show insertAcross s t = _ from congrArg TrapezoidMap.mk (insertAcross_nodes s t)]
  rfl

variable [IsStrictOrderedRing K]

/-- The history can still test an erased wall. The upper tie-break reaches the
shared sink even at its old height. -/
theorem insertAcross_locate_iff {s t : Segment K} (h : CrossesUpperRight s t)
    (q : Point K) (hq : ¬ OnMapBoundary [s, t] q) (id : CellId) :
    (insertAcross s t).locateUp q = some id ↔ (insertAcross s t).Contains id q := by
  have hBottom := h.bottom
  have hCrosses := h.crosses
  have hTop := h.top
  have hRight := h.right q.y
  rcases (offCrossingBoundary_iff h q).mpr hq with ⟨hqBottom, hqTop, hqLower, hqUpper, _, _⟩
  rw [insertAcross_contains_iff, insertAcross_evaluate]
  simp [wallBranch, sideBranch, s.orient_pos_iff, s.orient_neg_iff,
    t.orient_pos_iff, t.orient_neg_iff]
  split_ifs <;> simp_all [eq_comm] <;> grind

theorem insertAcross_correct {s t : Segment K} (h : CrossesUpperRight s t)
    (q : Point K) (hq : ¬ OnMapBoundary [s, t] q) :
    ∃! id : CellId, (insertAcross s t).Contains id q := by
  suffices ∃ id, (insertAcross s t).Contains id q by
    obtain ⟨id, hId⟩ := this
    refine ⟨id, hId, fun other hOther => ?_⟩
    exact Option.some.inj (((insertAcross_locate_iff h q hq other).mpr hOther).symm.trans
      ((insertAcross_locate_iff h q hq id).mpr hId))
  rcases (offCrossingBoundary_iff h q).mpr hq with ⟨hb, ht, hl, hu, hs, hnew⟩
  have hBottom := h.bottom
  have hCrosses := h.crosses
  have hTop := h.top
  have hRight := h.right q.y
  simp_rw [insertAcross_contains_iff]
  by_cases hBelow : q.y < s.lower.y
  · exact ⟨3, Or.inl ⟨rfl, hBelow⟩⟩
  by_cases hAbove : t.upper.y < q.y
  · exact ⟨8, by simp [hAbove]⟩
  by_cases hOldTop : q.y < s.upper.y
  · have hn := fun he : q.x = s.xAt q.y => hs ⟨le_of_not_gt hBelow, hOldTop.le, he⟩
    rcases lt_or_gt_of_ne hn with hLeft | hRightOld
    · exact ⟨5, by simp [lt_of_le_of_ne (le_of_not_gt hBelow) hb.symm, hOldTop, hLeft]⟩
    have aboveBottom : s.lower.y < q.y := lt_of_le_of_ne (le_of_not_gt hBelow) hb.symm
    by_cases hNewBottom : q.y < t.lower.y
    · exact ⟨9, by simp [aboveBottom, hNewBottom, hRightOld]⟩
    have aboveNew : t.lower.y < q.y := by grind
    have belowNew : q.y < t.upper.y := hOldTop.trans hTop
    have hx := fun he : q.x = t.xAt q.y => hnew ⟨aboveNew.le, belowNew.le, he⟩
    rcases lt_or_gt_of_ne hx with hLeftNew | hRightNew
    · exact ⟨11, by simp [aboveNew, hOldTop, hRightOld, hLeftNew]⟩
    · exact ⟨13, by simp [aboveNew, belowNew, hRightNew]⟩
  · have aboveNew : t.lower.y < q.y := hCrosses.trans_le (le_of_not_gt hOldTop)
    have belowNew : q.y < t.upper.y := lt_of_le_of_ne (le_of_not_gt hAbove) ht
    have hx := fun he : q.x = t.xAt q.y => hnew ⟨aboveNew.le, belowNew.le, he⟩
    rcases lt_or_gt_of_ne hx with hLeftNew | hRightNew
    · have aboveOld : s.upper.y < q.y := by grind
      exact ⟨12, by simp [aboveOld, belowNew, hLeftNew]⟩
    · exact ⟨13, by simp [aboveNew, belowNew, hRightNew]⟩

/-- The general entry point discovers the two endpoint cells in the upper-right
crossing instance and starts the thread at the upper child of the lower split. -/
theorem insert_crossing_eq {s t : Segment K} (h : CrossesUpperRight s t) :
    (LinkedMap.insertFirst s).insert t true true = insertAcrossWithLinks s t := by
  let up : Point K := ⟨t.upper.x - t.lower.x, t.upper.y - t.lower.y⟩
  let down : Point K := ⟨-up.x, -up.y⟩
  have right : s.xAt t.lower.y < t.lower.x := by
    simpa using h.right t.lower.y le_rfl h.crosses.le
  have side := (s.orient_neg_iff t.lower).mpr right
  have upper : (LinkedMap.insertFirst s).history.locateAlongFrom 0 t.upper down = some 2 := by
    change (insertFirst s).locateAlongFrom 0 t.upper down = _
    rw [show insertFirst s = _ from congrArg TrapezoidMap.mk (insertFirst_nodes s)]
    simp [locateAlongFrom, walk, Node.select, h.top, h.top.not_gt]
  have lower : (upperAcrossLinked s t).history.locateAlongFrom 0 t.lower up = some 6 := by
    change (upperAcrossHistory s t).locateAlongFrom 0 t.lower up = _
    rw [show upperAcrossHistory s t = _ from congrArg TrapezoidMap.mk (upperAcrossHistory_nodes s t)]
    simp [locateAlongFrom, walk, Node.select, h.crosses, h.bottom, h.bottom.not_gt, side, side.not_gt]
  have start : (upperAcrossLinked s t).history.nodes.size + 1 = 10 := by
    simp [upperAcrossLinked, upperAcrossHistory_nodes]
  simp only [up, down] at upper lower
  have some_bind {A B : Type} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl
  simp only [LinkedMap.insert, LinkedMap.insertFrom, ↓reduceIte, insertAcrossWithLinks,
    LinkedMap.prepareUpper, LinkedMap.prepareLower, Segment.direction,
    prepareAcrossByOpening_eq, upper, some_bind, openUpperAcross_eq, lower,
    openLowerAcross_eq, start]

end TrapezoidMap
end Seidel
