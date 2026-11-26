import Seidel.History

namespace Seidel
namespace TrapezoidMap

section Graph

variable {K : Type} [LT K]

/-- Insert into the empty map by opening the two endpoint walls, then cutting the middle cell. -/
def insertFirst (s : Segment K) : TrapezoidMap K :=
  let belowUpper : Trapezoid K := { top := some s.upper }
  let middle := { belowUpper with bottom := some s.lower }
  let upperSplit := empty.split 0 (.y s.upper.y) belowUpper { bottom := some s.upper }
  let lowerSplit := upperSplit.split 1 (.y s.lower.y) { top := some s.lower } middle
  lowerSplit.split 4 (.x s) { middle with right := some s } { middle with left := some s }

theorem insertFirst_nodes (s : Segment K) :
    (insertFirst s).nodes = #[.y s.upper.y 1 2, .y s.lower.y 3 4,
      .sink { bottom := some s.upper }, .sink { top := some s.lower }, .x s 5 6,
      .sink { bottom := some s.lower, top := some s.upper, right := some s },
      .sink { bottom := some s.lower, top := some s.upper, left := some s }] := rfl

end Graph

/-- The decisions executed by the singleton history. -/
theorem insertFirst_evaluate {K : Type} [Ring K] [LinearOrder K] (s : Segment K) (q : Point K) :
    (insertFirst s).locate q =
      if q.y < s.upper.y then
        if q.y < s.lower.y then some 3 else if s.lower.y < q.y then
          if 0 < s.orient q then some 5 else if s.orient q < 0 then some 6 else none
        else none
      else if s.upper.y < q.y then some 2 else none := by
  rw [show insertFirst s = _ from congrArg TrapezoidMap.mk (insertFirst_nodes s)]
  rfl

variable {K : Type} [Field K] [LinearOrder K]

/-- The four singleton cells in terms of heights and the interpolated segment abscissa. -/
theorem insertFirst_contains_iff (s : Segment K) (q : Point K) (id : CellId) :
    (insertFirst s).Contains id q ↔
      (id = 2 ∧ s.upper.y < q.y) ∨ (id = 3 ∧ q.y < s.lower.y) ∨
      (id = 5 ∧ s.lower.y < q.y ∧ q.y < s.upper.y ∧ q.x < s.xAt q.y) ∨
      (id = 6 ∧ s.lower.y < q.y ∧ q.y < s.upper.y ∧ s.xAt q.y < q.x) := by
  match id with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
    simp [Contains, cell?, insertFirst_nodes, Trapezoid.Interior, Trapezoid.OpenSlice]
  | n + 7 =>
    have h : 7 ≤ n + 7 := Nat.le_add_left 7 n
    have past (j : Nat) (hj : j < 7) : n + 7 ≠ j := ne_of_gt (hj.trans_le h)
    have hsize : (insertFirst s).nodes.size ≤ n + 7 := by simp [insertFirst_nodes]
    simp [Contains, cell?, Array.getElem?_eq_none hsize,
      past 2 (by decide), past 3 (by decide), past 5 (by decide), past 6 (by decide)]

variable [IsStrictOrderedRing K]

/-- For the singleton map, a returned sink ID is equivalent to geometric membership. -/
theorem insertFirst_locate_iff (s : Segment K) (q : Point K) (id : CellId) :
    (insertFirst s).locate q = some id ↔ (insertFirst s).Contains id q := by
  have hOrder := s.lower_lt_upper
  rw [insertFirst_contains_iff, insertFirst_evaluate]
  simp only [s.orient_pos_iff, s.orient_neg_iff]
  split_ifs <;> simp_all [not_lt_of_ge, le_of_lt, eq_comm] <;> grind

/-- Every query away from the two walls and the closed segment has a unique live cell. -/
theorem insertFirst_correct (s : Segment K) (q : Point K) (hq : s.OffFirstBoundary q) :
    ∃! id : CellId, (insertFirst s).Contains id q := by
  suffices ∃ id, (insertFirst s).Contains id q by
    obtain ⟨id, hid⟩ := this
    refine ⟨id, hid, fun other hother => ?_⟩
    exact Option.some.inj (((insertFirst_locate_iff s q other).mpr hother).symm.trans
      ((insertFirst_locate_iff s q id).mpr hid))
  rcases hq with ⟨hBottom, hTop, hSegment⟩
  rcases lt_or_gt_of_ne hTop with h | h
  · rcases lt_or_gt_of_ne hBottom with h' | h'
    · exact ⟨3, (insertFirst_contains_iff s q 3).mpr (Or.inr (Or.inl ⟨rfl, h'⟩))⟩
    · have hx : q.x ≠ s.xAt q.y := fun he => hSegment ⟨h'.le, h.le, he⟩
      rcases lt_or_gt_of_ne hx with hLeft | hRight
      · exact ⟨5, (insertFirst_contains_iff s q 5).mpr (by simp [h', h, hLeft])⟩
      · exact ⟨6, (insertFirst_contains_iff s q 6).mpr (by simp [h', h, hRight])⟩
  · exact ⟨2, (insertFirst_contains_iff s q 2).mpr (Or.inl ⟨rfl, h⟩)⟩

end TrapezoidMap
end Seidel
