import Seidel.Determinacy
import Seidel.FirstInsertion

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem Segment.offFirstBoundary_iff (s : Segment K) (q : Point K) :
    s.OffFirstBoundary q ↔ ¬OnMapBoundary [s] q := by
  simp [Segment.OffFirstBoundary, OnMapBoundary, OnExtension, Segment.SpansHeight,
    StrictlyBetween]
  tauto

namespace TrapezoidMap

omit [Field K] [IsStrictOrderedRing K] in
private theorem singleton_cell_cases (s : Segment K) {id : CellId} {c : Trapezoid K}
    (hc : (insertFirst s).cell? id = some c) :
    c = { bottom := some s.upper } ∨ c = { top := some s.lower } ∨
      c = { bottom := some s.lower, top := some s.upper, right := some s } ∨
      c = { bottom := some s.lower, top := some s.upper, left := some s } := by
  unfold cell? at hc
  rw [insertFirst_nodes] at hc
  match id with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
    simp at hc
    all_goals subst c; simp
  | n + 7 =>
    simp at hc

theorem insertFirst_realizes (s : Segment K) : (insertFirst s).Realizes [s] := by
  have height := s.lower_lt_upper
  constructor
  · intro q hq
    exact (insertFirst_correct s q ((s.offFirstBoundary_iff q).mpr hq)).exists
  · intro id c hc q hi
    apply (s.offFirstBoundary_iff q).mp
    rcases singleton_cell_cases s hc with rfl | rfl | rfl | rfl <;>
      simp [Trapezoid.Interior, Trapezoid.OpenSlice] at hi <;>
      simp [Segment.OffFirstBoundary, Segment.OnSegment] <;> grind
  · intro id c hc q hf
    by_contra hq
    have off := (s.offFirstBoundary_iff q).mpr hq
    rcases singleton_cell_cases s hc with rfl | rfl | rfl | rfl <;>
      simp [Trapezoid.onFacet_iff, Trapezoid.WeakInterior, Trapezoid.Interior,
        Trapezoid.OpenSlice] at hf <;>
      simp [Segment.OffFirstBoundary, Segment.OnSegment] at off <;> grind
  · intro id c hc
    let y := (s.lower.y + s.upper.y) / 2
    have hy₁ : s.lower.y < y := by
      apply (lt_div_iff₀ (by simp : (0 : K) < 2)).mpr
      rw [mul_two]
      exact add_lt_add_right height _
    have hy₂ : y < s.upper.y := by
      apply (div_lt_iff₀ (by simp : (0 : K) < 2)).mpr
      rw [mul_two]
      exact add_lt_add_left height _
    rcases singleton_cell_cases s hc with rfl | rfl | rfl | rfl
    · exact ⟨⟨0, s.upper.y + 1⟩, lt_add_of_pos_right _ zero_lt_one, trivial, trivial, trivial⟩
    · exact ⟨⟨0, s.lower.y - 1⟩, trivial, sub_lt_self _ zero_lt_one, trivial, trivial⟩
    · exact ⟨⟨s.xAt y - 1, y⟩, hy₁, hy₂, trivial, sub_lt_self _ zero_lt_one⟩
    · exact ⟨⟨s.xAt y + 1, y⟩, hy₁, hy₂, lt_add_of_pos_right _ zero_lt_one, trivial⟩

end TrapezoidMap
end Seidel
