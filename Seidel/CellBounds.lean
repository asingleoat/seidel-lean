import Seidel.CellGeometry
import Seidel.Input
import Mathlib.Algebra.Order.Field.Basic

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Segment

/-- Point of the supporting line at the supplied height. -/
def pointAt (s : Segment K) (y : K) : Point K := ⟨s.xAt y, y⟩

omit [IsStrictOrderedRing K] in
@[simp] theorem pointAt_lower (s : Segment K) : s.pointAt s.lower.y = s.lower := by
  unfold pointAt
  rw [xAt_lower]

@[simp] theorem pointAt_upper (s : Segment K) : s.pointAt s.upper.y = s.upper := by
  unfold pointAt
  rw [xAt_upper]

omit [IsStrictOrderedRing K] in
@[simp] theorem onSegment_pointAt (s : Segment K) (y : K) :
    s.OnSegment (s.pointAt y) ↔ s.SpansHeight y := by
  simp [OnSegment, pointAt, SpansHeight]

omit [IsStrictOrderedRing K] in
theorem pointAt_eq_of_onSegment (s : Segment K) {q : Point K} (h : s.OnSegment q) :
    s.pointAt q.y = q := by
  cases q
  simp only [pointAt, Point.mk.injEq, and_true]
  exact h.2.2.symm

omit [IsStrictOrderedRing K] in
theorem pointAt_advance (s : Segment K) (y ε : K) :
    s.pointAt (y + ε) = (s.pointAt y).advance
      ⟨(s.upper.x - s.lower.x) / (s.upper.y - s.lower.y), 1⟩ ε := by
  simp only [pointAt, Point.advance, mul_one, Point.mk.injEq, and_true]
  simp only [xAt, div_eq_mul_inv]
  ring

/-- Advancing along the segment vector changes the height by the vertical
component of that vector times the step size. -/
theorem pointAt_advance_direction (s : Segment K) (y ε : K) :
    s.pointAt (y + ε * s.direction.y) = (s.pointAt y).advance s.direction ε := by
  have dy : s.upper.y - s.lower.y ≠ 0 := (sub_pos.mpr s.lower_lt_upper).ne'
  simp only [pointAt, Point.advance, direction, Point.mk.injEq, and_true, xAt]
  rw [show y + ε * (s.upper.y - s.lower.y) - s.lower.y =
      (y - s.lower.y) + ε * (s.upper.y - s.lower.y) by ring,
    mul_add, add_div, ← mul_assoc, mul_div_cancel_right₀ _ dy]
  ring

/-- The height-interpolation representation and the usual closed affine
segment agree. The latter also gives a direct comparison with endpoint-pair
representations of polygon boundaries. -/
theorem onSegment_iff_blend (s : Segment K) (q : Point K) :
    s.OnSegment q ↔ ∃ u : K, 0 ≤ u ∧ u ≤ 1 ∧ q = s.lower.blend s.upper u := by
  have rise : 0 < s.upper.y - s.lower.y := sub_pos.mpr s.lower_lt_upper
  have yBlend (u : K) : (s.lower.blend s.upper u).y = s.lower.y + u * (s.upper.y - s.lower.y) := by
    simp only [Point.blend]
    ring
  constructor
  · rintro ⟨lower, upper, hx⟩
    let u := (q.y - s.lower.y) / (s.upper.y - s.lower.y)
    refine ⟨u, div_nonneg (sub_nonneg.mpr lower) rise.le,
      (div_le_one₀ rise).mpr (sub_le_sub_right upper _), ?_⟩
    change (⟨q.x, q.y⟩ : Point K) = _
    simp only [Point.blend, Point.mk.injEq]
    constructor
    · rw [hx]
      simp only [xAt, u, div_eq_mul_inv]
      ring
    · change q.y = (s.lower.blend s.upper u).y
      rw [yBlend, show u * (s.upper.y - s.lower.y) = q.y - s.lower.y from div_mul_cancel₀ _ rise.ne']
      ring
  · rintro ⟨u, nonnegative, within, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [yBlend]
      exact le_add_of_nonneg_right (mul_nonneg nonnegative rise.le)
    · rw [yBlend]
      have bound : u * (s.upper.y - s.lower.y) ≤ s.upper.y - s.lower.y := by
        simpa using mul_le_mul_of_nonneg_right within rise.le
      calc
        _ ≤ s.lower.y + (s.upper.y - s.lower.y) := add_le_add_right bound _
        _ = s.upper.y := by ring
    · rw [yBlend, xAt, show s.lower.y + u * (s.upper.y - s.lower.y) - s.lower.y =
        u * (s.upper.y - s.lower.y) by ring, ← mul_assoc, mul_div_cancel_right₀ _ rise.ne']
      simp only [Point.blend]
      ring

/-- A point of a nonhorizontal segment is at an endpoint or at a strict
interior height. -/
theorem onSegment_cases (s : Segment K) {q : Point K} (on : s.OnSegment q) :
    (q = s.lower ∨ q = s.upper) ∨ s.StrictHeight q.y := by
  by_cases low : q.y = s.lower.y
  · exact Or.inl (Or.inl (by rw [← s.pointAt_eq_of_onSegment on, low, pointAt_lower]))
  by_cases high : q.y = s.upper.y
  · exact Or.inl (Or.inr (by rw [← s.pointAt_eq_of_onSegment on, high, pointAt_upper]))
  exact Or.inr ⟨lt_of_le_of_ne on.1 (fun eq => low eq.symm), lt_of_le_of_ne on.2.1 high⟩

end Segment

namespace Trapezoid

/-- The two horizontal bounds, excluding the wall heights. -/
def BetweenWalls (c : Trapezoid K) (y : K) : Prop :=
  c.bottom.elim True (fun p => p.y < y) ∧ c.top.elim True (fun p => y < p.y)

/-- The two horizontal bounds, including the wall heights. -/
def BetweenWallsClosed (c : Trapezoid K) (y : K) : Prop :=
  c.bottom.elim True (fun p => p.y ≤ y) ∧ c.top.elim True (fun p => y ≤ p.y)

/-- Horizontal walls name an input vertex or an already-opened endpoint.
Every lateral support is an inserted edge active across the closed range. -/
structure BoundsFrom (c : Trapezoid K) (edges : List (Segment K))
    (vertices : Point K → Prop) : Prop where
  wall : ∀ p, c.bottom = some p ∨ c.top = some p → vertices p
  side : ∀ t, c.left = some t ∨ c.right = some t →
    t ∈ edges ∧ ∀ y, c.BetweenWallsClosed y → t.SpansHeight y

omit [Field K] [IsStrictOrderedRing K] in
theorem BoundsFrom.mono_vertices {c : Trapezoid K} {edges : List (Segment K)}
    {vertices more : Point K → Prop} (bounds : c.BoundsFrom edges vertices)
    (included : ∀ p, vertices p → more p) : c.BoundsFrom edges more :=
  ⟨fun p wall => included p (bounds.wall p wall), bounds.side⟩

omit [IsStrictOrderedRing K] in
/-- A split through an interior point introduces that point as a wall origin
and preserves the supports and their closed spans. -/
theorem BoundsFrom.split {c : Trapezoid K} {edges : List (Segment K)}
    {vertices : Point K → Prop} (bounds : c.BoundsFrom edges vertices)
    {p : Point K} (inside : c.Interior p) (newOrigin : vertices p) :
    ({ c with top := some p } : Trapezoid K).BoundsFrom edges vertices ∧
      ({ c with bottom := some p } : Trapezoid K).BoundsFrom edges vertices := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro v (old | newWall)
    · exact bounds.wall v (Or.inl old)
    · exact (Option.some.inj newWall) ▸ newOrigin
  · intro t side
    obtain ⟨mem, spans⟩ := bounds.side t side
    refine ⟨mem, fun y hy => spans y ⟨hy.1, ?_⟩⟩
    cases ht : c.top with
    | none => trivial
    | some cap =>
      exact (show y ≤ p.y from hy.2).trans (show p.y < cap.y by simpa [ht] using inside.2.1).le
  · rintro v (newWall | old)
    · exact (Option.some.inj newWall) ▸ newOrigin
    · exact bounds.wall v (Or.inr old)
  · intro t side
    obtain ⟨mem, spans⟩ := bounds.side t side
    refine ⟨mem, fun y hy => spans y ⟨?_, hy.2⟩⟩
    cases hb : c.bottom with
    | none => trivial
    | some cap =>
      exact (show cap.y < p.y by simpa [hb] using inside.1).le.trans (show p.y ≤ y from hy.1)

omit [Field K] [IsStrictOrderedRing K] in
theorem BetweenWalls.closed {c : Trapezoid K} {y : K} (h : c.BetweenWalls y) :
    c.BetweenWallsClosed y := by
  obtain ⟨lo, hi⟩ := h
  constructor
  · cases hb : c.bottom with
    | none => trivial
    | some p => simpa [hb] using (show p.y < y by simpa [hb] using lo).le
  · cases ht : c.top with
    | none => trivial
    | some p => simpa [ht] using (show y < p.y by simpa [ht] using hi).le

omit [IsStrictOrderedRing K] in
theorem interior_iff_betweenWalls (c : Trapezoid K) (q : Point K) :
    c.Interior q ↔ c.BetweenWalls q.y ∧ c.OpenSlice q.y q.x := by
  simp only [Interior, BetweenWalls, and_assoc]

omit [IsStrictOrderedRing K] in
theorem weakInterior_of_slice {c : Trapezoid K} {q : Point K}
    (height : c.BetweenWallsClosed q.y) (slice : c.OpenSlice q.y q.x) : c.WeakInterior q := by
  refine ⟨height.1, height.2, ?_, ?_⟩
  · cases hl : c.left with
    | none => trivial
    | some t => exact (show t.xAt q.y < q.x by simpa [hl] using slice.1).le
  · cases hr : c.right with
    | none => trivial
    | some t => exact (show q.x < t.xAt q.y by simpa [hr] using slice.2).le

/-- An interior height is strictly inside every lateral support's height span. -/
theorem BoundsFrom.strictHeight {c : Trapezoid K} {edges : List (Segment K)}
    {vertices : Point K → Prop} (h : c.BoundsFrom edges vertices) {t : Segment K}
    (side : c.left = some t ∨ c.right = some t) {y : K} (hy : c.BetweenWalls y) :
    t.StrictHeight y := by
  have below : ∃ v, v < y ∧ c.BetweenWalls v := by
    rcases hy with ⟨lo, hi⟩
    have narrow {v : K} (hv : v < y) : c.top.elim True (fun p => v < p.y) := by
      cases ht : c.top with
      | none => trivial
      | some p => exact hv.trans (by simpa [ht] using hi)
    cases hb : c.bottom with
    | none =>
      exact ⟨y - 1, sub_lt_self _ zero_lt_one, by simp [hb], narrow (sub_lt_self _ zero_lt_one)⟩
    | some p =>
      have hp : p.y < y := by simpa [hb] using lo
      obtain ⟨v, hv, hvy⟩ := exists_between hp
      exact ⟨v, hvy, by simpa [hb] using hv, narrow hvy⟩
  have above : ∃ v, y < v ∧ c.BetweenWalls v := by
    rcases hy with ⟨lo, hi⟩
    have narrow {v : K} (hv : y < v) : c.bottom.elim True (fun p => p.y < v) := by
      cases hb : c.bottom with
      | none => trivial
      | some p => exact (show p.y < y by simpa [hb] using lo).trans hv
    cases ht : c.top with
    | none =>
      exact ⟨y + 1, lt_add_one _, narrow (lt_add_one _), by simp [ht]⟩
    | some p =>
      have hp : y < p.y := by simpa [ht] using hi
      obtain ⟨v, hyv, hv⟩ := exists_between hp
      exact ⟨v, hyv, narrow hyv, by simpa [ht] using hv⟩
  obtain ⟨lo, hlo, hil⟩ := below
  obtain ⟨hi, hhi, hih⟩ := above
  let spans := (h.side t side).2
  exact ⟨(spans lo hil.closed).1.trans_lt hlo, hhi.trans_le (spans hi hih.closed).2⟩

omit [IsStrictOrderedRing K] in
/-- A point in a closed trapezoid and off all old segments satisfies
both lateral inequalities strictly. -/
theorem BoundsFrom.openSlice_of_weak {c : Trapezoid K} {edges : List (Segment K)}
    {vertices : Point K → Prop} (bounds : c.BoundsFrom edges vertices) {q : Point K}
    (weak : c.WeakInterior q) (off : ∀ t ∈ edges, ¬ t.OnSegment q) : c.OpenSlice q.y q.x := by
  have height : c.BetweenWallsClosed q.y := ⟨weak.1, weak.2.1⟩
  have side (t : Segment K) (ht : c.left = some t ∨ c.right = some t) : q.x ≠ t.xAt q.y := by
    obtain ⟨mem, spans⟩ := bounds.side t ht
    exact fun hx => off t mem ⟨(spans _ height).1, (spans _ height).2, hx⟩
  constructor
  · cases hl : c.left with
    | none => trivial
    | some t =>
      exact lt_of_le_of_ne (by simpa [hl] using weak.2.2.1) (side t (Or.inl hl)).symm
  · cases hr : c.right with
    | none => trivial
    | some t => exact lt_of_le_of_ne (by simpa [hr] using weak.2.2.2) (side t (Or.inr hr))

/-- An upward ray starting strictly between the supports on a bottom wall
enters the cell immediately. -/
theorem interior_along_from_bottom {c : Trapezoid K} {p q d : Point K}
    (bottom : c.bottom = some p) (level : q.y = p.y)
    (top : c.top.elim True (fun t => q.y < t.y)) (slice : c.OpenSlice q.y q.x) (up : 0 < d.y) :
    ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → c.Interior (q.advance d ε) := by
  let expanded := { c with bottom := none }
  have inside : expanded.Interior q := ⟨trivial, top, slice⟩
  obtain ⟨δ, hδ, stays⟩ := expanded.interior_stays_along q d inside
  refine ⟨δ, hδ, fun ε he hr => ?_⟩
  obtain ⟨_, above, sides⟩ := stays ε he hr
  refine ⟨?_, above, sides⟩
  simp only [bottom, Option.elim, Point.advance, level]
  exact lt_add_of_pos_right _ (mul_pos he up)

end Trapezoid
end Seidel
