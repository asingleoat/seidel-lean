import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Defs

namespace Seidel

structure Point (K : Type) where
  x : K
  y : K
  deriving DecidableEq

/-- A nonhorizontal segment stored from its lower endpoint to its upper endpoint. -/
structure Segment (K : Type) [LT K] where
  lower : Point K
  upper : Point K
  lower_lt_upper : lower.y < upper.y
  deriving DecidableEq

namespace Segment

variable {K : Type}

/-- The upward direction vector from the lower endpoint to the upper endpoint. -/
def direction [Sub K] [LT K] (s : Segment K) : Point K :=
  ⟨s.upper.x - s.lower.x, s.upper.y - s.lower.y⟩

/-- Change in orientation per unit step along direction `d`. -/
def orientDir [Ring K] [LT K] (s : Segment K) (d : Point K) : K :=
  (s.upper.x - s.lower.x) * d.y - (s.upper.y - s.lower.y) * d.x

/-- The signed determinant of the upward segment direction and the query displacement. -/
def orient [Ring K] [LT K] (s : Segment K) (q : Point K) : K :=
  (s.upper.x - s.lower.x) * (q.y - s.lower.y) -
    (s.upper.y - s.lower.y) * (q.x - s.lower.x)

/-- The abscissa on the supporting line at height `y`. -/
def xAt [Field K] [LT K] (s : Segment K) (y : K) : K :=
  s.lower.x + (s.upper.x - s.lower.x) * (y - s.lower.y) / (s.upper.y - s.lower.y)

variable [Field K] [LinearOrder K]

/-- The closed segment, expressed by its horizontal slices. -/
def OnSegment (s : Segment K) (q : Point K) : Prop :=
  s.lower.y ≤ q.y ∧ q.y ≤ s.upper.y ∧ q.x = s.xAt q.y

/-- In the singleton map the extensions from both endpoints reach infinity in both directions. -/
def OffFirstBoundary (s : Segment K) (q : Point K) : Prop :=
  q.y ≠ s.lower.y ∧ q.y ≠ s.upper.y ∧ ¬s.OnSegment q

@[simp] theorem xAt_lower (s : Segment K) : s.xAt s.lower.y = s.lower.x := by
  simp [xAt]

variable [IsStrictOrderedRing K]

@[simp] theorem xAt_upper (s : Segment K) : s.xAt s.upper.y = s.upper.x := by
  have h : s.upper.y - s.lower.y ≠ 0 := (sub_pos.mpr s.lower_lt_upper).ne'
  rw [xAt, mul_div_cancel_right₀ _ h, add_sub_cancel]

private theorem orient_eq (s : Segment K) (q : Point K) :
    s.orient q = (s.upper.y - s.lower.y) * (s.xAt q.y - q.x) := by
  have h : s.upper.y - s.lower.y ≠ 0 := (sub_pos.mpr s.lower_lt_upper).ne'
  unfold orient xAt
  rw [add_sub_right_comm, mul_add, mul_div_assoc', mul_div_cancel_left₀ _ h]
  rw [← neg_sub q.x s.lower.x, mul_neg, neg_add_eq_sub]

theorem orient_pos_iff (s : Segment K) (q : Point K) :
    0 < s.orient q ↔ q.x < s.xAt q.y := by
  rw [orient_eq, mul_pos_iff_of_pos_left (sub_pos.mpr s.lower_lt_upper), sub_pos]

theorem orient_neg_iff (s : Segment K) (q : Point K) :
    s.orient q < 0 ↔ s.xAt q.y < q.x := by
  have h : 0 < s.upper.y - s.lower.y := sub_pos.mpr s.lower_lt_upper
  simp [orient_eq, mul_neg_iff, h, not_lt_of_ge h.le, sub_neg]

theorem orient_zero_iff (s : Segment K) (q : Point K) :
    s.orient q = 0 ↔ q.x = s.xAt q.y := by
  have h : s.upper.y - s.lower.y ≠ 0 := (sub_pos.mpr s.lower_lt_upper).ne'
  rw [orient_eq, mul_eq_zero, or_iff_right h, sub_eq_zero, eq_comm]

end Segment

/-- The four bounds of an open trapezoid, with `none` denoting an unbounded side.
An endpoint records the source of a horizontal extension. -/
structure Trapezoid (K : Type) [LT K] where
  bottom : Option (Point K) := none
  top : Option (Point K) := none
  left : Option (Segment K) := none
  right : Option (Segment K) := none
  deriving DecidableEq

/-- Strictly between the two lateral supports, evaluated at the supplied height. -/
def Trapezoid.OpenSlice {K : Type} [Field K] [LinearOrder K]
    (t : Trapezoid K) (y x : K) : Prop :=
  t.left.elim True (fun s => s.xAt y < x) ∧ t.right.elim True (fun s => x < s.xAt y)

instance {K : Type} [Field K] [LinearOrder K] (t : Trapezoid K) (y x : K) :
    Decidable (t.OpenSlice y x) := by
  unfold Trapezoid.OpenSlice
  cases t.left <;> cases t.right <;> simp only [Option.elim] <;> infer_instance

def Trapezoid.Interior {K : Type} [Field K] [LinearOrder K]
    (t : Trapezoid K) (q : Point K) : Prop :=
  t.bottom.elim True (fun p => p.y < q.y) ∧
    t.top.elim True (fun p => q.y < p.y) ∧ t.OpenSlice q.y q.x

namespace Trapezoid

variable {K : Type} [Field K] [LinearOrder K]

/-- A horizontal cut through an interior point restricts membership by just
the corresponding strict height inequality. -/
theorem interior_split (t : Trapezoid K) (p q : Point K) (hp : t.Interior p) :
    (Interior { t with top := some p } q ↔ t.Interior q ∧ q.y < p.y) ∧
    (Interior { t with bottom := some p } q ↔ t.Interior q ∧ p.y < q.y) := by
  rcases hp with ⟨hpBottom, hpTop, _⟩
  constructor
  · constructor
    · rintro ⟨hqBottom, hlt, hqSides⟩
      refine ⟨⟨hqBottom, ?_, hqSides⟩, hlt⟩
      cases h : t.top with
      | none => trivial
      | some top => exact hlt.trans (by simpa [h] using hpTop)
    · rintro ⟨⟨hqBottom, _, hqSides⟩, hlt⟩
      exact ⟨hqBottom, hlt, hqSides⟩
  · constructor
    · rintro ⟨hgt, hqTop, hqSides⟩
      refine ⟨⟨?_, hqTop, hqSides⟩, hgt⟩
      cases h : t.bottom with
      | none => trivial
      | some bottom => exact (show bottom.y < p.y by simpa [h] using hpBottom).trans hgt
    · rintro ⟨⟨_, hqTop, hqSides⟩, hgt⟩
      exact ⟨hgt, hqTop, hqSides⟩

/-- Two cells have an overlapping open horizontal side in this order. -/
def SharesWallAbove (lower upper : Trapezoid K) : Prop :=
  ∃ p, lower.top = some p ∧ upper.bottom = some p ∧
    ∃ x, lower.OpenSlice p.y x ∧ upper.OpenSlice p.y x

theorem sharesWallAbove_split (t : Trapezoid K) (p : Point K) (hp : t.Interior p) :
    SharesWallAbove { t with top := some p } { t with bottom := some p } :=
  ⟨p, rfl, rfl, p.x, hp.2.2, hp.2.2⟩

end Trapezoid

end Seidel
