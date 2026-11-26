import Seidel.DivisionFree.Embedding
import Seidel.WallOverlap

namespace Seidel.DivisionFree

open private Trapezoid.combineBounds Trapezoid.overlapAt from Seidel.WallOverlap

variable {A : Type} [Ring A] [LinearOrder A]

private def rise (s : Segment A) : A := s.upper.y - s.lower.y

private def numerator (s : Segment A) (y : A) : A :=
  s.lower.x * rise s + (s.upper.x - s.lower.x) * (y - s.lower.y)

/-- Compare two supporting lines at height `y` using the positive vertical
spans of both segments. The strict test excludes coincident intersections. -/
def leftAt (s t : Segment A) (y : A) : Bool :=
  decide (numerator s y * rise t < numerator t y * rise s)

private def supportLt (y : A) : Option (Segment A) → Option (Segment A) → Bool
  | some s, some t => leftAt s t y
  | _, _ => true

/-- Test whether the crossing of a segment with a wall lies strictly inside
the horizontal slice of a cell. Missing supports extend to infinity. -/
def insideSlice (c : Trapezoid A) (s : Segment A) (y : A) : Bool :=
  supportLt y c.left (some s) && supportLt y (some s) c.right

/-- Every finite lower bound must precede every finite upper bound for the
two open intervals to overlap. -/
private def overlapAt (a b : Trapezoid A) (y : A) : Bool :=
  supportLt y a.left a.right && supportLt y a.left b.right &&
    supportLt y b.left a.right && supportLt y b.left b.right

def sharesWallAbove (a b : Trapezoid A) : Bool :=
  match a.top, b.bottom with
  | some p, some q => decide (p = q) && overlapAt a b p.y
  | _, _ => false

variable {B : Type} [Field B] [LinearOrder B] [IsStrictOrderedRing B] (f : Embedding A B)

private theorem mappedRisePos (s : Segment A) : 0 < f (rise s) := by
  rw [rise, map_sub, sub_pos, scalar_lt]
  exact s.lower_lt_upper

omit [IsStrictOrderedRing B] in
private theorem mappedIntersection (s : Segment A) (y : A) :
    (mapSegment f s).xAt (f y) = f (numerator s y) / f (rise s) := by
  simp only [Segment.xAt, mapSegment_lower, mapPoint_x, mapSegment_upper, mapPoint_y]
  rw [add_div_eq_mul_add_div _ _ (sub_ne_zero.mpr ((scalar_lt f).mpr s.lower_lt_upper).ne')]
  simp [numerator, rise]

theorem leftAt_correct (s t : Segment A) (y : A) :
    (mapSegment f s).xAt (f y) < (mapSegment f t).xAt (f y) ↔ leftAt s t y = true := by
  rw [mappedIntersection, mappedIntersection,
    div_lt_div_iff₀ (mappedRisePos f s) (mappedRisePos f t), ← map_mul, ← map_mul, scalar_lt]
  simp [leftAt]

theorem map_insideSlice (c : Trapezoid A) (s : Segment A) (y : A) :
    decide ((mapCell f c).OpenSlice (f y) ((mapSegment f s).xAt (f y))) = insideSlice c s y := by
  apply Bool.eq_iff_iff.mpr
  cases hl : c.left <;> cases hr : c.right <;>
    simp [Trapezoid.OpenSlice, insideSlice, hl, hr, supportLt, leftAt_correct f]

private theorem map_overlapAt (a b : Trapezoid A) (y : A) :
    Trapezoid.overlapAt (mapCell f a) (mapCell f b) (f y) = overlapAt a b y := by
  apply Bool.eq_iff_iff.mpr
  cases al : a.left <;> cases bl : b.left <;> cases ar : a.right <;> cases br : b.right <;>
    simp [Trapezoid.overlapAt, overlapAt, Trapezoid.combineBounds, al, ar, bl, br,
      supportLt, max_lt_iff, lt_min_iff, leftAt_correct f]
  tauto

theorem map_sharesWallAbove (a b : Trapezoid A) :
    (mapCell f a).sharesWallAbove (mapCell f b) = sharesWallAbove a b := by
  cases ht : a.top <;> cases hb : b.bottom <;>
    simp [Trapezoid.sharesWallAbove, sharesWallAbove, ht, hb, map_overlapAt f]

end Seidel.DivisionFree
