import Seidel.FirstInsertion
import Seidel.IEEE.GuardedPredicates
import Seidel.IEEE.IntervalAddModel

namespace Seidel.IEEE.Binary64

/-- Native singleton location reports ambiguity by returning `none`. -/
abbrev locateFirstNative := locateFirstGuarded

theorem locateFirstNative_correct (lower upper query : Point Float)
    {id : CellId} (ran : locateFirstNative lower upper query = some id) :
    ∃ h : Interval.modelValue lower.y < Interval.modelValue upper.y,
      (TrapezoidMap.insertFirst (⟨Box.coords Interval.modelValue lower,
        Box.coords Interval.modelValue upper, h⟩ : Segment ℝ)).Contains id
        (Box.coords Interval.modelValue query) :=
  locateFirstGuarded_sound Interval.nativeContract lower upper query ran

private def floatPoint (p : RawPoint) : Point Float := ⟨Float.ofBits p.x, Float.ofBits p.y⟩

/-- Run the same guarded singleton query directly on raw binary64 words. -/
def locateFirst (lower upper query : RawPoint) : Option CellId :=
  locateFirstNative (floatPoint lower) (floatPoint upper) (floatPoint query)

attribute [local irreducible] Interval.modelValue in
theorem locateFirst_correct (lower upper query : RawPoint)
    {id : CellId} (ran : locateFirst lower upper query = some id) :
    ∃ h : Interval.modelValue (Float.ofBits lower.y) < Interval.modelValue (Float.ofBits upper.y),
      (TrapezoidMap.insertFirst (⟨Box.coords Interval.modelValue (floatPoint lower),
        Box.coords Interval.modelValue (floatPoint upper), h⟩ : Segment ℝ)).Contains id
        (Box.coords Interval.modelValue (floatPoint query)) := by
  exact locateFirstNative_correct (floatPoint lower) (floatPoint upper) (floatPoint query) ran

end Seidel.IEEE.Binary64
