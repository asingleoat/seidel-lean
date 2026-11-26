import Seidel.IEEE.FirstInsertion
import Seidel.IEEE.Rounding

namespace Seidel.IEEE.Binary64

/-- Prepare the singleton history. The decoded segment determines its
two endpoint walls and the middle cut. Reject a nonfinite coordinate
or a non-increasing pair of endpoint heights. -/
def insertFirstExact (lower upper : RawPoint) : Option (Segment Int) := do
  let a ← decodePoint lower
  let b ← decodePoint upper
  if h : a.y < b.y then some ⟨a, b, h⟩ else none

private def locateUnits (s : Segment Int) (p : Point Int) (side : Unit → Ordering) : Option CellId :=
  if p.y < s.upper.y then
    if p.y < s.lower.y then some 3
    else if s.lower.y < p.y then
      match side () with
      | .gt => some 5
      | .lt => some 6
      | .eq => none
    else none
  else if s.upper.y < p.y then some 2 else none

private theorem locateUnits_eq (s : Segment Int) (p : Point Int) (side : Unit → Ordering)
    (correct : side () = determinantSign (s.orient p)) :
    locateUnits s p side = (TrapezoidMap.insertFirst s).locate p := by
  rw [locateUnits, TrapezoidMap.insertFirst_evaluate, correct, determinantSign]
  split_ifs <;> rfl

/-- Locate a finite input point in the singleton history. Height comparisons
use decoded grid coordinates. The side decision uses the rounded filter
with its exact fallback. -/
def locateFirstExact (s : Segment Int) (raw : RawPoint) : Option CellId :=
  (decodePoint raw).bind (fun p => locateUnits s p (fun _ => orientation s p))

/-- The total-sign reference, retaining the exact fallback for comparisons
with the fixed-width native query. -/
def locateFirstNativeExact (lower upper query : Point Float) : Option CellId := do
  let s ← insertFirstExact (floatBits lower) (floatBits upper)
  let q ← decodePoint (floatBits query)
  locateUnits s q (fun _ => nativeOrientation lower upper query s q)

/-- Every accepted native result makes the same singleton decisions as the
portable software path, including when a certificate sends it to fallback. -/
theorem locateFirstNativeExact_eq_bits (lower upper query : Point Float) :
    locateFirstNativeExact lower upper query =
      (insertFirstExact (floatBits lower) (floatBits upper)).bind (fun s => locateFirstExact s (floatBits query)) := by
  cases sRun : insertFirstExact (floatBits lower) (floatBits upper) with
  | none => simp [locateFirstNativeExact, sRun, bind, Option.bind]
  | some s =>
    cases qRun : decodePoint (floatBits query) with
    | none => simp [locateFirstNativeExact, locateFirstExact, sRun, qRun, bind, Option.bind]
    | some q =>
      simp only [locateFirstNativeExact, locateFirstExact, sRun, qRun, bind, Option.bind]
      rw [locateUnits_eq s q _ (nativeOrientation_correct lower upper query s q),
        locateUnits_eq s q _ (orientation_correct s q)]

theorem insertFirstExact_eq_some {a b : RawPoint} {s : Segment Int} :
    insertFirstExact a b = some s ↔ decodePoint a = some s.lower ∧ decodePoint b = some s.upper := by
  cases ha : decodePoint a with
  | none => simp [insertFirstExact, ha]
  | some p =>
    cases hb : decodePoint b with
    | none => simp [insertFirstExact, ha, hb, Option.bind]
    | some q =>
      constructor
      · intro stored
        simp only [insertFirstExact, ha, hb, bind, Option.bind] at stored
        split at stored
        · have eq := Option.some.inj stored
          exact ⟨congrArg (some ∘ Segment.lower) eq, congrArg (some ∘ Segment.upper) eq⟩
        · contradiction
      · rintro ⟨sameA, sameB⟩
        have pa := Option.some.inj sameA
        have qb := Option.some.inj sameB
        subst p
        subst q
        simp [insertFirstExact, ha, hb, bind, Option.bind, s.lower_lt_upper]

section Specification

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem locateFirstExact_eq_geometry (s : Segment Int) {raw : RawPoint} {p : Point Int}
    (decoded : decodePoint raw = some p) :
    locateFirstExact s raw = (TrapezoidMap.insertFirst (segmentValue K s)).locate (pointValue K p) := by
  rw [locateFirstExact, decoded, Option.bind_some, locateUnits_eq s p _ (orientation_correct s p),
    TrapezoidMap.insertFirst_evaluate, TrapezoidMap.insertFirst_evaluate]
  simp only [orient_pos_iff, orient_neg_iff]
  simp only [segmentValue, pointValue, value_lt_iff]

/-- The binary64 executable returns a sink exactly when the exact point is
in that geometric open cell. The theorem includes points on the boundary,
where the singleton evaluator returns no cell. -/
theorem locateFirstExact_iff (s : Segment Int) {raw : RawPoint} {p : Point Int}
    (decoded : decodePoint raw = some p) (id : CellId) :
    locateFirstExact s raw = some id ↔
      (TrapezoidMap.insertFirst (segmentValue K s)).Contains id (pointValue K p) := by
  rw [locateFirstExact_eq_geometry (K := K) s decoded, TrapezoidMap.insertFirst_locate_iff]

/-- Off the endpoint walls and segment, there is exactly one geometric
cell and the binary64 executable returns its ID. -/
theorem locateFirstExact_correct (s : Segment Int) {raw : RawPoint} {p : Point Int}
    (decoded : decodePoint raw = some p) (off : (segmentValue K s).OffFirstBoundary (pointValue K p)) :
    ∃! id, (TrapezoidMap.insertFirst (segmentValue K s)).Contains id (pointValue K p) ∧ locateFirstExact s raw = some id := by
  obtain ⟨id, contains, unique⟩ := TrapezoidMap.insertFirst_correct _ _ off
  exact ⟨id, ⟨contains, (locateFirstExact_iff s decoded id).mpr contains⟩, fun _ h => unique _ h.1⟩

/-- For finite inputs, increasing endpoint heights, and an off-boundary
query, the native binary64 program returns the unique exact open cell. -/
theorem locateFirstNativeExact_correct (lower upper query : Point Float) {s : Segment Int} {p : Point Int}
    (inserted : insertFirstExact (floatBits lower) (floatBits upper) = some s)
    (decoded : decodePoint (floatBits query) = some p)
    (off : (segmentValue K s).OffFirstBoundary (pointValue K p)) :
    ∃! id, (TrapezoidMap.insertFirst (segmentValue K s)).Contains id (pointValue K p) ∧
      locateFirstNativeExact lower upper query = some id := by
  rw [locateFirstNativeExact_eq_bits, inserted, Option.bind_some]
  exact locateFirstExact_correct s decoded off

end Specification

private theorem nativePoint_decoded {p : Point Float} {q : Point Int}
    (decoded : decodePoint (floatBits p) = some q) :
    Box.coords Interval.modelValue p = pointValue ℝ q := by
  cases hx : decodeUnits p.x.toBits <;> cases hy : decodeUnits p.y.toBits <;>
    simp [decodePoint, floatBits, hx, hy] at decoded
  subst q
  simp [Box.coords, pointValue, Interval.modelValue_of_decode hx, Interval.modelValue_of_decode hy]

attribute [local irreducible] Interval.modelValue in
/-- Every cell accepted by the fixed-width query agrees with the
bit-exact reference on those same finite binary64 inputs. -/
theorem locateFirstNative_agrees (lower upper query : Point Float)
    {s : Segment Int} {p : Point Int} {id : CellId}
    (inserted : insertFirstExact (floatBits lower) (floatBits upper) = some s)
    (decoded : decodePoint (floatBits query) = some p)
    (ran : locateFirstNative lower upper query = some id) :
    locateFirstNativeExact lower upper query = some id := by
  obtain ⟨ha, hb⟩ := insertFirstExact_eq_some.mp inserted
  refine Exists.elim
    (@locateFirstGuarded_refines Interval.modelValue Interval.nativeContract lower upper query id ran) ?_
  intro ordered accepted
  have same : (⟨Box.coords Interval.modelValue lower, Box.coords Interval.modelValue upper,
      ordered⟩ : Segment ℝ) = segmentValue ℝ s := by
    have ext : ∀ {a b : Segment ℝ}, a.lower = b.lower → a.upper = b.upper → a = b := by
      rintro ⟨l, u, h⟩ ⟨l', u', h'⟩ rfl rfl
      rfl
    exact ext (nativePoint_decoded ha) (nativePoint_decoded hb)
  rw [same, nativePoint_decoded decoded] at accepted
  rw [locateFirstNativeExact_eq_bits, inserted, Option.bind_some,
    locateFirstExact_eq_geometry (K := ℝ) s decoded]
  exact accepted

end Seidel.IEEE.Binary64
