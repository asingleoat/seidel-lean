import Seidel.IEEE.Binary64
import Mathlib.Tactic.Linarith

namespace Seidel.IEEE.Binary64

/-- Multiplication of two coordinates in subnormal units produces an
integer in units of `2⁻²¹⁴⁸`. This is the ratio between the two grids. -/
@[irreducible] def gridScale : Int := 2 ^ (1074 : Nat)

@[irreducible] private def overflowUnits : Nat := 2 ^ 2098

private def nearestQuotient (n step : Nat) : Nat :=
  let q := n / step
  let r := n % step
  if step < 2 * r ∨ (step = 2 * r ∧ q % 2 = 1) then q + 1 else q

private theorem nearestQuotient_error (n step : Nat) (positive : 0 < step) :
    2 * |(nearestQuotient n step : Int) * (step : Int) - (n : Int)| ≤ (step : Int) := by
  let q := n / step
  let r := n % step
  have partition : (q : Int) * (step : Int) + r = (n : Int) := by
    exact_mod_cast (show q * step + r = n by
      simpa [q, r, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n step)
  have remainder : (r : Int) < (step : Int) := by exact_mod_cast Nat.mod_lt n positive
  have nonnegative : (0 : Int) ≤ r := Int.natCast_nonneg r
  change 2 * |(↑(if step < 2 * r ∨ (step = 2 * r ∧ q % 2 = 1) then q + 1 else q) : Int) *
    (step : Int) - (n : Int)| ≤ (step : Int)
  split
  · rename_i roundsUp
    have half : (step : Int) ≤ 2 * (r : Int) := by
      rcases roundsUp with high | ⟨tie, _⟩
      · exact_mod_cast high.le
      · exact_mod_cast tie.le
    change 2 * |((q + 1 : Nat) : Int) * (step : Int) - (n : Int)| ≤ _
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [abs_of_nonneg (by omega : 0 ≤ (q : Int) * (step : Int) + step - n)]
    omega
  · rename_i roundsDown
    have half : 2 * (r : Int) ≤ (step : Int) := by
      exact_mod_cast (le_of_not_gt (fun h => roundsDown (Or.inl h)))
    change 2 * |(q : Int) * (step : Int) - (n : Int)| ≤ _
    rw [abs_of_nonpos (by omega : (q : Int) * (step : Int) - n ≤ 0)]
    omega

structure Rounded where
  /-- The rounded value on the binary64 subnormal grid. -/
  units : Int
  /-- Spacing used by the rounding, also in subnormal units. -/
  ulp : Nat
  deriving Repr

/-- Software model of a binary64 round-to-nearest, ties-to-even operation
on an exact integer in the finer grid. Preserve subnormals, combine the
two zero signs for geometry, and signal overflow with `none`. -/
def roundToUnits (fine : Int) : Option Rounded :=
  let mag := fine.natAbs
  let shift := mag.log2 - 1126
  let fineStep := 2 ^ (1074 + shift)
  let units := nearestQuotient mag fineStep * 2 ^ shift
  if units < overflowUnits then
    some ⟨if fine < 0 then -(units : Int) else (units : Int), 2 ^ shift⟩
  else none

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 4096 in
/-- A finite result is within half the spacing used by round-to-nearest.
The error is stated on the finer, multiplication grid. -/
theorem roundToUnits_error {fine : Int} {rounded : Rounded} (result : roundToUnits fine = some rounded) :
    2 * |rounded.units * gridScale - fine| ≤ (rounded.ulp : Int) * gridScale := by
  let mag := fine.natAbs
  let shift := mag.log2 - 1126
  let fineStep := 2 ^ (1074 + shift)
  let units := nearestQuotient mag fineStep * 2 ^ shift
  have powPos : 0 < fineStep := by dsimp [fineStep]; positivity
  have proof := nearestQuotient_error mag fineStep powPos
  have eq : (fineStep : Int) = (2 : Int) ^ shift * gridScale := by
    simp [fineStep, gridScale, pow_add, mul_comm]
  have qeq :
      (nearestQuotient mag fineStep : Int) * (fineStep : Int) = (units : Int) * gridScale := by
    rw [eq, ← mul_assoc]
    simp [units]
  rw [qeq, eq] at proof
  unfold roundToUnits at result
  change (if units < overflowUnits then
    some ⟨if fine < 0 then -(units : Int) else (units : Int), 2 ^ shift⟩ else none) = some rounded at result
  split at result
  · have out := Option.some.inj result
    subst rounded
    by_cases negative : fine < 0
    · have sign : (mag : Int) = -fine := by
        simpa only [mag, Int.natAbs_neg] using Int.natAbs_of_nonneg (a := -fine) (by omega)
      rw [sign] at proof
      simp only [ite_eq_left negative, Nat.cast_pow, Nat.cast_ofNat]
      have opposite : -(units : Int) * gridScale - fine = -((units : Int) * gridScale - -fine) := by ring
      rw [opposite, abs_neg]
      exact proof
    · have sign : (mag : Int) = fine := Int.natAbs_of_nonneg (le_of_not_gt negative)
      rw [sign] at proof
      simp only [ite_eq_right negative, Nat.cast_pow, Nat.cast_ofNat]
      exact proof
  · nomatch result

def roundedSub (a b : Int) : Option Rounded := roundToUnits ((a - b) * gridScale)

def roundedMul (a b : Int) : Option Rounded := roundToUnits (a * b)

private structure OrientationRun where
  dx : Rounded
  dy : Rounded
  qx : Rounded
  qy : Rounded
  left : Rounded
  right : Rounded
  result : Rounded

private def calculateOrientation (s : Segment Int) (q : Point Int) : Option OrientationRun := do
  let dx ← roundedSub s.upper.x s.lower.x
  let dy ← roundedSub s.upper.y s.lower.y
  let qx ← roundedSub q.x s.lower.x
  let qy ← roundedSub q.y s.lower.y
  let left ← roundedMul dx.units qy.units
  let right ← roundedMul dy.units qx.units
  let result ← roundedSub left.units right.units
  return ⟨dx, dy, qx, qy, left, right, result⟩

/-- Evaluate the ordinary seven-operation determinant in the binary64
model, rounding each subtraction and multiplication separately. -/
def orientRounded (s : Segment Int) (q : Point Int) : Option Int :=
  (calculateOrientation s q).map (fun r => r.result.units)

private theorem gridScale_pos : 0 < gridScale := by
  unfold gridScale
  exact pow_pos (by decide) _

private def WithinHalfUlp (fine : Int) (rounded : Rounded) : Prop :=
  2 * |rounded.units * gridScale - fine| ≤ (rounded.ulp : Int) * gridScale

private theorem roundedSub_error {a b : Int} {rounded : Rounded}
    (error : WithinHalfUlp ((a - b) * gridScale) rounded) :
    |(a - b) - rounded.units| ≤ (rounded.ulp : Int) := by
  unfold WithinHalfUlp at error
  rw [← sub_mul, abs_mul, abs_of_pos gridScale_pos, ← mul_assoc] at error
  have bound := (mul_le_mul_iff_left₀ gridScale_pos).mp error
  rw [abs_sub_comm]
  have positive := abs_nonneg (rounded.units - (a - b))
  omega

private def productError (x y : Rounded) : Int :=
  (x.ulp : Int) * |y.units| + (y.ulp : Int) * |x.units| + (x.ulp : Int) * (y.ulp : Int)

private theorem roundedMul_error {a b : Int} {x y r : Rounded}
    (ha : |a - x.units| ≤ (x.ulp : Int)) (hb : |b - y.units| ≤ (y.ulp : Int))
    (error : WithinHalfUlp (x.units * y.units) r) :
    |a * b - r.units * gridScale| ≤ productError x y + (r.ulp : Int) * gridScale := by
  let dx := a - x.units
  let dy := b - y.units
  have unrounded :
      a * b - x.units * y.units = dx * y.units + x.units * dy + dx * dy := by
    dsimp [dx, dy]; ring
  have bound : |a * b - x.units * y.units| ≤ productError x y := by
    rw [unrounded]
    calc
      _ ≤ |dx * y.units + x.units * dy| + |dx * dy| := abs_add_le _ _
      _ ≤ |dx * y.units| + |x.units * dy| + |dx * dy| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ productError x y := by
        simp only [abs_mul, productError]
        rw [mul_comm (y.ulp : Int) |x.units|]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
          (mul_le_mul ha hb (abs_nonneg _) (Int.natCast_nonneg _))
  unfold WithinHalfUlp at error
  have mag := abs_nonneg (r.units * gridScale - x.units * y.units)
  calc
    _ = |(a * b - x.units * y.units) + (x.units * y.units - r.units * gridScale)| := by
      congr 1
      ring
    _ ≤ |a * b - x.units * y.units| + |x.units * y.units - r.units * gridScale| := abs_add_le _ _
    _ ≤ _ := add_le_add bound (by rw [abs_sub_comm]; omega)

private def OrientationRun.error (r : OrientationRun) : Int :=
  (productError r.dx r.qy + (r.left.ulp : Int) * gridScale) +
  (productError r.dy r.qx + (r.right.ulp : Int) * gridScale) +
  (r.result.ulp : Int) * gridScale

private structure OrientationRun.Valid (r : OrientationRun) (s : Segment Int) (q : Point Int) : Prop where
  dx : WithinHalfUlp ((s.upper.x - s.lower.x) * gridScale) r.dx
  dy : WithinHalfUlp ((s.upper.y - s.lower.y) * gridScale) r.dy
  qx : WithinHalfUlp ((q.x - s.lower.x) * gridScale) r.qx
  qy : WithinHalfUlp ((q.y - s.lower.y) * gridScale) r.qy
  left : WithinHalfUlp (r.dx.units * r.qy.units) r.left
  right : WithinHalfUlp (r.dy.units * r.qx.units) r.right
  result : WithinHalfUlp ((r.left.units - r.right.units) * gridScale) r.result

private theorem OrientationRun.Valid.error {s : Segment Int} {q : Point Int} {r : OrientationRun}
    (valid : r.Valid s q) :
    |s.orient q - r.result.units * gridScale| ≤ r.error := by
  let a := (s.upper.x - s.lower.x) * (q.y - s.lower.y) - r.left.units * gridScale
  let b := (s.upper.y - s.lower.y) * (q.x - s.lower.x) - r.right.units * gridScale
  let c := ((r.left.units - r.right.units) - r.result.units) * gridScale
  have first := roundedMul_error (roundedSub_error valid.dx) (roundedSub_error valid.qy) valid.left
  have second := roundedMul_error (roundedSub_error valid.dy) (roundedSub_error valid.qx) valid.right
  have last : |c| ≤ (r.result.ulp : Int) * gridScale := by
    rw [show c = _ from rfl, abs_mul, abs_of_pos gridScale_pos]
    exact mul_le_mul_of_nonneg_right (roundedSub_error valid.result) gridScale_pos.le
  calc
    _ = |(a - b) + c| := by congr 1; dsimp [a, b, c, Segment.orient]; ring
    _ ≤ |a - b| + |c| := abs_add_le _ _
    _ ≤ |a| + |b| + |c| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add first second) last

private theorem calculateOrientation_valid {s : Segment Int} {q : Point Int} {r : OrientationRun}
    (ran : calculateOrientation s q = some r) : r.Valid s q := by
  unfold calculateOrientation at ran
  obtain ⟨dx, hd, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨dy, he, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨qx, hx, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨qy, hy, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨left, hl, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨right, hr, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨result, hResult, same⟩ := Option.bind_eq_some_iff.mp ran
  have eq : ⟨dx, dy, qx, qy, left, right, result⟩ = r := Option.some.inj same
  subst r
  exact ⟨roundToUnits_error hd, roundToUnits_error he, roundToUnits_error hx,
    roundToUnits_error hy, roundToUnits_error hl, roundToUnits_error hr, roundToUnits_error hResult⟩

def determinantSign (x : Int) : Ordering := if 0 < x then .gt else if x < 0 then .lt else .eq

private def OrientationRun.certifiedSign (r : OrientationRun) : Option Ordering :=
  let approximation := r.result.units * gridScale
  if r.error < approximation then some .gt
  else if approximation < -r.error then some .lt else none

private theorem OrientationRun.Valid.sign {s : Segment Int} {q : Point Int} {r : OrientationRun}
    (valid : r.Valid s q) {result : Ordering} (ran : r.certifiedSign = some result) :
    result = determinantSign (s.orient q) := by
  obtain ⟨lo, hi⟩ := abs_le.mp valid.error
  unfold OrientationRun.certifiedSign at ran
  dsimp only at ran
  split at ran
  · rename_i positive
    rw [← Option.some.inj ran]
    simp [determinantSign, show 0 < s.orient q by omega]
  · split at ran
    · rename_i negative
      have lt : s.orient q < 0 := by omega
      rw [← Option.some.inj ran]
      simp [determinantSign, lt, not_lt_of_gt lt]
    · contradiction

/-- Accept a rounded determinant sign only when its error interval
excludes zero. Overflow and uncertain comparisons go to the exact path. -/
def orientationFilter (s : Segment Int) (q : Point Int) : Option Ordering :=
  (calculateOrientation s q).bind OrientationRun.certifiedSign

theorem orientationFilter_sound (s : Segment Int) (q : Point Int) {result : Ordering}
    (ran : orientationFilter s q = some result) : result = determinantSign (s.orient q) := by
  obtain ⟨r, executed, observed⟩ := Option.bind_eq_some_iff.mp ran
  exact (calculateOrientation_valid executed).sign observed

/-- Orientation of binary64 inputs with an exact dyadic fallback. -/
def orientation (s : Segment Int) (q : Point Int) : Ordering :=
  match orientationFilter s q with
  | some result => result
  | none => determinantSign (s.orient q)

theorem orientation_correct (s : Segment Int) (q : Point Int) :
    orientation s q = determinantSign (s.orient q) := by
  unfold orientation
  cases ran : orientationFilter s q with
  | none => rfl
  | some observed => exact orientationFilter_sound s q ran

private def certifyNative (fine : Int) (observed : Float) : Option Rounded := do
  let bits := observed.toBits
  let units ← decodeUnits bits
  let ulp : Nat := 2 ^ (exponentBits bits - 1)
  if 2 * |units * gridScale - fine| ≤ (ulp : Int) * gridScale then some ⟨units, ulp⟩ else none

private theorem certifyNative_error {fine : Int} {observed : Float} {r : Rounded}
    (ran : certifyNative fine observed = some r) : WithinHalfUlp fine r := by
  unfold certifyNative at ran
  obtain ⟨u, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · rename_i bound
    have eq := Option.some.inj ran
    subst r
    exact bound
  · cases ran

private def calculateNative (a b p : Point Float) (s : Segment Int) (q : Point Int) : Option OrientationRun := do
  let rawDx := b.x - a.x
  let rawDy := b.y - a.y
  let rawQx := p.x - a.x
  let rawQy := p.y - a.y
  let dx ← certifyNative ((s.upper.x - s.lower.x) * gridScale) rawDx
  let dy ← certifyNative ((s.upper.y - s.lower.y) * gridScale) rawDy
  let qx ← certifyNative ((q.x - s.lower.x) * gridScale) rawQx
  let qy ← certifyNative ((q.y - s.lower.y) * gridScale) rawQy
  let rawLeft := rawDx * rawQy
  let rawRight := rawDy * rawQx
  let left ← certifyNative (dx.units * qy.units) rawLeft
  let right ← certifyNative (dy.units * qx.units) rawRight
  let result ← certifyNative ((left.units - right.units) * gridScale) (rawLeft - rawRight)
  return ⟨dx, dy, qx, qy, left, right, result⟩

private theorem calculateNative_valid {a b p : Point Float} {s : Segment Int} {q : Point Int} {r : OrientationRun}
    (ran : calculateNative a b p s q = some r) : r.Valid s q := by
  unfold calculateNative at ran
  obtain ⟨dx, hd, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨dy, he, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨qx, hx, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨qy, hy, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨left, hl, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨right, hr, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨result, hResult, same⟩ := Option.bind_eq_some_iff.mp ran
  have eq : ⟨dx, dy, qx, qy, left, right, result⟩ = r := Option.some.inj same
  subst r
  exact ⟨certifyNative_error hd, certifyNative_error he, certifyNative_error hx,
    certifyNative_error hy, certifyNative_error hl, certifyNative_error hr, certifyNative_error hResult⟩

/-- Arithmetic on `Float` proposes the seven rounded values. Validate the
observed words against the dyadic error budget before using their sign. -/
def nativeOrientationFilter (a b p : Point Float) (s : Segment Int) (q : Point Int) : Option Ordering :=
  (calculateNative a b p s q).bind OrientationRun.certifiedSign

theorem nativeOrientationFilter_sound (a b p : Point Float) (s : Segment Int) (q : Point Int) {result : Ordering}
    (ran : nativeOrientationFilter a b p s q = some result) : result = determinantSign (s.orient q) := by
  obtain ⟨r, executed, observed⟩ := Option.bind_eq_some_iff.mp ran
  exact (calculateNative_valid executed).sign observed

/-- Native IEEE operations with verified acceptance and an exact fallback.
The proof depends on the certificates, so it makes no rounding assumption
about a particular platform's implementation of `Float`. -/
def nativeOrientation (a b p : Point Float) (s : Segment Int) (q : Point Int) : Ordering :=
  match nativeOrientationFilter a b p s q with
  | some result => result
  | none => determinantSign (s.orient q)

theorem nativeOrientation_correct (a b p : Point Float) (s : Segment Int) (q : Point Int) :
    nativeOrientation a b p s q = determinantSign (s.orient q) := by
  unfold nativeOrientation
  cases ran : nativeOrientationFilter a b p s q with
  | none => rfl
  | some observed => exact nativeOrientationFilter_sound a b p s q ran

end Seidel.IEEE.Binary64
