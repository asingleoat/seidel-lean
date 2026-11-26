import Std.Tactic.BVDecide
import Seidel.IEEE.Interval
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Seidel.IEEE.Binary64.Interval

open Float.Model

private noncomputable def unpackedValue : UnpackedFloat → ℝ
  | .finite .positive m e _ => (m : ℝ) * 2 ^ e
  | .finite .negative m e _ => -((m : ℝ) * 2 ^ e)
  | _ => 0

/-- Numerical interpretation of Lean's binary64 model, assigning zero to nonfinite inputs. -/
noncomputable def modelValue (a : Float) : ℝ := unpackedValue a.toModel.unpack

@[simp] theorem modelValue_zero : modelValue 0 = 0 := by rfl

@[simp] theorem modelValue_one : modelValue 1 = 1 := by
  change (4503599627370496 : ℝ) * 2 ^ (-52 : ℤ) = 1
  norm_num

@[simp] theorem modelValue_neg_one : modelValue (-1 : Float) = -1 := by
  change -((4503599627370496 : ℝ) * 2 ^ (-52 : ℤ)) = -1
  norm_num

private def Canonical : UnpackedFloat → Prop
  | .finite _ m e _ => -1074 ≤ e ∧ m < 2 ^ 53 ∧ (-1074 < e → 2 ^ 52 ≤ m)
  | _ => True

private theorem canonical (a : Float) : Canonical a.toModel.unpack := by
  unfold Float.Model.unpack UnpackedFloat.unpack
  dsimp only
  split
  · split <;> trivial
  · split
    · rename_i subnormal
      split
      · trivial
      · simp only [Canonical, subnormal, BitVec.toNat_zero, Nat.cast_zero]
        exact ⟨by decide, (BitVec.isLt _).trans (by decide), fun h => (show ¬ ((-1074 : Int) < -1074) by decide) h |> False.elim⟩
    · rename_i normal
      have pos : 0 < (UnpackedFloat.unpackExponent (spec := Format.binary64) a.toModel.toBits.toBitVec).toNat := by
        exact Nat.pos_of_ne_zero (fun h => normal (BitVec.eq_of_toNat_eq h))
      simp only [Canonical, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.one_mod,
        Nat.shiftLeft_eq, Nat.one_mul]
      have h := (UnpackedFloat.unpackMantissa (spec := Format.binary64) a.toModel.toBits.toBitVec).isLt
      change 0 < (UnpackedFloat.unpackExponent (spec := Format.binary64) _).toNat at pos
      change -1074 ≤ ((_ : Nat) : Int) - 1075 ∧ _ ∧ _
      change (UnpackedFloat.unpackMantissa (spec := Format.binary64) _).toNat < 2 ^ 52 at h
      rw [Nat.or_comm, Nat.or_two_pow_eq_add_of_lt h]
      omega

private theorem exponent_separates {a b : Nat} {i j : Int}
    (ca : -1074 ≤ i ∧ a < 2 ^ 53 ∧ (-1074 < i → 2 ^ 52 ≤ a))
    (cb : -1074 ≤ j ∧ b < 2 ^ 53 ∧ (-1074 < j → 2 ^ 52 ≤ b)) (ij : i < j) :
    (a : ℝ) * 2 ^ i < (b : ℝ) * 2 ^ j := by
  have aSmall : (a : ℝ) < 2 * b := by
    exact_mod_cast (show a < 2 * b by have := cb.2.2 (by omega); omega)
  calc
    (a : ℝ) * 2 ^ i < (2 * b) * 2 ^ i := mul_lt_mul_of_pos_right aSmall (zpow_pos (by norm_num) _)
    _ = b * 2 ^ (i+1) := by rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    _ ≤ b * 2 ^ j := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)

private theorem finiteMagnitude_lt {a b : Nat} {i j : Int}
    (ca : -1074 ≤ i ∧ a < 2 ^ 53 ∧ (-1074 < i → 2 ^ 52 ≤ a))
    (cb : -1074 ≤ j ∧ b < 2 ^ 53 ∧ (-1074 < j → 2 ^ 52 ≤ b)) :
    i < j ∨ (i = j ∧ a < b) ↔ (a : ℝ) * 2 ^ i < (b : ℝ) * 2 ^ j := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact iff_of_true (.inl lt) (exponent_separates ca cb lt)
  · simp [mul_lt_mul_iff_left₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
  · exact iff_of_false (by omega) (not_lt_of_gt (exponent_separates cb ca gt))

/-- The native comparison of finite words agrees with strict real order, including signed zeros. -/
theorem modelValue_lt {a b : Float} (ha : a.isFinite) (hb : b.isFinite) :
    a < b ↔ modelValue a < modelValue b := by
  have ca := canonical a
  have cb := canonical b
  change a.toModel.unpack.isFinite = true at ha
  change b.toModel.unpack.isFinite = true at hb
  change (a.toModel.unpack.compare b.toModel.unpack == some Ordering.lt) = true ↔
    unpackedValue a.toModel.unpack < unpackedValue b.toModel.unpack
  generalize a.toModel.unpack = x at *
  generalize b.toModel.unpack = y at *
  cases x <;> cases y <;> simp only [UnpackedFloat.isFinite] at ha hb <;> try contradiction
  case' zero.finite sx sy m e h => cases sy
  case' finite.zero sx m e h sy => cases sx
  case' finite.finite sx mx ex hx sy my ey hy => cases sx <;> cases sy
  all_goals simp_all [UnpackedFloat.compare, Canonical, unpackedValue, Ordering.then_eq_lt,
    Ordering.then_eq_gt, compare_lt_iff_lt, compare_gt_iff_gt]
  case finite.finite.negative.negative => simpa only [eq_comm (a := ex)] using finiteMagnitude_lt cb ca
  case finite.finite.positive.positive => exact finiteMagnitude_lt ca cb
  case finite.finite.negative.positive => exact lt_trans (b := (0 : ℝ)) (neg_lt_zero.mpr (by positivity)) (by positivity)
  case finite.finite.positive.negative => exact le_trans (b := (0 : ℝ)) (neg_nonpos.mpr (by positivity)) (by positivity)
  all_goals positivity

private theorem fraction_field (b : Bits) :
    (UnpackedFloat.unpackMantissa (spec := Format.binary64) b.toBitVec).toNat = fractionBits b := by
  simp [UnpackedFloat.unpackMantissa, fractionBits, Format.binary64, UInt64.toNat_toBitVec]

private theorem exponent_field (b : Bits) :
    (UnpackedFloat.unpackExponent (spec := Format.binary64) b.toBitVec).toNat = exponentBits b := by
  simp [UnpackedFloat.unpackExponent, exponentBits, Format.binary64, Nat.shiftRight_eq_div_pow,
    UInt64.toNat_toBitVec]

private theorem sign_field (b : Bits) :
    UnpackedFloat.Sign.ofBitVec (UnpackedFloat.unpackSign (spec := Format.binary64) b.toBitVec) =
      (if signBit b then .negative else .positive) := by
  have size : b.toNat < 2 ^ 64 := b.toNat_lt_size
  have eq : UnpackedFloat.unpackSign (spec := Format.binary64) b.toBitVec = 0 ↔ b.toNat < 2 ^ 63 := by
    rw [← BitVec.toNat_inj]
    simp [UnpackedFloat.unpackSign, Format.binary64, Nat.shiftRight_eq_div_pow]
    omega
  change (if UnpackedFloat.unpackSign (spec := Format.binary64) b.toBitVec = 0 then _ else _) = _
  rw [if_congr eq rfl rfl]
  simp only [signBit, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

/-- The model interpretation agrees with the original common-grid bit decoder. -/
theorem modelValue_of_decode {x : Float} {u : Int} (h : decodeUnits x.toBits = some u) :
    modelValue x = value ℝ u := by
  let b := x.toBits
  let m := UnpackedFloat.unpackMantissa (spec := Format.binary64) b.toBitVec
  let e := UnpackedFloat.unpackExponent (spec := Format.binary64) b.toBitVec
  have mf : m.toNat = fractionBits b := fraction_field _
  have ef : e.toNat = exponentBits b := exponent_field _
  have maxE : e = -1#11 ↔ exponentBits b = 2047 := by rw [← BitVec.toNat_inj, ef]; rfl
  have zeroE : e = 0 ↔ exponentBits b = 0 := by rw [← BitVec.toNat_inj, ef]; rfl
  have zeroM : m = 0 ↔ fractionBits b = 0 := by rw [← BitVec.toNat_inj, mf]; rfl
  have mantissa : (1#1 ++ m).toNat = 2 ^ 52 + fractionBits b := by
    rw [BitVec.toNat_append]
    change (2 ^ 52 ||| m.toNat) = _
    rw [Nat.or_comm, Nat.or_two_pow_eq_add_of_lt m.isLt, mf, Nat.add_comm]
  change decodeUnits b = _ at h
  dsimp only [decodeUnits] at h
  split at h
  · contradiction
  · rename_i finite
    rw [← Option.some.inj h]
    unfold modelValue Float.Model.unpack UnpackedFloat.unpack
    dsimp only
    change unpackedValue (if e = -1#11 then _ else if e = 0 then _ else _) = _
    simp only [maxE, finite, ite_false, zeroE]
    have sf := sign_field b
    have scale {e : Nat} (h : e ≠ 0) :
        (2 : ℝ) ^ ((e : Int) - 1075) = 2 ^ (e - 1) * quantum ℝ := by
      rw [show (e : Int) - 1075 = ((e-1 : Nat) : Int) + (-1074) by omega, zpow_add₀ (by norm_num)]
      simp only [zpow_natCast, zpow_neg, zpow_ofNat, quantum]
    dsimp only [b, m, e, Float.toBits] at zeroM sf ef mf mantissa
    dsimp only [b, Float.toBits]
    by_cases ze : exponentBits x.toModel.toBits = 0
    · by_cases zm : m = 0
      · have fm := zeroM.mp zm
        dsimp only [m, b, Float.toBits] at zm
        simp [ze, zm, fm, unpackedValue, value]
      · dsimp only [m, b, Float.toBits] at zm
        simp only [ze, ite_true]
        split <;> try contradiction
        by_cases sg : signBit x.toModel.toBits = true <;> simp [sg, sf, ef, mf, ze,
          unpackedValue, value, quantum, Format.exponentBias]
    · by_cases sg : signBit x.toModel.toBits = true <;> simp [ze, sf, sg, ef, mantissa, scale ze, mul_assoc,
        unpackedValue, value, Format.exponentBias]

/-- The remaining arithmetic requirement for the pinned native model. -/
def ArithmeticEnclosure : Prop :=
  ∀ (op : Op) {a b : Float} {i : Interval}, a.isFinite → b.isFinite →
    widen (op.native a b) = some i → i.Encloses modelValue (op.exact (modelValue a) (modelValue b))

theorem modelContract (h : ArithmeticEnclosure) : RoundingContract modelValue :=
  ⟨modelValue_zero, modelValue_lt, h⟩

open UnpackedFloat

/-- The guard and sticky bits describe the exact residual in half-ulp units. -/
private def residual (m : ExtendedMantissa) (v : ℝ) : Prop :=
  match m.roundBit, m.stickyBit with
  | false, false => v = m.mantissa
  | false, true => (m.mantissa : ℝ) < v ∧ v < m.mantissa + 1 / 2
  | true, false => v = m.mantissa + 1 / 2
  | true, true => (m.mantissa : ℝ) + 1 / 2 < v ∧ v < m.mantissa + 1

private theorem residual_shift {m : ExtendedMantissa} {v : ℝ} (valid : residual m v) :
    residual m.shiftRightOne (v / 2) := by
  rcases m with ⟨n, r, s⟩
  have parity := Nat.mod_lt n (by decide : 0 < 2)
  have decomp : (n : ℝ) = 2 * (n / 2 : Nat) + (n % 2 : Nat) := by
    exact_mod_cast (by omega : n = 2 * (n / 2) + n % 2)
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with eq | eq <;>
    rw [eq] at decomp <;> cases r <;> cases s <;>
    simp [residual, ExtendedMantissa.shiftRightOne, eq] at valid ⊢ <;>
    first | (constructor <;> linarith) | linarith

private theorem residual_rounded {m : ExtendedMantissa} {v : ℝ} (valid : residual m v) :
    |(m.roundedMantissa : ℝ) - v| ≤ 1 / 2 := by
  rcases m with ⟨n, r, s⟩
  have parity : (n % 2 : ℕ) = 0 ∨ n % 2 = 1 := by omega
  rcases parity with eq | eq <;> cases r <;> cases s <;>
    simp [residual, ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
      Accuracy.roundToNearestEven, eq, abs_le] at valid ⊢ <;> constructor <;> linarith

private theorem residual_shift_many (n k : Nat) :
    residual (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> k) ((n : ℝ) / 2 ^ k) := by
  induction k with
  | zero => simp [residual, ExtendedMantissa.ofMantissaAndAccuracy, HShiftRight.hShiftRight, Nat.repeat]
  | succ k ih =>
    convert residual_shift ih using 1
    · rfl
    · rw [pow_succ, div_div]

/-- Rounding a significand in the kernel's binary64 arithmetic gives an error of at most
half an ulp after any number of right shifts, including subnormal rounding. -/
theorem model_round_significand (n k : Nat) :
    |((ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> k).roundedMantissa : ℝ) -
      (n : ℝ) / 2 ^ k| ≤ 1 / 2 := residual_rounded (residual_shift_many n k)

private theorem shifted_mantissa (n k : Nat) :
    (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> k).mantissa = n / 2 ^ k := by
  induction k with
  | zero => simp [ExtendedMantissa.ofMantissaAndAccuracy, HShiftRight.hShiftRight, Nat.repeat]
  | succ k ih =>
    change (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> k).mantissa / 2 = _
    rw [ih, Nat.div_div_eq_div_mul, pow_succ]

private theorem rounded_le_succ (m : ExtendedMantissa) : m.roundedMantissa ≤ m.mantissa + 1 := by
  unfold ExtendedMantissa.roundedMantissa
  cases m.accuracy <;> simp [Accuracy.roundToNearestEven]
  rename_i c
  cases c <;> simp
  omega

private def shiftCount (n : Nat) (e : Int) :=
  (Format.binary64.targetExponent (totalExponent n e) - e).toNat

private theorem first_round_fits (n : Nat) (e : Int) :
    (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> shiftCount n e).roundedMantissa ≤ 2 ^ 53 := by
  have kBound : n.log2 < 53 + shiftCount n e := by
    unfold shiftCount Format.targetExponent totalExponent
    change n.log2 < 53 + (max (↑n.log2 + 1 + e - 53) (-1074) - e).toNat
    omega
  have scaled : n < 2 ^ (53 + shiftCount n e) := by
    by_cases h : n = 0
    · subst n; exact Nat.pow_pos (by decide)
    exact (Nat.log2_lt h).mp kBound
  rw [pow_add] at scaled
  have := rounded_le_succ (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> shiftCount n e)
  rw [shifted_mantissa] at this
  exact this.trans ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr scaled)

private theorem adjustedExponent_min (n : Nat) (e : Int) :
    -1074 ≤ e + shiftCount n e := by
  unfold shiftCount Format.targetExponent
  change -1074 ≤ e + ((max _ (-1074) - e).toNat : Int)
  omega

private theorem second_shift_exact (n : Nat) (e : Int) (nfits : n ≤ 2 ^ 53) (emin : -1074 ≤ e) :
    (shiftToTargetExponent Format.binary64 n e .exact).1.mantissa *
      (2 : ℝ) ^ (shiftToTargetExponent Format.binary64 n e .exact).2 = (n : ℝ) * 2 ^ e := by
  have eq : shiftToTargetExponent Format.binary64 n e .exact =
    (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> shiftCount n e, e + shiftCount n e) := rfl
  rw [eq]
  simp only [shifted_mantissa]
  by_cases carry : n = 2 ^ 53
  · subst n
    have shift : shiftCount (2 ^ 53) e = 1 := by
      change (max (53 + 1 + e - 53) (-1074) - e).toNat = 1
      omega
    rw [shift, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
    ring
  · have lg : n.log2 ≤ 52 := by
      by_cases z : n = 0
      · simp [z]
      have : n.log2 < 53 := (Nat.log2_lt z).mpr (by omega)
      omega
    have shift : shiftCount n e = 0 := by
      change (max (↑n.log2 + 1 + e - 53) (-1074) - e).toNat = 0
      omega
    simp [shift]

private def signedReal (s : Sign) (v : ℝ) := match s with
  | .positive => v
  | .negative => -v

private theorem unpacked_round_value (s : Sign) (n : Nat) (e : Int) :
    unpackedValue (roundWithAccuracy Format.binary64 s n e .exact) =
      signedReal s (((ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> shiftCount n e).roundedMantissa : ℝ) *
        (2 : ℝ) ^ (e + shiftCount n e)) := by
  let r := (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> shiftCount n e).roundedMantissa
  let e' := e + shiftCount n e
  let out := shiftToTargetExponent Format.binary64 r e' .exact
  have same : (out.1.mantissa : ℝ) * 2 ^ out.2 = (r : ℝ) * 2 ^ e' :=
    second_shift_exact r e' (first_round_fits n e) (adjustedExponent_min n e)
  change unpackedValue (if h : out.1.mantissa = 0 then .zero s else .finite s out.1.mantissa out.2 _) =
    signedReal s ((r : ℝ) * 2 ^ e')
  split
  · rename_i zero
    rw [zero, Nat.cast_zero, zero_mul] at same
    cases s <;> simp [signedReal, unpackedValue, ← same]
  · cases s <;> simp [signedReal, unpackedValue, same]

/-- Before packing or overflow, the kernel's full round-to-nearest routine changes
the exact value by at most half the spacing of its first rounded significand. The
second shift after a carry preserves the rounded value exactly. -/
theorem model_roundWithAccuracy_error (s : Sign) (n : Nat) (e : Int) :
    |unpackedValue (roundWithAccuracy Format.binary64 s n e .exact) -
      signedReal s ((n : ℝ) * 2 ^ e)| ≤ (2 : ℝ) ^ (e + shiftCount n e) / 2 := by
  let k := shiftCount n e
  let r := (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> k).roundedMantissa
  let scale := (2 : ℝ) ^ (e + k)
  have eq : (n : ℝ) / 2 ^ k * scale = (n : ℝ) * 2 ^ e := by
    dsimp [scale]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [zpow_natCast]
    field_simp
  have bound := mul_le_mul_of_nonneg_right (model_round_significand n k)
    (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (e + k)))
  change |(r : ℝ) - (n : ℝ) / 2 ^ k| * scale ≤ _ at bound
  rw [← abs_of_pos (a := scale) (zpow_pos (by norm_num) _), ← abs_mul, sub_mul, eq] at bound
  rw [unpacked_round_value]
  change |signedReal s ((r : ℝ) * scale) - signedReal s ((n : ℝ) * 2 ^ e)| ≤ scale / 2
  have finish : |(r : ℝ) * scale - (n : ℝ) * 2 ^ e| ≤ scale / 2 := by
    simpa only [scale, div_eq_mul_inv, one_mul, mul_comm] using bound
  cases s with
  | positive => exact finish
  | negative =>
    change |-((r : ℝ) * scale) - -((n : ℝ) * 2 ^ e)| ≤ _
    rw [show -((r : ℝ) * scale) - -((n : ℝ) * 2 ^ e) = -((r : ℝ) * scale - (n : ℝ) * 2 ^ e) by ring, abs_neg]
    exact finish

private theorem le_rounded (m : ExtendedMantissa) : m.mantissa ≤ m.roundedMantissa := by
  unfold ExtendedMantissa.roundedMantissa
  cases m.accuracy <;> simp [Accuracy.roundToNearestEven]
  rename_i c
  cases c <;> simp

private theorem first_round_normal {n : Nat} {e : Int} (hn : n ≠ 0)
    (normal : -1074 < e → 2 ^ 52 ≤ n) (large : -1074 < e + shiftCount n e) :
    2 ^ 52 ≤ (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> shiftCount n e).roundedMantissa := by
  refine le_trans ?_ (le_rounded _)
  rw [shifted_mantissa]
  by_cases noShift : shiftCount n e = 0
  · simpa [noShift] using normal (by simpa [noShift] using large)
  · apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    rw [← pow_add]
    apply (Nat.le_log2 hn).mp
    change 52 + (max (↑n.log2 + 1 + e - 53) (-1074) - e).toNat ≤ n.log2
    change (max (↑n.log2 + 1 + e - 53) (-1074) - e).toNat ≠ 0 at noShift
    change -1074 < e + ((max (↑n.log2 + 1 + e - 53) (-1074) - e).toNat : Int) at large
    omega

private theorem roundedCanonical {n : Nat} {e : Int} (hn : n ≠ 0)
    (normal : -1074 < e → 2 ^ 52 ≤ n) (s : Sign) :
    Canonical (roundWithAccuracy Format.binary64 s n e .exact) := by
  let r := (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> shiftCount n e).roundedMantissa
  let e' := e + shiftCount n e
  have fit : r ≤ 2 ^ 53 := first_round_fits n e
  have emin : -1074 ≤ e' := adjustedExponent_min n e
  have big : -1074 < e' → 2 ^ 52 ≤ r := first_round_normal hn normal
  let out := shiftToTargetExponent Format.binary64 r e' .exact
  change Canonical (if h : out.1.mantissa = 0 then .zero s else .finite s out.1.mantissa out.2 _)
  split
  · trivial
  · change -1074 ≤ out.2 ∧ out.1.mantissa < 2 ^ 53 ∧ (-1074 < out.2 → 2 ^ 52 ≤ out.1.mantissa)
    change -1074 ≤ e' + shiftCount r e' ∧ _ ∧ _
    change -1074 ≤ e' + shiftCount r e' ∧
      (ExtendedMantissa.ofMantissaAndAccuracy r .exact >>> shiftCount r e').mantissa < 2 ^ 53 ∧
      (-1074 < e' + shiftCount r e' → 2 ^ 52 ≤ (ExtendedMantissa.ofMantissaAndAccuracy r .exact >>> shiftCount r e').mantissa)
    rw [shifted_mantissa]
    by_cases carry : r = 2 ^ 53
    · have shift : shiftCount r e' = 1 := by
        rw [carry]
        change (max (53 + 1 + e' - 53) (-1074) - e').toNat = 1
        omega
      rw [shift, carry]
      norm_num
      omega
    · have lg : r.log2 ≤ 52 := by
        by_cases z : r = 0
        · simp [z]
        have : r.log2 < 53 := (Nat.log2_lt z).mpr (by omega)
        omega
      have shift : shiftCount r e' = 0 := by
        change (max (↑r.log2 + 1 + e' - 53) (-1074) - e').toNat = 0
        omega
      simpa [shift] using And.intro emin (And.intro (show r < 2 ^ 53 by omega) big)

private theorem sign_pack (s : Sign) (e : BitVec 11) (m : BitVec 52) :
    Sign.ofBitVec (unpackSign (packComponents Format.binary64 s e m)) = s := by
  cases s <;> simp [unpackSign, packComponents, Sign.ofBitVec, Sign.toBitVec,
    Format.binary64] <;> bv_decide

private theorem unpack_components (s : Sign) (e : BitVec 11) (m : BitVec 52) :
    unpack Format.binary64 (packComponents Format.binary64 s e m) =
      (if e = -1#11 then if m = 0 then .infinity s else .notANumber
       else if e = 0 then if h : m = 0 then .zero s else
         .finite s m.toNat (e.toNat - 1075 + 1) (Nat.pos_of_ne_zero (fun eq => h (BitVec.eq_of_toNat_eq eq)))
       else .finite s (1#1 ++ m).toNat (e.toNat - 1075) (by
         rw [BitVec.toNat_append, Nat.or_comm]
         change 0 < m.toNat ||| 2 ^ 52
         rw [Nat.or_two_pow_eq_add_of_lt m.isLt]; omega)) := by
  unfold UnpackedFloat.unpack
  simp only [unpackMantissa_packComponents, unpackExponent_packComponents, sign_pack]
  rfl

private theorem unpack_pack_finite {u : UnpackedFloat} (canon : Canonical u) (uf : u.isFinite)
    (finite : ((Float.Model.pack u).unpack).isFinite) : (Float.Model.pack u).unpack = u := by
  change unpack Format.binary64 (pack Format.binary64 u) = _
  change (unpack Format.binary64 (pack Format.binary64 u)).isFinite = true at finite
  cases u with
  | notANumber | infinity => contradiction
  | zero s => simp [UnpackedFloat.pack, packedZero, unpack_components]
  | finite s n e hp =>
    obtain ⟨emin, fit, normal⟩ := canon
    let biased := (e + 1023 + 52).toNat
    have posb : 0 < biased := by dsimp [biased]; omega
    have eqb : (biased : Int) = e + 1075 := by dsimp [biased]; omega
    by_cases overflow : 2 ^ 11 ≤ biased + 1
    · have packed : pack Format.binary64 (.finite s n e hp) = packedInfinity Format.binary64 s := by
        change (if 2 ^ 11 ≤ biased + 1 then _ else _) = _
        rw [ite_eq_left overflow]
      simp [packed, packedInfinity, unpack_components, UnpackedFloat.isFinite] at finite
    · have smallB : biased < 2 ^ 11 := by omega
      have BEq : (BitVec.ofNat 11 biased).toNat = biased := by change biased % 2 ^ 11 = biased; exact Nat.mod_eq_of_lt smallB
      have normExp : BitVec.ofNat 11 biased ≠ -1#11 := by
        intro eq
        have hh := congrArg BitVec.toNat eq
        rw [BEq] at hh
        change biased = 2047 at hh
        omega
      have nz : BitVec.ofNat 11 biased ≠ 0 := by
        intro eq
        have hh := congrArg BitVec.toNat eq
        rw [BEq] at hh
        exact (Nat.ne_of_gt posb) hh
      by_cases hidden : 2 ^ 52 ≤ n
      · have lg : n.log2 = 52 := by
          have low := (Nat.le_log2 (by omega : n ≠ 0)).mpr hidden
          have high := (Nat.log2_lt (by omega : n ≠ 0)).mpr fit
          omega
        have packed : pack Format.binary64 (.finite s n e hp) =
            packComponents Format.binary64 s (BitVec.ofNat 11 biased) (BitVec.ofNat 52 n) := by
          change (if 2 ^ 11 ≤ biased + 1 then _ else if n.log2 + 1 = 53 then _ else _) = _
          rw [ite_eq_right overflow, lg]
          rfl
        rw [packed, unpack_components]
        simp only [normExp, nz, ite_false, BEq, eqb, add_sub_cancel_right]
        congr 1
        rw [BitVec.toNat_append, Nat.or_comm]
        change n % 2 ^ 52 ||| 2 ^ 52 = n
        rw [Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by decide))]
        omega
      · have sm : n < 2 ^ 52 := by omega
        have lg : n.log2 < 52 := (Nat.log2_lt (by omega)).mpr sm
        have eMin : e = -1074 := by by_contra h; exact hidden (normal (by omega))
        have packed : pack Format.binary64 (.finite s n e hp) =
            packComponents Format.binary64 s 0 (BitVec.ofNat 52 n) := by
          change (if 2 ^ 11 ≤ biased + 1 then _ else if n.log2 + 1 = 53 then _ else _) = _
          rw [ite_eq_right overflow, ite_eq_right (by omega)]
          rfl
        have nzi : BitVec.ofNat 52 n ≠ 0 := by
          intro eq
          have hh := congrArg BitVec.toNat eq
          change n % 2 ^ 52 = 0 at hh
          rw [Nat.mod_eq_of_lt sm] at hh
          omega
        rw [packed, unpack_components]
        simp only [show (0 : BitVec 11) ≠ -1#11 by decide, ite_false, ite_true, dite_eq_right nzi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sm]
        subst e
        rfl

private noncomputable def unpackedSpacing : UnpackedFloat → ℝ
  | .finite _ _ e _ => 2 ^ e
  | _ => 2 ^ (-1074 : Int)

/-- The binade spacing represented by a word, with subnormal spacing for either zero. -/
noncomputable def modelSpacing (x : Float) : ℝ := unpackedSpacing x.toModel.unpack

private theorem roundedSpacing {n : Nat} {e : Int} (hn : n ≠ 0) (normal : -1074 < e → 2 ^ 52 ≤ n)
    (s : Sign) : (2 : ℝ) ^ (e + shiftCount n e) ≤
      unpackedSpacing (roundWithAccuracy Format.binary64 s n e .exact) := by
  let r := (ExtendedMantissa.ofMantissaAndAccuracy n .exact >>> shiftCount n e).roundedMantissa
  let e' := e + shiftCount n e
  let out := shiftToTargetExponent Format.binary64 r e' .exact
  change (2 : ℝ) ^ e' ≤ unpackedSpacing (if h : out.1.mantissa = 0 then .zero s else .finite s out.1.mantissa out.2 _)
  split
  · rename_i zero
    apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    by_contra! above
    have big : 2 ^ 52 ≤ r := first_round_normal hn normal above
    have eq : (out.1.mantissa : ℝ) * 2 ^ out.2 = (r : ℝ) * 2 ^ e' :=
      second_shift_exact r e' (first_round_fits n e) (adjustedExponent_min n e)
    rw [zero, Nat.cast_zero, zero_mul] at eq
    have rpos : 0 < r := by omega
    exact (ne_of_gt (show 0 < (r : ℝ) * 2 ^ e' by positivity)) eq.symm
  · apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    change e' ≤ e' + ((shiftCount r e' : Nat) : Int)
    omega

private theorem packed_round_error {n : Nat} {e : Int} (hn : n ≠ 0) (normal : -1074 < e → 2 ^ 52 ≤ n)
    (s : Sign) (f : Float) (packed : f = .ofModel (.pack (roundWithAccuracy Format.binary64 s n e .exact)))
    (finite : f.isFinite) :
    |modelValue f - signedReal s ((n : ℝ) * 2 ^ e)| ≤ modelSpacing f / 2 := by
  let u := roundWithAccuracy Format.binary64 s n e .exact
  have finiteU : u.isFinite := by
    dsimp [u, roundWithAccuracy]
    split <;> rfl
  subst f
  have unpacked := unpack_pack_finite (roundedCanonical hn normal s) finiteU finite
  change |unpackedValue (Float.Model.pack u).unpack - _| ≤ unpackedSpacing (Float.Model.pack u).unpack / 2
  rw [unpacked]
  exact (model_roundWithAccuracy_error s n e).trans (by linarith [roundedSpacing hn normal s])

private theorem zero_pack (s : Sign) : (Float.Model.pack (.zero s)).unpack = .zero s := by
  change unpack Format.binary64 (packedZero Format.binary64 s) = _
  simp [packedZero, unpack_components]

/-- A finite native multiplication result differs from the exact real product by at most
half the spacing of its own binade. This also covers gradual underflow to signed zero. -/
theorem model_mul_error {a b : Float} (ha : a.isFinite) (hb : b.isFinite) (hf : (a * b).isFinite) :
    |modelValue (a * b) - modelValue a * modelValue b| ≤ modelSpacing (a * b) / 2 := by
  have ca := canonical a
  have cb := canonical b
  change a.toModel.unpack.isFinite = true at ha
  change b.toModel.unpack.isFinite = true at hb
  let f := a * b
  have packed : f = .ofModel (.pack (UnpackedFloat.mul Format.binary64 a.toModel.unpack b.toModel.unpack)) := rfl
  change |modelValue f - unpackedValue a.toModel.unpack * unpackedValue b.toModel.unpack| ≤ modelSpacing f / 2
  generalize a.toModel.unpack = x at ca ha packed ⊢
  generalize b.toModel.unpack = y at cb hb packed ⊢
  cases x <;> cases y <;> simp only [UnpackedFloat.isFinite] at ha hb <;> try contradiction
  case finite.finite s m e hm t n j hn =>
    have normal : -1074 < e + j → 2 ^ 52 ≤ m * n := by
      intro above
      rcases ca with ⟨_, _, l⟩
      rcases cb with ⟨_, _, r⟩
      by_cases xe : -1074 < e
      · exact (l xe).trans (Nat.le_mul_of_pos_right _ hn)
      · exact (r (by omega)).trans (Nat.le_mul_of_pos_left _ hm)
    have bound := packed_round_error (Nat.mul_ne_zero (Nat.ne_of_gt hm) (Nat.ne_of_gt hn))
      normal (s * t) f packed hf
    have signs : signedReal (s * t) (((m * n : Nat) : ℝ) * 2 ^ (e+j)) =
        unpackedValue (.finite s m e hm) * unpackedValue (.finite t n j hn) := by
      cases s <;> cases t <;>
        simp only [signedReal, unpackedValue,
          Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] <;> ring
    rw [← signs]
    exact bound
  all_goals rw [packed]
  all_goals simp only [UnpackedFloat.mul, modelValue, modelSpacing, zero_pack, unpackedValue,
    zero_mul, mul_zero, sub_zero, abs_zero, unpackedSpacing]
  all_goals positivity

private def wordMag (n : Nat) : Nat :=
  if n / 2 ^ 52 = 0 then n % 2 ^ 52 else (2 ^ 52 + n % 2 ^ 52) * 2 ^ (n / 2 ^ 52 - 1)

private def wordGap (n : Nat) : Nat := 2 ^ (n / 2 ^ 52 - 1)

private def magBits (b : Bits) : Nat := b.toNat % 2 ^ 63

private def signedUnits (b : Bits) : Int :=
  if signBit b then -(wordMag (magBits b) : Int) else wordMag (magBits b)

private theorem magFields (b : Bits) :
    magBits b / 2 ^ 52 = exponentBits b ∧ magBits b % 2 ^ 52 = fractionBits b := by
  unfold magBits exponentBits fractionBits
  omega

private theorem decode_signed {b : Bits} (fin : exponentBits b ≠ 2047) :
    decodeUnits b = some (signedUnits b) := by
  simp only [decodeUnits, fin, ite_false, signedUnits, wordMag, (magFields b).1, (magFields b).2]

private theorem unpack_finite_iff (b : Bits) :
    (UnpackedFloat.unpack Format.binary64 b.toBitVec).isFinite = true ↔ exponentBits b ≠ 2047 := by
  let e := unpackExponent (spec := Format.binary64) b.toBitVec
  have eq : e = -1#11 ↔ exponentBits b = 2047 := by rw [← BitVec.toNat_inj, exponent_field]; rfl
  unfold UnpackedFloat.unpack
  dsimp only
  split
  · rename_i h
    have bad := eq.mp h
    split <;> simp [UnpackedFloat.isFinite, bad]
  · rename_i h
    have good := mt eq.mpr h
    split
    · split <;> simp [UnpackedFloat.isFinite, good]
    · simp [UnpackedFloat.isFinite, good]

private theorem finite_raw {b : Bits} (h : (Float.ofBits b).isFinite) :
    (UnpackedFloat.unpack Format.binary64 b.toBitVec).isFinite := by
  let u := UnpackedFloat.unpack Format.binary64 b.toBitVec
  change u.isFinite
  change (Float.Model.pack u).unpack.isFinite = true at h
  cases hu : u with
  | finite | zero => rfl
  | notANumber =>
    rw [hu] at h
    change (UnpackedFloat.unpack Format.binary64 (packedNaN Format.binary64)).isFinite = true at h
    simp [packedNaN, unpack_components, UnpackedFloat.isFinite] at h
  | infinity s =>
    rw [hu] at h
    change (UnpackedFloat.unpack Format.binary64 (packedInfinity Format.binary64 s)).isFinite = true at h
    simp [packedInfinity, unpack_components, UnpackedFloat.isFinite] at h

private theorem value_ofBits {b : Bits} (h : (Float.ofBits b).isFinite) :
    modelValue (Float.ofBits b) = value ℝ (signedUnits b) := by
  have rawFinite := finite_raw h
  have good := (unpack_finite_iff b).mp rawFinite
  have valid : Format.binary64.Valid b.toBitVec := by
    refine ⟨fun he _ => False.elim (good ?_)⟩
    rw [← exponent_field]
    exact congrArg BitVec.toNat he
  let x := Float.ofModel ⟨b, valid⟩
  have unpacked := unpack_pack_finite (canonical x) rawFinite h
  have hx : modelValue x = _ := modelValue_of_decode (x := x) (decode_signed good)
  exact (congrArg unpackedValue unpacked).trans hx

private theorem wordMag_succ (n : Nat) : wordMag (n+1) = wordMag n + wordGap n := by
  let B := 2 ^ 52
  let e := n / B
  let f := n % B
  have splitn : B * e + f = n := Nat.div_add_mod _ _
  have fits : f < B := Nat.mod_lt _ (by decide)
  have bigB : B = 4503599627370496 := by decide
  change (if (n+1) / B = 0 then (n+1) % B else
      (B + (n+1)%B) * 2 ^ ((n+1)/B - 1)) =
    (if e = 0 then f else (B+f) * 2 ^ (e-1)) + 2 ^ (e-1)
  by_cases carry : f+1 = B
  · have exp : (n+1)/B = e+1 := by
      dsimp [e, f, B] at *; omega
    have frac : (n+1)%B = 0 := by
      dsimp [e, f, B] at *; omega
    rw [exp, frac]
    simp only [Nat.add_one_ne_zero, ite_false, add_zero, Nat.add_sub_cancel]
    by_cases zero : e = 0
    · simp [zero, carry]
    · have power : (2 : Nat) ^ e = 2 ^ (e-1) * 2 := by
        convert pow_succ 2 (e-1) using 2; omega
      rw [ite_eq_right zero, power]
      rw [← Nat.add_one_mul]
      rw [show B + f + 1 = B * 2 by omega]
      ring
  · have exp : (n+1)/B = e := by dsimp [e, f, B] at *; omega
    have frac : (n+1)%B = f+1 := by dsimp [e, f, B] at *; omega
    rw [exp, frac]
    by_cases z : e = 0
    · simp [z]
    · simp only [z, ite_false]
      ring

private theorem wordGap_pos (n : Nat) : 0 < wordGap n := Nat.pow_pos (by decide)

private theorem gap_succ_le (n : Nat) : wordGap (n + 1) ≤ 2 * wordGap n := by
  unfold wordGap
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

private def wordAt (neg : Bool) (n : Nat) : Bits :=
  (if neg then 2 ^ 63 + n else n).toUInt64

private theorem wordAt_nat {n : Nat} (small : n < 2 ^ 63) (neg : Bool) :
    (wordAt neg n).toNat = if neg then 2 ^ 63 + n else n := by
  cases neg <;> simp [wordAt, UInt64.toNat_ofNat] <;> omega

private theorem magAt {n : Nat} (small : n < 2 ^ 63) (neg : Bool) : magBits (wordAt neg n) = n := by
  rw [magBits, wordAt_nat small]
  cases neg <;> simp <;> omega

private theorem signedAt {n : Nat} (small : n < 2 ^ 63) (neg : Bool) :
    signedUnits (wordAt neg n) = (if neg then -(wordMag n : Int) else wordMag n) := by
  rw [signedUnits, magAt small, signBit, wordAt_nat small]
  cases neg <;> simp; omega

private theorem word_repr (b : Bits) : wordAt (signBit b) (magBits b) = b := by
  have small : magBits b < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have fit : b.toNat < 2 ^ 64 := b.toNat_lt_size
  apply UInt64.toNat_inj.mp
  rw [wordAt_nat small, signBit, magBits]
  simp only [decide_eq_true_eq]
  split <;> omega

private def upWord (b : Bits) : Bits :=
  if b == 0x8000000000000000 then 1 else if b < 0x8000000000000000 then b+1 else b-1

private def downWord (b : Bits) : Bits :=
  if b == 0 then 0x8000000000000001 else if b < 0x8000000000000000 then b-1 else b+1

private theorem adjacent_zero_words (s : Bool) :
    upWord (wordAt s 0) = wordAt false 1 ∧ downWord (wordAt s 0) = wordAt true 1 := by
  cases s <;> decide

private theorem adjacent_succ_words {n : Nat} (fit : n+2 < 2 ^ 63) (s : Bool) :
    upWord (wordAt s (n+1)) = (if s then wordAt true n else wordAt false (n+2)) ∧
    downWord (wordAt s (n+1)) = (if s then wordAt true (n+2) else wordAt false n) := by
  have small : n+1 < 2 ^ 63 := by omega
  have hi := wordAt_nat small s
  have neq0 : wordAt s (n+1) ≠ 0 := by
    intro h; rw [h] at hi; cases s <;> simp at hi
  have neqNeg0 : wordAt s (n+1) ≠ 0x8000000000000000 := by
    intro h; rw [h] at hi; cases s <;> simp at hi; omega
  have side : wordAt s (n+1) < 0x8000000000000000 ↔ s = false := by
    rw [UInt64.lt_iff_toNat_lt, hi]
    cases s <;> simp; omega
  simp only [upWord, downWord, beq_iff_eq, neq0, neqNeg0, ite_false, side]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.true_eq] <;> constructor
  all_goals apply UInt64.toNat_inj.mp
  all_goals simp only [UInt64.toNat_add, UInt64.toNat_sub, wordAt_nat small, wordAt_nat fit,
    wordAt_nat (show n < 2 ^ 63 by omega), Bool.false_eq_true, ite_false, ite_true, show (1 : UInt64).toNat = 1 by decide]
  all_goals omega

private theorem adjacent_grid (b : Bits) (finite : exponentBits b ≠ 2047) :
    (wordGap (magBits b) : Int) ≤ 2 * (signedUnits (upWord b) - signedUnits b) ∧
    (wordGap (magBits b) : Int) ≤ 2 * (signedUnits b - signedUnits (downWord b)) := by
  have expBound := (magFields b).1
  have expLt : exponentBits b < 2048 := Nat.mod_lt _ (by decide)
  have room : magBits b + 1 < 2 ^ 63 := by omega
  generalize mag : magBits b = n at room
  generalize sign : signBit b = s
  have repr : b = wordAt s n := by simpa [← mag, ← sign] using (word_repr b).symm
  rw [repr]
  cases n with
  | zero =>
    rcases adjacent_zero_words s with ⟨up, down⟩
    rw [up, down, signedAt (by decide), signedAt (by decide), signedAt (by decide)]
    cases s <;> decide
  | succ n =>
    rcases adjacent_succ_words room s with ⟨up, down⟩
    rw [up, down]
    have left := wordMag_succ n
    have right := wordMag_succ (n+1)
    have growth := gap_succ_le n
    have positive := wordGap_pos (n+1)
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, signedAt (show n < 2 ^ 63 by omega),
      signedAt (show n+1 < 2 ^ 63 by omega), signedAt room] <;> omega

private theorem spacing_grid {x : Float} (finite : x.isFinite) :
    modelSpacing x = value ℝ (wordGap (magBits x.toBits)) := by
  let b := x.toBits
  let e := unpackExponent (spec := Format.binary64) b.toBitVec
  have exp := exponent_field b
  have good := (unpack_finite_iff b).mp finite
  have neMax : e ≠ -1#11 := fun h => good (exp.symm.trans (congrArg BitVec.toNat h))
  have zeroE : e = 0 ↔ exponentBits b = 0 := by rw [← BitVec.toNat_inj, exp]; rfl
  rw [wordGap, (magFields _).1]
  change unpackedSpacing (UnpackedFloat.unpack Format.binary64 b.toBitVec) = value ℝ _
  unfold UnpackedFloat.unpack
  dsimp only
  change unpackedSpacing (if e = -1#11 then _ else if e = 0 then _ else _) = value ℝ _
  simp only [neMax, zeroE, ite_false]
  by_cases zero : exponentBits b = 0
  · simp only [zero, ite_true]
    split <;> simp only [unpackedSpacing, exp, zero] <;>
      change (2 : ℝ) ^ (-1074 : Int) = value ℝ ((2 ^ (exponentBits b -1) : Nat) : Int) <;>
      simp [zero, value, quantum]
  · simp only [zero, ite_false, unpackedSpacing, exp]
    change (2 : ℝ) ^ ((exponentBits b : Int) - 1075) = value ℝ ((2 ^ (exponentBits b -1) : Nat) : Int)
    rw [show (exponentBits b : Int) - 1075 = ((exponentBits b-1 : Nat) : Int) + (-1074) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp [value, quantum]

theorem widen_finite {x : Float} {i : Interval} (ran : widen x = some i) : x.isFinite := by
  obtain ⟨_, center, _⟩ := Option.bind_eq_some_iff.mp ran
  unfold point at center
  split at center
  · assumption
  · contradiction

open private adjacentUp adjacentDown from Seidel.IEEE.Interval

/-- The widened finite native word covers any real value within half its binade spacing.
This holds on both sides of a power of two and at either signed zero. -/
theorem widen_model_encloses {x : Float} {i : Interval} {r : ℝ}
    (ran : widen x = some i) (err : |modelValue x - r| ≤ modelSpacing x / 2) :
    i.Encloses modelValue r := by
  obtain ⟨center, hc, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨lo, hlo, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨hi, hhi, rest⟩ := Option.bind_eq_some_iff.mp rest
  unfold point at hc hlo hhi
  split at hc <;> try contradiction
  rename_i cx
  split at hlo <;> try contradiction
  rename_i cl
  split at hhi <;> try contradiction
  rename_i ch
  cases hlo
  cases hhi
  cases rest
  let b := x.toBits
  have good := (unpack_finite_iff b).mp cx
  obtain ⟨up, down⟩ := adjacent_grid b good
  have centerValue := modelValue_of_decode (x := x) (decode_signed good)
  have downValue := value_ofBits (b := downWord b) cl
  have upValue := value_ofBits (b := upWord b) ch
  change modelValue (Float.ofBits (downWord b)) ≤ r ∧ r ≤ modelValue (Float.ofBits (upWord b))
  rw [downValue, upValue]
  rw [spacing_grid cx, centerValue] at err
  change |value ℝ (signedUnits b) - r| ≤ value ℝ (wordGap (magBits b)) / 2 at err
  obtain ⟨elo, ehi⟩ := abs_le.mp err
  have qpos := (quantum_pos (K := ℝ)).le
  have realUp : (wordGap (magBits b) : ℝ) ≤
      2 * ((signedUnits (upWord b) : ℝ) - (signedUnits b : ℝ)) := by exact_mod_cast up
  have realDown : (wordGap (magBits b) : ℝ) ≤
      2 * ((signedUnits b : ℝ) - (signedUnits (downWord b) : ℝ)) := by exact_mod_cast down
  have upper := mul_le_mul_of_nonneg_right realUp qpos
  have lower := mul_le_mul_of_nonneg_right realDown qpos
  simp only [value, Int.cast_natCast] at elo ehi ⊢
  constructor <;> linarith

end Seidel.IEEE.Binary64.Interval
