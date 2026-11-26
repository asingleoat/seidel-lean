import Seidel.IEEE.IntervalModel
import Batteries.Tactic.OpenPrivate

namespace Seidel.IEEE.Binary64.Interval

open Float.Model UnpackedFloat
open private packed_round_error zero_pack signedReal unpackedValue canonical Canonical
  unpack_pack_finite unpackedSpacing from Seidel.IEEE.IntervalModel

private theorem leftShift_value (m k : Nat) (e : Int) :
    ((m <<< k : Nat) : ℝ) * (2 : ℝ) ^ (e - k) = m * 2 ^ e := by
  rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  field_simp

private theorem round_error {m : Nat} (hm : m ≠ 0) (e : Int) (s : Sign) (f : Float)
    (packed : f = .ofModel (.pack (round Format.binary64 s m e))) (hf : f.isFinite) :
    |modelValue f - signedReal s ((m : ℝ) * 2 ^ e)| ≤ modelSpacing f / 2 := by
  let k := (e - Format.binary64.targetExponent (totalExponent m e)).toNat
  have hn : m <<< k ≠ 0 := by simpa using hm
  have normal (h : -1074 < e - (k : Int)) : 2 ^ 52 ≤ m <<< k := by
    have p : 52 ≤ m.log2 + k := by
      change -1074 < e - ((e - max ((m.log2 : Int) + 1 + e - 53) (-1074)).toNat : Int) at h
      change 52 ≤ m.log2 + (e - max ((m.log2 : Int) + 1 + e - 53) (-1074)).toNat
      omega
    calc
      2 ^ 52 ≤ 2 ^ (m.log2 + k) := Nat.pow_le_pow_right (by decide) p
      _ ≤ m <<< k := by
        rw [Nat.shiftLeft_eq, pow_add]
        exact Nat.mul_le_mul_right _ ((Nat.le_log2 hm).mp (Nat.le_refl _))
  have bound := packed_round_error hn normal s f packed hf
  simpa only [leftShift_value] using bound

private theorem norm_error (m e : Int) (f : Float)
    (packed : f = .ofModel (.pack (normalize Format.binary64 m e .positive))) (hf : f.isFinite) :
    |modelValue f - (m : ℝ) * 2 ^ e| ≤ modelSpacing f / 2 := by
  rcases lt_trichotomy m 0 with lt | rfl | gt
  · have eq := compare_lt_iff_lt.mpr lt
    simp only [normalize, eq] at packed
    have cast : (((-m).toNat : Nat) : ℝ) = -(m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -m)
    have bound := round_error (show (-m).toNat ≠ 0 by omega) e .negative f packed hf
    simpa only [cast, signedReal, neg_mul, neg_neg] using bound
  · subst f
    change |unpackedValue (Float.Model.pack (.zero .positive)).unpack - (0 : Int) * (2 : ℝ) ^ e| ≤
      unpackedSpacing (Float.Model.pack (.zero .positive)).unpack / 2
    rw [zero_pack]
    simp only [unpackedValue, Int.cast_zero, zero_mul, sub_zero, abs_zero, unpackedSpacing]
    positivity
  · have eq := compare_gt_iff_gt.mpr gt
    simp only [normalize, eq] at packed
    have cast : ((m.toNat : Nat) : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
    have bound := round_error (show m.toNat ≠ 0 by omega) e .positive f packed hf
    simpa only [cast, signedReal] using bound

private theorem align_value (s : Sign) (m : Nat) (e j : Int) (h : j ≤ e) (hm : 0 < m) :
    ((s.apply (decreaseExponent m e j).1 : Int) : ℝ) * 2 ^ j =
      unpackedValue (.finite s m e hm) := by
  have eq : e - ((e - j).toNat : Int) = j := by omega
  have aligned := leftShift_value m (e-j).toNat e
  rw [eq] at aligned
  cases s <;> simp only [decreaseExponent, Sign.apply, Int.cast_neg, Int.cast_natCast,
    unpackedValue, neg_mul, aligned]

private theorem packed_exact_error {u : UnpackedFloat} (canon : Canonical u) (hu : u.isFinite)
    (f : Float) (packed : f = .ofModel (.pack u)) (hf : f.isFinite) :
    |modelValue f - unpackedValue u| ≤ modelSpacing f / 2 := by
  subst f
  have h := unpack_pack_finite canon hu hf
  change |unpackedValue (Float.Model.pack u).unpack - unpackedValue u| ≤
    unpackedSpacing (Float.Model.pack u).unpack / 2
  rw [h, sub_self, abs_zero]
  cases u <;> simp only [unpackedSpacing] <;> positivity

private theorem unpacked_add_error (x y : UnpackedFloat)
    (cx : Canonical x) (cy : Canonical y) (hx : x.isFinite) (hy : y.isFinite)
    (f : Float) (packed : f = .ofModel (.pack (UnpackedFloat.add Format.binary64 x y)))
    (hf : f.isFinite) :
    |modelValue f - (unpackedValue x + unpackedValue y)| ≤ modelSpacing f / 2 := by
  cases x <;> cases y <;> simp only [UnpackedFloat.isFinite] at hx hy <;> try contradiction
  case zero.zero s t =>
    cases s <;> cases t <;> simpa only [unpackedValue, add_zero] using
      packed_exact_error (u := .zero _) trivial rfl f packed hf
  case zero.finite s t n j hn =>
    simpa only [unpackedValue, zero_add] using packed_exact_error cy rfl f packed hf
  case finite.zero s m e hm t =>
    simpa only [unpackedValue, add_zero] using packed_exact_error cx rfl f packed hf
  case finite.finite s m e hm t n j hn =>
    let v := min e j
    let a := s.apply (decreaseExponent m e v).1
    let b := t.apply (decreaseExponent n j v).1
    have h := norm_error (a+b) v f packed hf
    rw [Int.cast_add, add_mul] at h
    exact (align_value s m e v (min_le_left _ _) hm) ▸
      (align_value t n j v (min_le_right _ _) hn) ▸ h

/-- Finite native binary64 addition differs from the exact sum by at most half
the spacing of the result's binade, including cancellation and subnormal sums. -/
theorem model_add_error {a b : Float} (ha : a.isFinite) (hb : b.isFinite) (hf : (a + b).isFinite) :
    |modelValue (a + b) - (modelValue a + modelValue b)| ≤ modelSpacing (a + b) / 2 :=
  unpacked_add_error _ _ (canonical a) (canonical b) ha hb (a+b) rfl hf

private theorem unpacked_sub_eq_add_neg (x y : UnpackedFloat) :
    UnpackedFloat.sub Format.binary64 x y = UnpackedFloat.add Format.binary64 x y.neg := by
  cases x <;> cases y <;> try rfl
  case finite.finite s m e hm t n j hn =>
    have apply_neg (w : Int) : (-t).apply w = -(t.apply w) := by
      cases t <;> simp [Sign.apply]
    simp only [UnpackedFloat.sub, UnpackedFloat.add, UnpackedFloat.neg, apply_neg, sub_eq_add_neg]

private theorem neg_value (y : UnpackedFloat) : unpackedValue y.neg = -unpackedValue y := by
  cases y <;> simp [UnpackedFloat.neg, unpackedValue]
  rename_i s m e hm
  cases s <;> simp

/-- Finite native binary64 subtraction differs from the exact difference by at most half
the spacing of the result's binade. -/
theorem model_sub_error {a b : Float} (ha : a.isFinite) (hb : b.isFinite) (hf : (a - b).isFinite) :
    |modelValue (a - b) - (modelValue a - modelValue b)| ≤ modelSpacing (a - b) / 2 := by
  let y := b.toModel.unpack
  have cy : Canonical y := canonical b
  have hy : y.isFinite := hb
  have cn : Canonical y.neg := by revert cy; cases y <;> exact id
  have hn : y.neg.isFinite := by revert hy; cases y <;> exact id
  have packed : a - b = Float.ofModel (.pack (UnpackedFloat.add Format.binary64 a.toModel.unpack y.neg)) := by
    rw [← unpacked_sub_eq_add_neg]
    rfl
  have h := unpacked_add_error _ y.neg (canonical a) cn ha hn (a-b) packed hf
  rwa [neg_value, ← _root_.sub_eq_add_neg] at h

/-- Lean's native binary64 arithmetic and the adjacent-word widening operation
satisfy the rounding contract for all three interval operations. -/
theorem nativeContract : RoundingContract modelValue := by
  apply modelContract
  intro op a b i ha hb ran
  apply widen_model_encloses ran
  have finite := widen_finite ran
  cases op with
  | add => exact model_add_error ha hb finite
  | sub => exact model_sub_error ha hb finite
  | mul => exact model_mul_error ha hb finite

end Seidel.IEEE.Binary64.Interval
