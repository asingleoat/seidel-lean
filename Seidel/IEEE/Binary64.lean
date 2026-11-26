import Seidel.Geometry
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

namespace Seidel.IEEE.Binary64

/-- A binary64 bit pattern. The order of bytes on the machine does not enter
the model once the word has been read. -/
abbrev Bits := UInt64

def exponentBits (b : Bits) : Nat := (b.toNat / 2 ^ 52) % 2048

def fractionBits (b : Bits) : Nat := b.toNat % (2 ^ 52)

def signBit (b : Bits) : Bool := decide (2 ^ 63 ≤ b.toNat)

/-- Exact binary64 value on the common grid with unit `2⁻¹⁰⁷⁴`. Both zero
encodings have grid coordinate zero. The all-ones exponent covers infinities
and NaNs, which are rejected. -/
def decodeUnits (b : Bits) : Option Int :=
  let e := exponentBits b
  if e = 2047 then none
  else
    let f := fractionBits b
    let magnitude := if e = 0 then f else (2 ^ 52 + f) * 2 ^ (e - 1)
    some (if signBit b then -(magnitude : Int) else (magnitude : Int))

@[simp] theorem decodeUnits_eq_none (b : Bits) : decodeUnits b = none ↔ exponentBits b = 2047 := by
  simp [decodeUnits]

set_option exponentiation.threshold 4096 in
/-- The decoded coordinates have at most 2098 magnitude bits, including
the largest positive and negative finite values. -/
theorem decodeUnits_bound {b : Bits} {u : Int} (decoded : decodeUnits b = some u) :
    u.natAbs < 2 ^ 2098 := by
  have f := Nat.mod_lt b.toNat (by decide : 0 < 2 ^ 52)
  have e := Nat.mod_lt (b.toNat / 2 ^ 52) (by decide : 0 < 2048)
  dsimp only [decodeUnits] at decoded
  split at decoded
  · contradiction
  · rename_i finite
    have limit : exponentBits b - 1 ≤ 2045 := by
      change (b.toNat / 2 ^ 52) % 2048 ≠ 2047 at finite
      unfold exponentBits
      omega
    have fraction : fractionBits b < 2 ^ 52 := f
    have power : 2 ^ (exponentBits b - 1) ≤ (2 : Nat) ^ 2045 :=
      Nat.pow_le_pow_right (by decide) limit
    have magnitude : (if exponentBits b = 0 then fractionBits b
        else (2 ^ 52 + fractionBits b) * 2 ^ (exponentBits b - 1)) < 2 ^ 2098 := by
      split
      · exact fraction.trans (Nat.pow_lt_pow_right (by decide) (by decide))
      · rw [show (2098 : Nat) = 53 + 2045 by decide, pow_add]
        have total : 2 ^ 52 + fractionBits b < 2 ^ 53 := by
          rw [show (53 : Nat) = 52 + 1 by decide, pow_succ, Nat.mul_two]
          exact Nat.add_lt_add_left fraction _
        exact (Nat.mul_le_mul_left _ power).trans_lt
          (Nat.mul_lt_mul_of_pos_right total (Nat.pow_pos (by decide)))
    split at decoded <;> rw [← Option.some.inj decoded] <;>
      simpa only [Int.natAbs_neg, Int.natAbs_natCast] using magnitude

/-- Finite input point, expressed using raw binary64 encodings. -/
abbrev RawPoint := Point Bits

/-- Reinterpret a native point as two binary64 words. -/
def floatBits (p : Point Float) : RawPoint := ⟨p.x.toBits, p.y.toBits⟩

def decodePoint (p : RawPoint) : Option (Point Int) := do
  let x ← decodeUnits p.x
  let y ← decodeUnits p.y
  return ⟨x, y⟩

section Specification

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A single unit of the binary64 subnormal grid, in the geometric field. -/
def quantum (K : Type) [Field K] : K := ((2 : K) ^ (1074 : Nat))⁻¹

theorem quantum_pos : 0 < quantum K := inv_pos.mpr (pow_pos zero_lt_two _)

def value (K : Type) [Field K] (u : Int) : K := (u : K) * quantum K

theorem value_lt_iff (u v : Int) : value K u < value K v ↔ u < v := by
  unfold value
  rw [mul_lt_mul_iff_left₀ (quantum_pos (K := K)), Int.cast_lt]

def pointValue (K : Type) [Field K] (p : Point Int) : Point K :=
  ⟨value K p.x, value K p.y⟩

/-- The same oriented segment viewed at the exact values of its binary64
endpoints. The positive uniform scaling preserves the height order. -/
def segmentValue (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Segment Int) : Segment K :=
  ⟨pointValue K s.lower, pointValue K s.upper, (value_lt_iff (K := K) _ _).mpr s.lower_lt_upper⟩

theorem orient_scale (s : Segment Int) (q : Point Int) :
    (segmentValue K s).orient (pointValue K q) = (s.orient q : K) * (quantum K) ^ 2 := by
  simp only [Segment.orient, segmentValue, pointValue, value, Int.cast_sub, Int.cast_mul]
  ring

theorem orient_pos_iff (s : Segment Int) (q : Point Int) :
    0 < (segmentValue K s).orient (pointValue K q) ↔ 0 < s.orient q := by
  rw [orient_scale, mul_pos_iff_of_pos_right (pow_pos (quantum_pos (K := K)) _), Int.cast_pos]

theorem orient_neg_iff (s : Segment Int) (q : Point Int) :
    (segmentValue K s).orient (pointValue K q) < 0 ↔ s.orient q < 0 := by
  rw [orient_scale]
  have sign : (s.orient q : K) * quantum K ^ 2 < (0 : K) * quantum K ^ 2 ↔ (s.orient q : K) < 0 :=
    mul_lt_mul_iff_left₀ (pow_pos (quantum_pos (K := K)) _)
  simpa only [zero_mul, Int.cast_lt_zero] using sign

end Specification
end Seidel.IEEE.Binary64
