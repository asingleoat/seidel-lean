import Seidel.IEEE.Binary64

namespace Seidel.IEEE.Binary64

private def magnitude (b : Bits) : Nat :=
  if exponentBits b = 0 then fractionBits b else (2 ^ 52 + fractionBits b) * 2 ^ (exponentBits b - 1)

private theorem fraction_lt (b : Bits) : fractionBits b < 2 ^ 52 := Nat.mod_lt _ (by decide)

private theorem magnitude_lt (b : Bits) : magnitude b < 2 ^ 52 * 2 ^ exponentBits b := by
  unfold magnitude
  split
  · rename_i zero
    simpa [zero] using fraction_lt b
  · rename_i nonzero
    have pow : (2 : Nat) ^ exponentBits b = 2 ^ (exponentBits b - 1) * 2 :=
      (congrArg (fun e : Nat => (2 : Nat) ^ e) (show exponentBits b = (exponentBits b - 1) + 1 by omega)).trans
        (pow_succ _ _)
    have move : 2 ^ 52 * 2 ^ exponentBits b = (2 ^ 52 + 2 ^ 52) * 2 ^ (exponentBits b - 1) := by
      rw [pow]
      ring
    rw [move]
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (fraction_lt b) _) (Nat.pow_pos (by decide))

private theorem le_magnitude (b : Bits) (nonzero : exponentBits b ≠ 0) :
    2 ^ 52 * 2 ^ (exponentBits b - 1) ≤ magnitude b := by
  simp only [magnitude, nonzero, ite_false]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

private theorem magnitude_fields {a b : Bits} (h : magnitude a = magnitude b) :
    exponentBits a = exponentBits b ∧ fractionBits a = fractionBits b := by
  have lt_of_exponent {x y : Bits} (h : exponentBits x < exponentBits y) : magnitude x < magnitude y :=
    (magnitude_lt x).trans_le <| (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (show exponentBits x ≤ exponentBits y - 1 by omega))).trans
        (le_magnitude y (by omega))
  have exp : exponentBits a = exponentBits b := by
    rcases lt_trichotomy (exponentBits a) (exponentBits b) with lo | eq | hi
    · exact (ne_of_lt (lt_of_exponent lo) h).elim
    · exact eq
    · exact (ne_of_lt (lt_of_exponent hi) h.symm).elim
  refine ⟨exp, ?_⟩
  simp only [magnitude, exp] at h
  split at h
  · exact h
  · have same := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < (2 : Nat))) h
    exact Nat.add_left_cancel same

private theorem fields (b : Bits) :
    b.toNat = 2 ^ 52 * exponentBits b + fractionBits b + (if signBit b then 2 ^ 63 else 0) := by
  have fits : b.toNat < 2 ^ 64 := b.toNat_lt_size
  have rem := Nat.div_add_mod b.toNat (2 ^ 52)
  have high := Nat.div_add_mod (b.toNat / 2 ^ 52) 2048
  unfold exponentBits fractionBits signBit
  simp only [decide_eq_true_eq]
  split <;> omega

private theorem signed (b : Bits) {u : Int} (h : decodeUnits b = some u) :
    (if signBit b then -(magnitude b : Int) else (magnitude b : Int)) = u := by
  change (if exponentBits b = 2047 then none else
    some (if signBit b then -(magnitude b : Int) else (magnitude b : Int))) = some u at h
  split at h
  · contradiction
  · exact Option.some.inj h

private theorem abs_eq_magnitude (b : Bits) {u : Int} (h : decodeUnits b = some u) :
    u.natAbs = magnitude b := by
  rw [← signed b h]
  split <;> simp

/-- Canonical key for finite binary64 words, mapping both zeros to the same key. -/
private def canonicalBits (b : Bits) : Nat := if b.toNat = 2 ^ 63 then 0 else b.toNat

private theorem canonicalBits_lt (b : Bits) : canonicalBits b < 2 ^ 64 := by
  unfold canonicalBits
  split
  · decide
  · exact b.toNat_lt_size

private theorem zero_bits {b : Bits} (h : magnitude b = 0) :
    b.toNat = 0 ∨ b.toNat = 2 ^ 63 := by
  have exp : exponentBits b = 0 := by
    by_contra nonzero
    have positive : 0 < (2 : Nat) ^ (exponentBits b - 1) := Nat.pow_pos (by decide)
    have low := le_magnitude b nonzero
    omega
  have frac : fractionBits b = 0 := by simpa [magnitude, exp] using h
  rw [fields b, exp, frac]
  split <;> simp

private theorem decodeZeros {b : Bits} (h : b.toNat = 0 ∨ b.toNat = 2 ^ 63) :
    decodeUnits b = some 0 := by
  rcases h with word | word <;> norm_num [decodeUnits, exponentBits, fractionBits, signBit, word]

private theorem canonicalBits_eq {a b : Bits} {u v : Int}
    (ha : decodeUnits a = some u) (hb : decodeUnits b = some v) :
    canonicalBits a = canonicalBits b ↔ u = v := by
  constructor
  · intro same
    unfold canonicalBits at same
    split at same <;> split at same
    · rename_i az bz
      exact (Option.some.inj ((decodeZeros (.inr az)).symm.trans ha)).symm.trans
        (Option.some.inj ((decodeZeros (.inr bz)).symm.trans hb))
    · rename_i az _
      exact (Option.some.inj ((decodeZeros (.inr az)).symm.trans ha)).symm.trans
        (Option.some.inj ((decodeZeros (.inl same.symm)).symm.trans hb))
    · rename_i _ bz
      exact (Option.some.inj ((decodeZeros (.inl same)).symm.trans ha)).symm.trans
        (Option.some.inj ((decodeZeros (.inr bz)).symm.trans hb))
    · exact Option.some.inj (ha.symm.trans ((congrArg decodeUnits (UInt64.toNat_inj.mp same)).trans hb))
  · rintro rfl
    have absA := abs_eq_magnitude a ha
    have absB := abs_eq_magnitude b hb
    have mag := absA.symm.trans absB
    by_cases zero : magnitude a = 0
    · have kb (b : Bits) (zero : magnitude b = 0) : canonicalBits b = 0 := by
        rcases zero_bits zero with h | h <;> simp [canonicalBits, h]
      rw [kb a zero, kb b (mag.symm.trans zero)]
    · have sign : signBit a = signBit b := by
        have va := signed a ha
        have vb := signed b hb
        rw [← mag] at vb
        cases sa : signBit a <;> cases sb : signBit b <;> simp [sa, sb] at va vb ⊢ <;> omega
      obtain ⟨exp, frac⟩ := magnitude_fields mag
      have raw : a.toNat = b.toNat := by rw [fields a, fields b, exp, frac, sign]
      simp [canonicalBits, raw]

/-- A 128-bit duplicate-check key. This key is separate from the vertex order. -/
def pointKey (p : RawPoint) : Nat := 2 ^ 64 * canonicalBits p.x + canonicalBits p.y

theorem pointKey_lt (p : RawPoint) : pointKey p < 2 ^ 128 := by
  have x := canonicalBits_lt p.x
  have y := canonicalBits_lt p.y
  unfold pointKey
  omega

theorem pointKey_eq {a b : RawPoint} {p q : Point Int}
    (ha : decodePoint a = some p) (hb : decodePoint b = some q) :
    pointKey a = pointKey b ↔ p = q := by
  have axis (r : RawPoint) (p : Point Int) (h : decodePoint r = some p) :
      decodeUnits r.x = some p.x ∧ decodeUnits r.y = some p.y := by
    cases hx : decodeUnits r.x <;> cases hy : decodeUnits r.y <;>
      simp [decodePoint, hx, hy] at h
    subst p
    exact ⟨rfl, rfl⟩
  obtain ⟨ax, ay⟩ := axis a p ha
  obtain ⟨bx, by'⟩ := axis b q hb
  have x := canonicalBits_eq ax bx
  have y := canonicalBits_eq ay by'
  constructor
  · intro eq
    unfold pointKey at eq
    have ay_lt := canonicalBits_lt a.y
    have by_lt := canonicalBits_lt b.y
    exact congrArg₂ Point.mk (x.mp (by omega)) (y.mp (by omega))
  · rintro rfl
    simp [pointKey, x.mpr rfl, y.mpr rfl]

end Seidel.IEEE.Binary64
