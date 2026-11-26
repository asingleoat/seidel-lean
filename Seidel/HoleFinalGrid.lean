import Seidel.IEEE.IntervalAddModel
import Seidel.IEEE.GuardedPredicates
import Chazelle.Geometry.Det

namespace Seidel.HoleFinal.Grid
open IEEE.Binary64

private abbrev bias : UInt64 := 268435456
private abbrev B : UInt64 := 4503599627370496

private def exponent (w : UInt64) := (w / B) % 2048
private def mant (w : UInt64) := if exponent w = 0 then w % B else B + w % B
private def power (w : UInt64) := if exponent w = 0 then 0 else exponent w - 1

/-- Encode a finite coordinate as a biased integer on the supplied dyadic
grid. Discarded mantissa bits must all be zero, and the magnitude must fit
in 28 bits. All operations used by the predicate are on native words. -/
private def encode (w g : UInt64) : Option UInt64 :=
  if exponent w = 2047 then none else
  let m := mant w
  if m = 0 then some bias else
  let e := power w
  if e > g ∨ g - e ≥ 64 then none else
  let factor := (1 : UInt64) <<< (g - e)
  let z := m / factor
  if m % factor ≠ 0 ∨ z ≥ bias then none else
  some (if w ≥ 9223372036854775808 then bias - z else bias + z)

private noncomputable abbrev scale (g : UInt64) : ℝ := (2 : ℝ)^g.toNat * quantum ℝ

private theorem exp_nat (w : UInt64) : (exponent w).toNat = exponentBits w := by
  rfl

private theorem p_nat (w : UInt64) : (power w).toNat = exponentBits w - 1 := by
  unfold power
  by_cases z : exponent w = 0
  · simp [z, ← exp_nat]
  · have h : (1 : UInt64) ≤ exponent w := by
      have ne : (exponent w).toNat ≠ 0 := fun hn => z (UInt64.toNat_inj.mp hn)
      change 1 ≤ (exponent w).toNat
      omega
    simp [z, UInt64.toNat_sub_of_le _ _ h, exp_nat]

private theorem m_nat (w : UInt64) : (mant w).toNat =
    (if exponentBits w = 0 then fractionBits w else 2^52 + fractionBits w) := by
  have e : exponent w = 0 ↔ exponentBits w = 0 := by rw [← exp_nat]; exact UInt64.toNat_inj.symm
  have f : fractionBits w < 2^52 := Nat.mod_lt _ (by decide)
  unfold mant
  by_cases z : exponent w = 0
  · simp [z, e.mp z, fractionBits, B]
  · simp only [z, ↓reduceIte, mt e.mpr z, UInt64.toNat_add, UInt64.toNat_mod]
    change (2^52 + fractionBits w) % (2^64) = _
    omega

private noncomputable def mag (w : UInt64) : Nat := (mant w).toNat * 2^(power w).toNat

private theorem decoded (w : UInt64) (h : exponent w ≠ 2047) :
    decodeUnits w = some (if (9223372036854775808 : UInt64) ≤ w then -(mag w : Int) else (mag w : Int)) := by
  have e : exponentBits w ≠ 2047 := fun eq => h (UInt64.toNat_inj.mp ((exp_nat w).trans eq))
  have sg : (2^63 ≤ w.toNat) ↔ (9223372036854775808 : UInt64) ≤ w := by rfl
  unfold decodeUnits mag signBit
  simp only [e, ↓reduceIte, m_nat, p_nat, decide_eq_true_eq, sg]
  by_cases z : exponentBits w = 0 <;> simp [z]

private theorem encode_sound {x : Float} {g v : UInt64} (ran : encode x.toBits g = some v) :
    v.toNat < 2^29 ∧ Interval.modelValue x = ((v.toNat : ℝ) - 268435456) * scale g := by
  let w := x.toBits
  change encode w g = some v at ran
  by_cases finite : exponent w = 2047
  · simp [encode, finite] at ran
  have real := Interval.modelValue_of_decode (x := x) (decoded w finite)
  by_cases zero : mant w = 0
  · simp [encode, finite, zero] at ran
    subst v
    simp [mag, zero, value] at real
    exact ⟨by decide, by simpa [bias] using real⟩
  let factor : UInt64 := 1 <<< (g - power w)
  let z := mant w / factor
  by_cases fail : power w > g ∨ g - power w ≥ 64
  · simp [encode, finite, zero, fail] at ran
  obtain ⟨le, lt⟩ := not_or.mp fail
  have le : power w ≤ g := Nat.le_of_not_gt (show ¬ g.toNat < (power w).toNat from le)
  have shift := UInt64.toNat_sub_of_le _ _ le
  have k : (g - power w).toNat < 64 := Nat.lt_of_not_ge (show ¬ 64 ≤ (g - power w).toNat from lt)
  have fpos : factor.toNat = 2^(g.toNat - (power w).toNat) := by
    have fit : (2:Nat)^(g-power w).toNat < 2^64 := Nat.pow_lt_pow_right (by decide) k
    simp [factor, Nat.shiftLeft_eq, Nat.mod_eq_of_lt k, ← shift]
    exact fit
  simp only [encode, finite, zero, fail, ↓reduceIte] at ran
  change (if mant w % factor ≠ 0 ∨ z ≥ bias then none
    else some (if w ≥ 9223372036854775808 then bias-z else bias+z)) = some v at ran
  by_cases fail' : mant w % factor ≠ 0 ∨ z ≥ bias
  · rw [ite_eq_left fail'] at ran; contradiction
  obtain ⟨mod₀, zm⟩ := not_or.mp fail'
  have zm : z < bias := Nat.lt_of_not_ge (show ¬ bias.toNat ≤ z.toNat from zm)
  have zlim : z.toNat < 268435456 := zm
  have modulo : mant w % factor = 0 := Classical.byContradiction mod₀
  have mul : (mant w).toNat = z.toNat * factor.toNat := by
    have divides := congrArg UInt64.toNat modulo
    simp only [UInt64.toNat_mod, UInt64.toNat_zero] at divides
    dsimp [z]
    simp only [UInt64.toNat_div]
    have := Nat.div_add_mod (mant w).toNat factor.toNat
    rw [divides, Nat.add_zero, Nat.mul_comm] at this
    exact this.symm
  have magnitude : mag w = z.toNat * 2^g.toNat := by
    unfold mag
    rw [mul, fpos, Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel (show (power w).toNat ≤ g.toNat by exact le)]
  rw [ite_eq_right fail'] at ran
  change some (if w ≥ _ then bias - z else bias + z) = some v at ran
  by_cases negative : (9223372036854775808 : UInt64) ≤ w
  · simp [negative] at ran
    subst v
    have hb : z ≤ bias := Nat.le_of_lt zm
    have word := UInt64.toNat_sub_of_le _ _ hb
    change (bias - z).toNat = 268435456 - z.toNat at word
    refine ⟨by omega, ?_⟩
    rw [real, ite_eq_left negative, value, word, Nat.cast_sub (by omega : z.toNat ≤ 268435456), magnitude]
    push_cast
    unfold scale
    ring
  · simp [negative] at ran
    subst v
    have word : (bias + z).toNat = 268435456 + z.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change 268435456 + z.toNat < 2^64; omega)
    refine ⟨by omega, ?_⟩
    rw [real, ite_eq_right negative, value, word, magnitude]
    push_cast
    unfold scale
    ring

private def grid (a b c : UInt64) : UInt64 :=
  max (exponent a) (max (exponent b) (exponent c)) + 25

private def products (a b c d e f : UInt64) := a * b + c * d + e * f

/-- A fallback for ambiguous turns on a shared dyadic grid. Each coordinate
axis chooses its own power-of-two unit. All three products fit together in
one 64-bit sum, and the two sums give the signed shoelace determinant. -/
def orientation (a b c : Point Float) : Option Ordering := do
  let gx := grid a.x.toBits b.x.toBits c.x.toBits
  let gy := grid a.y.toBits b.y.toBits c.y.toBits
  let ax ← encode a.x.toBits gx
  let bx ← encode b.x.toBits gx
  let cx ← encode c.x.toBits gx
  let ay ← encode a.y.toBits gy
  let by' ← encode b.y.toBits gy
  let cy ← encode c.y.toBits gy
  let left := products ax by' bx cy cx ay
  let right := products bx ay cx by' ax cy
  return if left < right then .lt else if right < left then .gt else .eq

private theorem products_nat {a b c d e f : UInt64}
    (ha : a.toNat < 2^29) (hb : b.toNat < 2^29) (hc : c.toNat < 2^29)
    (hd : d.toNat < 2^29) (he : e.toNat < 2^29) (hf : f.toNat < 2^29) :
    (products a b c d e f).toNat = a.toNat*b.toNat + c.toNat*d.toNat + e.toNat*f.toNat := by
  have small {i j : Nat} (hi : i < 2^29) (hj : j < 2^29) : i*j < 2^58 :=
    by
    calc i*j ≤ (2^29)*j := Nat.mul_le_mul_right j hi.le
         _ < (2^29)*(2^29) := Nat.mul_lt_mul_of_pos_left hj (by decide)
         _ = 2^58 := by decide
  have ab := small ha hb
  have cd := small hc hd
  have ef := small he hf
  simp only [products, UInt64.toNat_add, UInt64.toNat_mul]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat*b.toNat < 2^64),
    Nat.mod_eq_of_lt (by omega : c.toNat*d.toNat < 2^64),
    Nat.mod_eq_of_lt (by omega : a.toNat*b.toNat + c.toNat*d.toNat < 2^64),
    Nat.mod_eq_of_lt (by omega : e.toNat*f.toNat < 2^64), Nat.mod_eq_of_lt (by omega)]

private theorem scale_pos (g : UInt64) : 0 < scale g :=
  mul_pos (pow_pos (by norm_num) _) quantum_pos

/-- Every fixed-width comparison, including equality, gives its exact
binary64-coordinate determinant sign. -/
theorem orientation_sound (a b c : Point Float) {o : Ordering}
    (ran : orientation a b c = some o) :
    let q (p : Point Float) : Chazelle.Point := (Interval.modelValue p.x, Interval.modelValue p.y)
    let d := Chazelle.det (q a) (q b) (q c)
    match o with | .lt => d < 0 | .gt => 0 < d | .eq => d = 0 := by
  obtain ⟨ax, hax, more⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨bx, hbx, more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨cx, hcx, more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨ay, hay, more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨by', hby, more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨cy, hcy, signs⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨aₓ, xa⟩ := encode_sound (x := a.x) hax
  obtain ⟨bₓ, xb⟩ := encode_sound (x := b.x) hbx
  obtain ⟨cₓ, xc⟩ := encode_sound (x := c.x) hcx
  obtain ⟨aᵧ, ya⟩ := encode_sound (x := a.y) hay
  obtain ⟨bᵧ, yb⟩ := encode_sound (x := b.y) hby
  obtain ⟨cᵧ, yc⟩ := encode_sound (x := c.y) hcy
  let l := products ax by' bx cy cx ay
  let r := products bx ay cx by' ax cy
  let gx := grid a.x.toBits b.x.toBits c.x.toBits
  let gy := grid a.y.toBits b.y.toBits c.y.toBits
  let q (p : Point Float) : Chazelle.Point := (Interval.modelValue p.x, Interval.modelValue p.y)
  have equation : Chazelle.det (q a) (q b) (q c) =
      ((l.toNat:ℝ) - r.toNat) * (scale gx * scale gy) := by
    unfold Chazelle.det q l r
    simp only [xa,xb,xc,ya,yb,yc, products_nat aₓ bᵧ bₓ cᵧ cₓ aᵧ,
      products_nat bₓ aᵧ cₓ bᵧ aₓ cᵧ, Nat.cast_add, Nat.cast_mul]
    dsimp only [gx, gy]
    ring
  have pos := mul_pos (scale_pos gx) (scale_pos gy)
  change some (if l < r then .lt else if r < l then .gt else .eq) = some o at signs
  by_cases lt : l < r
  · rw [ite_eq_left lt] at signs
    cases signs
    change Chazelle.det (q a) (q b) (q c) < 0
    rw [equation]
    apply mul_neg_of_neg_of_pos _ pos
    exact sub_neg.mpr (Nat.cast_lt.mpr (show l.toNat < r.toNat from lt))
  · rw [ite_eq_right lt] at signs
    by_cases gt : r < l
    · rw [ite_eq_left gt] at signs
      cases signs
      change 0 < Chazelle.det (q a) (q b) (q c)
      rw [equation]
      exact mul_pos (sub_pos.mpr (Nat.cast_lt.mpr (show r.toNat < l.toNat from gt))) pos
    · rw [ite_eq_right gt] at signs
      cases signs
      change Chazelle.det (q a) (q b) (q c) = 0
      have same : l.toNat = r.toNat :=
        le_antisymm (le_of_not_gt (show ¬ r.toNat < l.toNat from gt))
          (le_of_not_gt (show ¬ l.toNat < r.toNat from lt))
      simp [equation, same]

end Seidel.HoleFinal.Grid
