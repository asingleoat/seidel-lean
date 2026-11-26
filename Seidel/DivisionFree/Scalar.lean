import Seidel.IEEE.Binary64
import Mathlib.Data.Dyadic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.Order.Ring.InjSurj

namespace Seidel.DivisionFree

/-- An odd signed significand and an integer binary exponent, or zero. -/
structure Scalar where
  value : Dyadic
  deriving DecidableEq

namespace Scalar

def ofDyadic (d : Dyadic) : Scalar := ⟨d⟩

@[simp] theorem value_ofDyadic (d : Dyadic) : (ofDyadic d).value = d := rfl
@[simp] theorem ofDyadic_value (x : Scalar) : ofDyadic x.value = x := rfl

private def equiv : Scalar ≃ Dyadic := ⟨value, ofDyadic, fun _ => rfl, fun _ => rfl⟩

/-- Build a binary64 proposal from at most 53 leading significand bits.
The integer exponent also scales subnormal values directly. -/
def approximate : Dyadic → Float
  | .zero => 0
  | .ofOdd m p _ =>
    let shift := m.natAbs.log2 - 52
    let f := (m.natAbs >>> shift).toUInt64.toFloat.scaleB ((shift : Int) - p)
    if m < 0 then -f else f

inductive Op where
  | add | sub | mul
  deriving DecidableEq, Repr

def Op.exact : Op → Dyadic → Dyadic → Dyadic
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def Op.native : Op → Float → Float → Float
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

private def signedMagnitude (bits : UInt64) (n : Nat) : Int :=
  if IEEE.Binary64.signBit bits then -(n : Int) else n

/-- Decode finite result bits directly into a significand of at most 53 bits.
Normal values carry their own exponent, including on the validation path. -/
def decode (bits : UInt64) : Option Dyadic :=
  let e := IEEE.Binary64.exponentBits bits
  let f := IEEE.Binary64.fractionBits bits
  if e = 2047 then none
  else if e = 0 then some (Dyadic.ofIntWithPrec (signedMagnitude bits f) 1074)
  else some (Dyadic.ofIntWithPrec (signedMagnitude bits (2 ^ 52 + f)) (1075 - (e : Int)))

/-- The compact decoder agrees with the original common-grid bit semantics,
including signed zeros and nonfinite inputs. -/
theorem decode_eq_grid (bits : UInt64) :
    decode bits = (IEEE.Binary64.decodeUnits bits).map (Dyadic.ofIntWithPrec · 1074) := by
  dsimp only [decode, IEEE.Binary64.decodeUnits]
  generalize IEEE.Binary64.exponentBits bits = e
  generalize IEEE.Binary64.fractionBits bits = f
  by_cases he : e = 2047
  · simp [he]
  by_cases hz : e = 0
  · simp [hz, signedMagnitude]
  simp only [he, hz, ite_false, Option.map_some]
  congr 1
  let n := 2 ^ 52 + f
  have hs : (if IEEE.Binary64.signBit bits then -((n * 2 ^ (e - 1) : Nat) : Int)
      else ((n * 2 ^ (e - 1) : Nat) : Int)) =
      signedMagnitude bits n <<< (e - 1) := by
    unfold signedMagnitude
    split <;> simp [Int.shiftLeft_eq]
  change Dyadic.ofIntWithPrec (signedMagnitude bits n) (1075 - (e : Int)) = _
  rw [hs]
  have hp : 1075 - (e : Int) + ((e - 1 : Nat) : Int) = 1074 := by omega
  exact (Dyadic.ofIntWithPrec_shiftLeft_add (x := signedMagnitude bits n)
    (i := 1075 - (e : Int)) (n := e - 1)).symm.trans (congrArg _ hp)

/-- Express a small significand on a chosen grid. The success path shifts by
at most 63 bits, even if a dyadic operand has an extreme exponent. -/
private def aligned (x : Dyadic) (p : Int) : Option Int :=
  match x with
  | .zero => some 0
  | .ofOdd m k _ =>
    if k ≤ p ∧ p - k ≤ 63 ∧ m.natAbs < 2 ^ 53 then
      some (m <<< (p - k).toNat)
    else none

private theorem aligned_sound {x : Dyadic} {p m : Int} (h : aligned x p = some m) :
    x = Dyadic.ofIntWithPrec m p := by
  cases x with
  | zero => simp [aligned] at h; subst m; rfl
  | ofOdd n k hn =>
    change (if k ≤ p ∧ p - k ≤ 63 ∧ n.natAbs < 2 ^ 53
      then some (n <<< (p - k).toNat) else none) = some m at h
    split at h
    · rename_i good
      injection h with hm
      subst m
      rw [Dyadic.ofOdd_eq_ofIntWithPrec]
      have hp : k + ((p - k).toNat : Int) = p := by omega
      exact (Dyadic.ofIntWithPrec_shiftLeft_add (x := n) (i := k)
        (n := (p-k).toNat)).symm.trans (congrArg _ hp)
    · contradiction

private def commonPrec (x y : Dyadic) : Int := (max x.precision y.precision).getD 0

private def precisions (op : Op) (x y : Dyadic) : Int × Int × Int :=
  match op with
  | .add | .sub =>
    let p := commonPrec x y
    (p, p, p)
  | .mul =>
    let a := x.precision.getD 0
    let b := y.precision.getD 0
    (a, b, a + b)

private def Op.integer : Op → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Certify native result bits using bounded integer significand arithmetic.
A rejected certificate transfers control to unrestricted dyadic arithmetic. -/
def accept (op : Op) (x y : Dyadic) (bits : UInt64) : Option Dyadic := do
  let candidate ← decode bits
  let (px, py, pc) := precisions op x y
  let a ← aligned x px
  let b ← aligned y py
  let c ← aligned candidate pc
  if op.integer a b = c then some candidate else none

theorem accept_sound {op : Op} {x y answer : Dyadic} {bits : UInt64}
    (h : accept op x y bits = some answer) : answer = op.exact x y := by
  unfold accept at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨candidate, _, a, ha, b, hb, c, hc, he⟩ := h
  split at he
  · rename_i eq
    injection he with hout
    subst answer
    have hx := aligned_sound ha
    have hy := aligned_sound hb
    have hz := aligned_sound hc
    cases op <;> unfold precisions at hx hy hz <;>
      dsimp only at hx hy hz <;>
      rw [show c = _ from eq.symm] at hz <;>
      apply Dyadic.toRat_inj.mp <;>
      simp only [Op.exact, Dyadic.toRat_add, Dyadic.toRat_sub, Dyadic.toRat_mul] <;>
      rw [congrArg Dyadic.toRat hx, congrArg Dyadic.toRat hy, congrArg Dyadic.toRat hz] <;>
      simp only [Op.integer, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
        Int.cast_add, Int.cast_sub, Int.cast_mul, add_mul, sub_mul]
    rw [neg_add, zpow_add₀ (by decide : (2 : ℚ) ≠ 0)]
    ring
  · contradiction

def proposalBits (op : Op) (x y : Dyadic) : UInt64 :=
  (op.native (approximate x) (approximate y)).toBits

def checked (op : Op) (x y : Dyadic) : Dyadic :=
  match accept op x y (proposalBits op x y) with
  | some answer => answer
  | none => op.exact x y

theorem checked_exact (op : Op) (x y : Dyadic) : checked op x y = op.exact x y := by
  unfold checked
  split
  · apply accept_sound; assumption
  · rfl

private def scalarOp (op : Op) (x y : Scalar) : Scalar := ofDyadic (op.exact x.value y.value)
private def checkedScalarOp (op : Op) (x y : Scalar) : Scalar := ofDyadic (checked op x.value y.value)

@[csimp] private theorem scalarOp_impl : scalarOp = checkedScalarOp := by
  funext op x y
  simp [scalarOp, checkedScalarOp, checked_exact]

/-- Transport the Mathlib ring laws using the existing integer-based Dyadic
operations. The rational embedding is used only in erased proofs of the laws. -/
private local instance : CommRing Dyadic :=
  Function.Injective.commRing Dyadic.toRat (fun _ _ h => Dyadic.toRat_inj.mp h)
    (by simp) (by decide) (by simp) (by simp) (by simp) (by simp)
    (by intro n x; change ((n : Dyadic) * x).toRat = _; simp)
    (by intro n x; change ((n : Dyadic) * x).toRat = _; simp)
    (by simp) (by simp) (by simp)

instance : CommRing Scalar :=
  { equiv.commRing with
    add := scalarOp .add
    sub := scalarOp .sub
    mul := scalarOp .mul }

private def boundedLt (x y : Dyadic) : Option Bool := do
  let p := commonPrec x y
  let a ← aligned x p
  let b ← aligned y p
  return decide (a < b)

private theorem boundedLt_sound {x y : Dyadic} {answer : Bool}
    (h : boundedLt x y = some answer) : x < y ↔ answer = true := by
  simp only [boundedLt, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  rw [← Dyadic.toRat_lt_toRat_iff, congrArg Dyadic.toRat (aligned_sound ha),
    congrArg Dyadic.toRat (aligned_sound hb)]
  simp only [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, decide_eq_true_eq]
  rw [mul_lt_mul_iff_left₀ (zpow_pos (by decide : (0 : ℚ) < 2) _), Int.cast_lt]

/-- Validate a proposed native order with bounded shifts and comparison.
The unrestricted dyadic order handles wider inputs and rounding collisions. -/
private def checkedLt (x y : Scalar) : Decidable (x.value < y.value) :=
  let proposed := decide (approximate x.value < approximate y.value)
  if hc : boundedLt x.value y.value = some proposed then
    if hp : proposed = true then isTrue ((boundedLt_sound hc).mpr hp)
    else isFalse (fun h => hp ((boundedLt_sound hc).mp h))
  else Dyadic.instDecidableLT _ _

private def scalarLt (x y : Scalar) : Decidable (x.value < y.value) := inferInstance

@[csimp] private theorem scalarLt_impl : scalarLt = checkedLt := by
  funext x y
  exact Subsingleton.elim _ _

private def checkedLe (x y : Scalar) : Decidable (x.value ≤ y.value) :=
  match checkedLt y x with
  | isTrue h => isFalse (not_le_of_gt h)
  | isFalse h => isTrue (le_of_not_gt h)

private def scalarLe (x y : Scalar) : Decidable (x.value ≤ y.value) := inferInstance

@[csimp] private theorem scalarLe_impl : scalarLe = checkedLe := by
  funext x y
  exact Subsingleton.elim _ _

instance : LinearOrder Scalar where
  toPartialOrder := PartialOrder.lift value equiv.injective
  le_total x y := le_total x.value y.value
  toDecidableLT := scalarLt
  toDecidableLE := scalarLe

noncomputable def toRealHom : Scalar →+* ℝ where
  toFun x := x.value.toReal
  map_zero' := by change Dyadic.toReal 0 = 0; simp [Dyadic.toReal]
  map_one' := by change ((1 : ℚ) : ℝ) = 1; exact_mod_cast (rfl : (1 : ℚ) = 1)
  map_add' x y := Dyadic.toReal_add x.value y.value
  map_mul' x y := Dyadic.toReal_mul x.value y.value

@[simp] theorem toRealHom_apply (x : Scalar) : toRealHom x = x.value.toReal := rfl

@[simp] theorem toRealHom_ofDyadic (d : Dyadic) : toRealHom (ofDyadic d) = d.toReal := rfl

theorem toRealHom_strict : StrictMono toRealHom :=
  fun _ _ h => Dyadic.toReal_lt_toReal.mpr h

instance : IsStrictOrderedRing Scalar :=
  Function.Injective.isStrictOrderedRing toRealHom (map_zero _) (map_one _)
    (map_add _) (map_mul _) Dyadic.toReal_le_toReal Dyadic.toReal_lt_toReal

section Examples

private def smallestSubnormal : Dyadic := Dyadic.ofIntWithPrec 1 1074
private def largestFinite : Dyadic := Dyadic.ofIntWithPrec (2 ^ 53 - 1) (-971)

private def proposed (op : Op) (x y : Dyadic) : Option Dyadic :=
  accept op x y (proposalBits op x y)

-- Adjacent subnormals add exactly. Their product underflows binary64.
#guard proposed .add smallestSubnormal smallestSubnormal = some (Dyadic.ofIntWithPrec 1 1073)
#guard proposed .mul smallestSubnormal smallestSubnormal = none
#guard (ofDyadic smallestSubnormal * ofDyadic smallestSubnormal).value =
  Dyadic.ofIntWithPrec 1 2148
#guard (0 : Scalar) < ofDyadic smallestSubnormal * ofDyadic smallestSubnormal

-- Both a tie rounded to one and an overflowing sum must take the exact path.
#guard proposed .add 1 (Dyadic.ofIntWithPrec 1 53) = none
#guard (1 : Scalar) + ofDyadic (Dyadic.ofIntWithPrec 1 53) > 1
#guard proposed .add largestFinite largestFinite = none
#guard (ofDyadic largestFinite + ofDyadic largestFinite).value =
  Dyadic.ofIntWithPrec (2 ^ 53 - 1) (-972)

end Examples

end Scalar
end Seidel.DivisionFree
