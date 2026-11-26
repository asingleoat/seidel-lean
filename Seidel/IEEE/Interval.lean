import Seidel.IEEE.Binary64
import Mathlib.Basic.Real.Basic

namespace Seidel.IEEE.Binary64

/-- Both bounds are finite binary64 values. The ordering invariant is
expressed by the existence of an enclosed value in the specification. -/
structure Interval where
  lo : Float
  hi : Float
  loFinite : lo.isFinite
  hiFinite : hi.isFinite

namespace Interval

def point (x : Float) : Option Interval :=
  if h : x.isFinite then some ⟨x, x, h, h⟩ else none

def zero : Interval := ⟨0, 0, by decide, by decide⟩

instance : OfNat Interval 0 := ⟨zero⟩

-- Adjacent finite encodings straddle the exact result of a correctly
-- rounded operation. Treat both encodings of zero alike.
private def adjacentUp (x : Float) : Float :=
  let bits := x.toBits
  Float.ofBits (if bits == 0x8000000000000000 then 1
    else if bits < 0x8000000000000000 then bits + 1 else bits - 1)

private def adjacentDown (x : Float) : Float :=
  let bits := x.toBits
  Float.ofBits (if bits == 0 then 0x8000000000000001
    else if bits < 0x8000000000000000 then bits - 1 else bits + 1)

def widen (x : Float) : Option Interval := do
  let _ ← point x
  let l ← point (adjacentDown x)
  let h ← point (adjacentUp x)
  return ⟨l.lo, h.hi, l.loFinite, h.hiFinite⟩

inductive Op
  | add | sub | mul

def Op.native : Op → Float → Float → Float
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

noncomputable def Op.exact : Op → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def Encloses (value : Float → ℝ) (i : Interval) (v : ℝ) : Prop :=
  value i.lo ≤ v ∧ v ≤ value i.hi

/-- The native IEEE contract used by interval reasoning. Finite comparisons
have their numerical meaning. A correctly rounded finite result lies at
most one neighbouring encoding away from the exact result. Overflow at a
bound causes the operation to decline. -/
structure RoundingContract (value : Float → ℝ) : Prop where
  zero : value 0 = 0
  lt : ∀ {a b : Float}, a.isFinite → b.isFinite → (a < b ↔ value a < value b)
  rounded : ∀ (op : Op) {a b : Float} {i : Interval}, a.isFinite → b.isFinite →
    widen (op.native a b) = some i → i.Encloses value (op.exact (value a) (value b))

def add (a b : Interval) : Option Interval := do
  let l ← widen (a.lo + b.lo)
  let h ← widen (a.hi + b.hi)
  return ⟨l.lo, h.hi, l.loFinite, h.hiFinite⟩

def sub (a b : Interval) : Option Interval := do
  let l ← widen (a.lo - b.hi)
  let h ← widen (a.hi - b.lo)
  return ⟨l.lo, h.hi, l.loFinite, h.hiFinite⟩

private def hull (a b : Interval) : Interval :=
  let lo := if a.lo < b.lo then a else b
  let hi := if a.hi < b.hi then b else a
  ⟨lo.lo, hi.hi, lo.loFinite, hi.hiFinite⟩

def mul (a b : Interval) : Option Interval := do
  let ll ← widen (a.lo * b.lo)
  let lh ← widen (a.lo * b.hi)
  let hl ← widen (a.hi * b.lo)
  let hh ← widen (a.hi * b.hi)
  return hull (hull ll lh) (hull hl hh)

/-- Return a strict sign only if the enclosing intervals are disjoint. -/
def strictCompare (a b : Interval) : Option Ordering :=
  if a.hi < b.lo then some .lt
  else if b.hi < a.lo then some .gt
  else none

def sign (a : Interval) : Option Ordering := strictCompare a zero

/-- Decide a strict branch if every possible pair in the intervals takes
the same branch. Meeting bounds can establish the false branch. -/
def less (a b : Interval) : Option Bool :=
  if a.hi < b.lo then some true
  else if !(a.lo < b.hi) then some false
  else none

section Soundness

variable {value : Float → ℝ} (ieee : RoundingContract value)

theorem point_sound {x : Float} {i : Interval} (ran : point x = some i) :
    i.Encloses value (value x) := by
  unfold point at ran
  split at ran
  · cases ran
    exact ⟨le_rfl, le_rfl⟩
  · contradiction

include ieee

theorem zero_sound : (0 : Interval).Encloses value 0 := by
  change value 0 ≤ 0 ∧ 0 ≤ value 0
  rw [ieee.zero]
  exact ⟨le_rfl, le_rfl⟩

theorem add_sound {a b i : Interval} {x y : ℝ}
    (ha : a.Encloses value x) (hb : b.Encloses value y)
    (ran : add a b = some i) : i.Encloses value (x + y) := by
  obtain ⟨lo, hlo, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨hi, hhi, ran⟩ := Option.bind_eq_some_iff.mp ran
  have hl := ieee.rounded .add a.loFinite b.loFinite hlo
  have hh := ieee.rounded .add a.hiFinite b.hiFinite hhi
  cases ran
  exact ⟨hl.1.trans (add_le_add ha.1 hb.1), (add_le_add ha.2 hb.2).trans hh.2⟩

theorem sub_sound {a b i : Interval} {x y : ℝ}
    (ha : a.Encloses value x) (hb : b.Encloses value y)
    (ran : sub a b = some i) : i.Encloses value (x - y) := by
  obtain ⟨lo, hlo, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨hi, hhi, ran⟩ := Option.bind_eq_some_iff.mp ran
  have hl := ieee.rounded .sub a.loFinite b.hiFinite hlo
  have hh := ieee.rounded .sub a.hiFinite b.loFinite hhi
  cases ran
  exact ⟨hl.1.trans (sub_le_sub ha.1 hb.2), (sub_le_sub ha.2 hb.1).trans hh.2⟩

private theorem hull_bounds (a b : Interval) :
    value (hull a b).lo = min (value a.lo) (value b.lo) ∧
      value (hull a b).hi = max (value a.hi) (value b.hi) := by
  unfold hull
  dsimp
  split <;> split
  all_goals
    simp_all only [ieee.lt a.loFinite b.loFinite, ieee.lt a.hiFinite b.hiFinite, not_lt]
    constructor
    · first | exact (min_eq_left (le_of_lt ‹_ < _›)).symm | exact (min_eq_right ‹_ ≤ _›).symm
    · first | exact (max_eq_right (le_of_lt ‹_ < _›)).symm | exact (max_eq_left ‹_ ≤ _›).symm

omit ieee in
private theorem lower_mul {a x b c y d lo : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d)
    (h₁ : lo ≤ a * c) (h₂ : lo ≤ a * d) (h₃ : lo ≤ b * c) (h₄ : lo ≤ b * d) :
    lo ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · apply le_trans _ (mul_le_mul_of_nonneg_right ha hy)
    rcases le_total 0 a with hz | hz
    · exact h₁.trans (mul_le_mul_of_nonneg_left hc hz)
    · exact h₂.trans (mul_le_mul_of_nonpos_left hd hz)
  · apply le_trans _ (mul_le_mul_of_nonpos_right hb hy)
    rcases le_total 0 b with hz | hz
    · exact h₃.trans (mul_le_mul_of_nonneg_left hc hz)
    · exact h₄.trans (mul_le_mul_of_nonpos_left hd hz)

omit ieee in
private theorem upper_mul {a x b c y d hi : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d)
    (h₁ : a * c ≤ hi) (h₂ : a * d ≤ hi) (h₃ : b * c ≤ hi) (h₄ : b * d ≤ hi) :
    x * y ≤ hi := by
  rcases le_total 0 y with hy | hy
  · apply le_trans (mul_le_mul_of_nonneg_right hb hy)
    rcases le_total 0 b with hz | hz
    · exact (mul_le_mul_of_nonneg_left hd hz).trans h₄
    · exact (mul_le_mul_of_nonpos_left hc hz).trans h₃
  · apply le_trans (mul_le_mul_of_nonpos_right ha hy)
    rcases le_total 0 a with hz | hz
    · exact (mul_le_mul_of_nonneg_left hd hz).trans h₂
    · exact (mul_le_mul_of_nonpos_left hc hz).trans h₁

theorem mul_sound {a b i : Interval} {x y : ℝ}
    (ha : a.Encloses value x) (hb : b.Encloses value y)
    (ran : mul a b = some i) : i.Encloses value (x * y) := by
  obtain ⟨ll, atLL, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨lh, atLH, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨hl, atHL, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨hh, atHH, ran⟩ := Option.bind_eq_some_iff.mp ran
  have h₁ := ieee.rounded .mul a.loFinite b.loFinite atLL
  have h₂ := ieee.rounded .mul a.loFinite b.hiFinite atLH
  have h₃ := ieee.rounded .mul a.hiFinite b.loFinite atHL
  have h₄ := ieee.rounded .mul a.hiFinite b.hiFinite atHH
  cases ran
  unfold Encloses Op.exact at *
  simp only [(hull_bounds ieee _ _).1, (hull_bounds ieee _ _).2]
  exact ⟨lower_mul ha.1 ha.2 hb.1 hb.2
      ((min_le_left _ _).trans ((min_le_left _ _).trans h₁.1))
      ((min_le_left _ _).trans ((min_le_right _ _).trans h₂.1))
      ((min_le_right _ _).trans ((min_le_left _ _).trans h₃.1))
      ((min_le_right _ _).trans ((min_le_right _ _).trans h₄.1)),
    upper_mul ha.1 ha.2 hb.1 hb.2
      (h₁.2.trans ((le_max_left _ _).trans (le_max_left _ _)))
      (h₂.2.trans ((le_max_right _ _).trans (le_max_left _ _)))
      (h₃.2.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (h₄.2.trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

theorem strictCompare_sound {a b : Interval} {x y : ℝ} {s : Ordering}
    (ha : a.Encloses value x) (hb : b.Encloses value y)
    (ran : strictCompare a b = some s) : (s = .lt ∧ x < y) ∨ (s = .gt ∧ y < x) := by
  unfold strictCompare at ran
  split at ran
  · rename_i h
    cases ran
    exact Or.inl ⟨rfl, ha.2.trans_lt (((ieee.lt a.hiFinite b.loFinite).mp h).trans_le hb.1)⟩
  · split at ran
    · rename_i h
      cases ran
      exact Or.inr ⟨rfl, hb.2.trans_lt (((ieee.lt b.hiFinite a.loFinite).mp h).trans_le ha.1)⟩
    · contradiction

theorem sign_sound {a : Interval} {x : ℝ} {s : Ordering} (ha : a.Encloses value x)
    (ran : sign a = some s) : (s = .lt ∧ x < 0) ∨ (s = .gt ∧ 0 < x) := by
  have zeroCovered : zero.Encloses value 0 := by simp [Encloses, zero, ieee.zero]
  exact strictCompare_sound ieee ha zeroCovered ran

theorem less_sound {a b : Interval} {x y : ℝ} {choice : Bool}
    (ha : a.Encloses value x) (hb : b.Encloses value y)
    (ran : less a b = some choice) : (choice = true ↔ x < y) := by
  unfold less at ran
  split at ran
  · rename_i h
    cases ran
    simp [ha.2.trans_lt (((ieee.lt a.hiFinite b.loFinite).mp h).trans_le hb.1)]
  · split at ran
    · rename_i h
      cases ran
      have le : value b.hi ≤ value a.lo := by
        apply le_of_not_gt
        simpa [ieee.lt a.loFinite b.hiFinite] using h
      simp [not_lt_of_ge (hb.2.trans (le.trans ha.1))]
    · contradiction

end Soundness
end Interval
end Seidel.IEEE.Binary64
