import Seidel.FirstInsertion
import Seidel.IEEE.Interval

namespace Seidel.IEEE.Binary64

abbrev Box := Point Interval

namespace Box

def point (p : Point Float) : Option Box := do
  let x ← Interval.point p.x
  let y ← Interval.point p.y
  return ⟨x, y⟩

def sub (p q : Box) : Option Box := do
  let x ← Interval.sub p.x q.x
  let y ← Interval.sub p.y q.y
  return ⟨x, y⟩

def cross (p q : Box) : Option Interval := do
  let lhs ← Interval.mul p.x q.y
  let rhs ← Interval.mul p.y q.x
  Interval.sub lhs rhs

def Encloses (value : Float → ℝ) (box : Box) (p : Point ℝ) : Prop :=
  box.x.Encloses value p.x ∧ box.y.Encloses value p.y

def coords (value : Float → ℝ) (p : Point Float) : Point ℝ :=
  ⟨value p.x, value p.y⟩

variable {value : Float → ℝ} (ieee : Interval.RoundingContract value)

theorem point_sound {p : Point Float} {box : Box} (ran : point p = some box) :
    Encloses value box (coords value p) := by
  obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  exact ⟨Interval.point_sound hx, Interval.point_sound hy⟩

include ieee

theorem sub_sound {a b c : Box} {p q : Point ℝ} (hp : Encloses value a p)
    (hq : Encloses value b q) (ran : sub a b = some c) :
    Encloses value c ⟨p.x - q.x, p.y - q.y⟩ := by
  obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  exact ⟨Interval.sub_sound ieee hp.1 hq.1 hx, Interval.sub_sound ieee hp.2 hq.2 hy⟩

theorem cross_sound {a b : Box} {c : Interval} {p q : Point ℝ} (hp : Encloses value a p)
    (hq : Encloses value b q) (ran : cross a b = some c) :
    c.Encloses value (p.x * q.y - p.y * q.x) := by
  obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨y, hy, rest⟩ := Option.bind_eq_some_iff.mp rest
  exact Interval.sub_sound ieee (Interval.mul_sound ieee hp.1 hq.2 hx)
    (Interval.mul_sound ieee hp.2 hq.1 hy) rest

end Box

/-- Accept only a nonzero determinant whose sign survives all roundoff
enclosed by the fixed-width interval evaluation. -/
def guardedOrientation (a b q : Point Float) : Option Ordering := do
  let lower ← Box.point a
  let upper ← Box.point b
  let query ← Box.point q
  let direction ← Box.sub upper lower
  let offset ← Box.sub query lower
  let determinant ← Box.cross direction offset
  determinant.sign

theorem guardedOrientation_sound {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    (a b q : Point Float) {s : Ordering} (ran : guardedOrientation a b q = some s) :
    let d := (value b.x - value a.x) * (value q.y - value a.y) -
      (value b.y - value a.y) * (value q.x - value a.x)
    (s = .lt ∧ d < 0) ∨ (s = .gt ∧ 0 < d) := by
  obtain ⟨lower, ha, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨upper, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨query, hq, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨direction, hd, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨offset, ho, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨determinant, hc, hs⟩ := Option.bind_eq_some_iff.mp rest
  have lowerOk := Box.point_sound (value := value) ha
  have upperOk := Box.point_sound (value := value) hb
  have queryOk := Box.point_sound (value := value) hq
  have d := Box.sub_sound ieee upperOk lowerOk hd
  have o := Box.sub_sound ieee queryOk lowerOk ho
  exact Interval.sign_sound ieee (Box.cross_sound ieee d o hc) hs

-- Multiplying a wall intersection by its positive rise avoids division.
private def wallNumerator (lower upper : Box) (wall : Interval) : Option (Interval × Interval) := do
  let rise ← upper.y.sub lower.y
  let run ← upper.x.sub lower.x
  let offset ← wall.sub lower.y
  let start ← lower.x.mul rise
  let shift ← run.mul offset
  let num ← start.add shift
  return (num, rise)

/-- Compare two upward supports at a wall. Ambiguity is reported before a
thread or neighbor update can use the comparison. -/
def guardedWallLess (lower upper otherLower otherUpper : Box) (wall : Interval) : Option Bool := do
  let (a, ar) ← wallNumerator lower upper wall
  let (b, br) ← wallNumerator otherLower otherUpper wall
  let left ← a.mul br
  let right ← b.mul ar
  left.less right

private theorem wallNumerator_sound {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    {a b : Box} {wall num rise : Interval} {s : Segment ℝ} {y : ℝ}
    (lower : a.Encloses value s.lower) (upper : b.Encloses value s.upper)
    (height : wall.Encloses value y) (ran : wallNumerator a b wall = some (num, rise)) :
    num.Encloses value (s.xAt y * (s.upper.y - s.lower.y)) ∧
      rise.Encloses value (s.upper.y - s.lower.y) := by
  obtain ⟨r, hr, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨dx, hdx, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨off, hoff, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨start, hstart, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨shift, hshift, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨n, hn, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  have up := Interval.sub_sound ieee upper.2 lower.2 hr
  have run := Interval.sub_sound ieee upper.1 lower.1 hdx
  have dy := Interval.sub_sound ieee height lower.2 hoff
  have exactNum := Interval.add_sound ieee (Interval.mul_sound ieee lower.1 up hstart)
    (Interval.mul_sound ieee run dy hshift) hn
  refine ⟨?_, up⟩
  rw [Segment.xAt, add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr s.lower_lt_upper.ne')]
  exact exactNum

theorem guardedWallLess_sound {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    {a b c d : Box} {wall : Interval} {s t : Segment ℝ} {y : ℝ}
    (ha : a.Encloses value s.lower) (hb : b.Encloses value s.upper)
    (hc : c.Encloses value t.lower) (hd : d.Encloses value t.upper)
    (hw : wall.Encloses value y) {result : Bool}
    (ran : guardedWallLess a b c d wall = some result) :
    result = true ↔ s.xAt y < t.xAt y := by
  obtain ⟨⟨sn, sr⟩, hs, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨tn, tr⟩, ht, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨left, hl, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨right, hr, rest⟩ := Option.bind_eq_some_iff.mp rest
  have sGood := wallNumerator_sound ieee ha hb hw hs
  have tGood := wallNumerator_sound ieee hc hd hw ht
  rw [Interval.less_sound ieee (Interval.mul_sound ieee sGood.1 tGood.2 hl)
    (Interval.mul_sound ieee tGood.1 sGood.2 hr) rest]
  rw [mul_assoc, mul_assoc, mul_comm (t.upper.y - t.lower.y)]
  exact mul_lt_mul_iff_left₀ (mul_pos (sub_pos.mpr s.lower_lt_upper) (sub_pos.mpr t.lower_lt_upper))

private def finitePoint (p : Point Float) : Bool := p.x.isFinite && p.y.isFinite

private theorem finitePoint_y {p : Point Float} (ok : finitePoint p = true) :
    p.y.isFinite := (Bool.and_eq_true_iff.mp ok).2

/-- Compare the original coordinates lexicographically. In particular an
equal input height is resolved by x without a rounded numeric shear. -/
def guardedHeightLess (a b : Point Float) : Option Bool :=
  if finitePoint a && finitePoint b then
    if a.y < b.y then some true
    else if b.y < a.y then some false
    else some (decide (a.x < b.x))
  else none

theorem guardedHeightLess_sound {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    {a b : Point Float} {lt : Bool} (ran : guardedHeightLess a b = some lt) :
    lt = true ↔ value a.y < value b.y ∨ value a.y = value b.y ∧ value a.x < value b.x := by
  unfold guardedHeightLess at ran
  split at ran
  · rename_i finite
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp finite
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp ha
    obtain ⟨bx, bY⟩ := Bool.and_eq_true_iff.mp hb
    split at ran
    · rename_i below
      cases ran
      simp [(ieee.lt ay bY).mp below]
    · rename_i notBelow
      split at ran
      · rename_i above
        cases ran
        have above := (ieee.lt bY ay).mp above
        simp [above.not_gt, above.ne']
      · rename_i notAbove
        cases ran
        have eq : value a.y = value b.y := le_antisymm
          (le_of_not_gt fun h => notAbove ((ieee.lt bY ay).mpr h))
          (le_of_not_gt fun h => notBelow ((ieee.lt ay bY).mpr h))
        simp [eq, ieee.lt ax bx]
  · contradiction

/-- On a shared endpoint, use the direction toward the outgoing edge's
other end. The caller can establish the tie by original vertex ID. -/
def guardedDirectionalSide (a b query toward : Point Float) (incident : Bool) : Option Ordering :=
  guardedOrientation a b (if incident then toward else query)

theorem guardedDirectionalSide_sound {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    {a b q toward : Point Float} {s : Segment ℝ}
    (lower : Box.coords value a = s.lower) (upper : Box.coords value b = s.upper)
    {incident : Bool} (on : incident = true → s.orient (Box.coords value q) = 0)
    {side : Ordering} (ran : guardedDirectionalSide a b q toward incident = some side) :
    let base := s.orient (Box.coords value q)
    let d := s.orientDir
      ⟨value toward.x - value q.x, value toward.y - value q.y⟩
    let choice := if base = 0 then d else base
    (side = .lt ∧ choice < 0) ∨ (side = .gt ∧ 0 < choice) := by
  have spec (p : Point Float) (result : guardedOrientation a b p = some side) :
      (side = .lt ∧ s.orient (Box.coords value p) < 0) ∨
        (side = .gt ∧ 0 < s.orient (Box.coords value p)) := by
    simp only [Segment.orient, ← lower, ← upper, Box.coords]
    exact guardedOrientation_sound ieee a b p result
  dsimp only
  cases incident
  · have result := spec q ran
    rcases result with ⟨h, neg⟩ | ⟨h, pos⟩
    · simp [h, neg, ne_of_lt neg]
    · simp [h, pos, ne_of_gt pos]
  · have result := spec toward ran
    have base := on rfl
    have step : s.orientDir ⟨value toward.x - value q.x, value toward.y - value q.y⟩ =
        s.orient (Box.coords value toward) := by
      rw [← sub_zero (s.orient (Box.coords value toward)), ← base]
      simp only [Segment.orient, Segment.orientDir, Box.coords]
      ring
    simpa only [base, ite_true, step] using result

/-- Query the one-segment map using only fixed-width binary64 operations.
The endpoint wall comparisons are exact comparisons of finite input words.
A boundary query or inconclusive determinant produces no cell. -/
def locateFirstGuarded (lower upper query : Point Float) : Option CellId :=
  if finitePoint lower && finitePoint upper && finitePoint query then
    if lower.y < upper.y then
      if query.y < upper.y then
        if query.y < lower.y then some 3
        else if lower.y < query.y then
          match guardedOrientation lower upper query with
          | some .gt => some 5
          | some .lt => some 6
          | _ => none
        else none
      else if upper.y < query.y then some 2 else none
    else none
  else none

theorem locateFirstGuarded_refines {value : Float → ℝ}
    (ieee : Interval.RoundingContract value) (lower upper query : Point Float)
    {id : CellId} (ran : locateFirstGuarded lower upper query = some id) :
    ∃ h : value lower.y < value upper.y,
      (TrapezoidMap.insertFirst (⟨Box.coords value lower, Box.coords value upper, h⟩ :
        Segment ℝ)).locate (Box.coords value query) = some id := by
  unfold locateFirstGuarded at ran
  split at ran
  · rename_i finite
    rcases Bool.and_eq_true_iff.mp finite with ⟨endsOk, queryOk⟩
    rcases Bool.and_eq_true_iff.mp endsOk with ⟨lowerOk, upperOk⟩
    have a := finitePoint_y lowerOk
    have b := finitePoint_y upperOk
    have q := finitePoint_y queryOk
    split at ran
    · rename_i ordered
      refine ⟨(ieee.lt a b).mp ordered, ?_⟩
      rw [TrapezoidMap.insertFirst_evaluate]
      simp only [Box.coords, ← ieee.lt q b, ← ieee.lt q a, ← ieee.lt a q, ← ieee.lt b q]
      split_ifs at ran <;> try contradiction
      all_goals try (split_ifs <;> assumption)
      rename_i below notBelow above
      simp only [below, notBelow, above, ite_true, ite_false]
      cases hs : guardedOrientation lower upper query with
      | none => simp [hs] at ran
      | some s =>
        have sign := guardedOrientation_sound ieee lower upper query hs
        dsimp at sign
        rcases sign with ⟨rfl, neg⟩ | ⟨rfl, pos⟩
        · simpa [Segment.orient, Box.coords, neg, not_lt_of_gt neg, hs] using ran
        · simpa [Segment.orient, Box.coords, pos, hs] using ran
    · contradiction
  · contradiction

/-- Every successful fixed-width query is in the corresponding geometric
open cell, conditional only on the native IEEE rounding contract. -/
theorem locateFirstGuarded_sound {value : Float → ℝ}
    (ieee : Interval.RoundingContract value) (lower upper query : Point Float)
    {id : CellId} (ran : locateFirstGuarded lower upper query = some id) :
    ∃ h : value lower.y < value upper.y,
      (TrapezoidMap.insertFirst (⟨Box.coords value lower, Box.coords value upper, h⟩ :
        Segment ℝ)).Contains id (Box.coords value query) := by
  obtain ⟨h, located⟩ := locateFirstGuarded_refines ieee lower upper query ran
  exact ⟨h, (TrapezoidMap.insertFirst_locate_iff _ _ _).mp located⟩

private def exampleLower : Point Float := ⟨0, 0⟩
private def exampleUpper : Point Float := ⟨1, 2⟩

#guard locateFirstGuarded exampleLower exampleUpper ⟨0, 3⟩ == some 2
#guard locateFirstGuarded exampleLower exampleUpper ⟨0, -1⟩ == some 3
#guard locateFirstGuarded exampleLower exampleUpper ⟨0, 1⟩ == some 5
#guard locateFirstGuarded exampleLower exampleUpper ⟨1, 1⟩ == some 6
#guard locateFirstGuarded exampleLower exampleUpper ⟨0.5, 1⟩ == none
#guard locateFirstGuarded exampleLower exampleUpper ⟨Float.ofBits 0x7ff8000000000000, 3⟩ == none
#guard guardedHeightLess ⟨0, -0.0⟩ ⟨1, 0.0⟩ == some true
#guard guardedDirectionalSide exampleLower exampleUpper exampleLower ⟨0, 1⟩ true == some .gt
#guard (do
  let a ← Box.point ⟨0, 0⟩
  let b ← Box.point ⟨0, 2⟩
  let c ← Box.point ⟨1, 0⟩
  let d ← Box.point ⟨1, 2⟩
  let y ← Interval.point 1
  guardedWallLess a b c d y) == some true

-- The determinant rounds to zero even though the exact sign is negative.
#guard locateFirstGuarded exampleLower ⟨Float.ofBits 0x3ff0000000000001, 1⟩
  ⟨1, Float.ofBits 0x3feffffffffffffe⟩ == none

-- The endpoint difference overflows despite all input coordinates being finite.
#guard
  let wide := Float.ofBits 0x7fefffffffffffff
  locateFirstGuarded ⟨-wide, 0⟩ ⟨wide, 1⟩ ⟨0, 0.25⟩ == none

#guard
  let tiny := Float.ofBits 1
  locateFirstGuarded ⟨0, 0⟩ ⟨tiny, Float.ofBits 2⟩ ⟨0, tiny⟩ == none

end Seidel.IEEE.Binary64
