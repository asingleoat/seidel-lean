import Seidel.Geometry

namespace Seidel
namespace Trapezoid

variable {K : Type} [Field K] [LinearOrder K]

private def combineBounds (combine : K → K → K) : Option K → Option K → Option K
  | none, b => b
  | some a, none => some a
  | some a, some b => some (combine a b)

omit [Field K] in
private theorem lower_combine (a b : Option K) (x : K) :
    (combineBounds max a b).elim True (· < x) ↔ a.elim True (· < x) ∧ b.elim True (· < x) := by
  cases a <;> cases b <;> simp [combineBounds]

omit [Field K] in
private theorem upper_combine (a b : Option K) (x : K) :
    (combineBounds min a b).elim True (x < ·) ↔ a.elim True (x < ·) ∧ b.elim True (x < ·) := by
  cases a <;> cases b <;> simp [combineBounds]

private def overlapAt (a b : Trapezoid K) (y : K) : Bool :=
  let left := combineBounds max (a.left.map (·.xAt y)) (b.left.map (·.xAt y))
  let right := combineBounds min (a.right.map (·.xAt y)) (b.right.map (·.xAt y))
  match left, right with
  | some lo, some hi => decide (lo < hi)
  | _, _ => true

/-- A pair of cells share the horizontal side identified by the same wall
origin and have an overlap of positive width on it. -/
def sharesWallAbove (lower upper : Trapezoid K) : Bool :=
  match lower.top, upper.bottom with
  | some p, some q => decide (p = q) && overlapAt lower upper p.y
  | _, _ => false

variable [IsStrictOrderedRing K]

private theorem overlapAt_iff (a b : Trapezoid K) (y : K) :
    overlapAt a b y = true ↔ ∃ x, a.OpenSlice y x ∧ b.OpenSlice y x := by
  unfold overlapAt
  let left := combineBounds max (a.left.map (·.xAt y)) (b.left.map (·.xAt y))
  let right := combineBounds min (a.right.map (·.xAt y)) (b.right.map (·.xAt y))
  change (match left, right with | some lo, some hi => decide (lo < hi) | _, _ => true) = true ↔ _
  have hc (x : K) : left.elim True (· < x) ∧ right.elim True (x < ·) ↔
      a.OpenSlice y x ∧ b.OpenSlice y x := by
    simp only [left, right, lower_combine, upper_combine, Trapezoid.OpenSlice, Option.elim_map]
    tauto
  simp_rw [← hc]
  cases left with
  | none =>
    cases right with
    | none => exact ⟨fun _ => ⟨0, trivial, trivial⟩, fun _ => rfl⟩
    | some hi => exact ⟨fun _ => ⟨hi - 1, trivial, sub_lt_self _ zero_lt_one⟩, fun _ => rfl⟩
  | some lo =>
    cases right with
    | none => exact ⟨fun _ => ⟨lo + 1, lt_add_of_pos_right _ zero_lt_one, trivial⟩, fun _ => rfl⟩
    | some hi =>
      simp only [decide_eq_true_eq, Option.elim]
      constructor
      · intro h
        refine ⟨(lo + hi) / 2, ?_, ?_⟩
        · rw [lt_div_iff₀ (by simp : (0 : K) < 2), mul_two]
          exact add_lt_add_right h _
        · rw [div_lt_iff₀ (by simp : (0 : K) < 2), mul_two]
          exact add_lt_add_left h _
      · rintro ⟨_, hl, hr⟩
        exact hl.trans hr

theorem sharesWallAbove_iff (a b : Trapezoid K) :
    a.sharesWallAbove b = true ↔ a.SharesWallAbove b := by
  cases ht : a.top with
  | none => simp [sharesWallAbove, SharesWallAbove, ht]
  | some p =>
    cases hb : b.bottom with
    | none => simp [sharesWallAbove, SharesWallAbove, ht, hb]
    | some q =>
      simp only [sharesWallAbove, ht, hb, Bool.and_eq_true, decide_eq_true_eq, overlapAt_iff]
      constructor
      · rintro ⟨rfl, x, ha, hb'⟩
        exact ⟨p, ht, hb, x, ha, hb'⟩
      · rintro ⟨wall, htw, hbw, x, ha, hb'⟩
        have he := Option.some.inj (ht.symm.trans htw)
        subst wall
        exact ⟨(Option.some.inj (hb.symm.trans hbw)).symm, x, ha, hb'⟩

end Trapezoid
end Seidel
