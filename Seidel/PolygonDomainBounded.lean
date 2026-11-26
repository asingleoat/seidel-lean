import Seidel.PolygonDomainSides
import Seidel.VisibilityBridge

namespace Seidel.PolygonDomain

/-- Open cells remain convex when any of their four bounds is absent. -/
theorem cell_convex (c : Trapezoid ℝ) : Convex ℝ (Barish.cellSet c) := by
  intro x hx y hy a b ha hb sum
  have h := c.interior_blend (a := Barish.ofPoint x) (b := Barish.ofPoint y) hx hy hb (by linarith)
  have eq : 1 - b = a := by linarith
  simpa only [Barish.cellSet, Set.mem_ofPred_eq, Barish.ofPoint, Point.blend, eq,
    Chazelle.Geometry.add_snd, Chazelle.Geometry.smul_snd,
    Chazelle.Geometry.add_fst, Chazelle.Geometry.smul_fst] using h

/-- If one point of a live cell is in the domain, then all four of its bounds
are finite. Unbounded lateral slices would escape the bounded outer polygon,
and a finite support bounds all heights between the bottom and top walls. -/
theorem finite_bounds_of_filled {d : PolygonDomain} (valid : d.Valid) {c : Trapezoid ℝ}
    {edges : List (Segment ℝ)} {V : Point ℝ → Prop} (bounds : c.BoundsFrom edges V)
    (off : ∀ z ∈ Barish.cellSet c, z ∉ d.boundary)
    {p : Point ℝ} (within : c.Interior p) (inside : Barish.point p ∈ d.filled) :
    ∃ b t l r, c.bottom = some b ∧ c.top = some t ∧ c.left = some l ∧ c.right = some r := by
  obtain ⟨R, bounded⟩ := Chazelle.Jordan.filled_bounded d.outer
  have restrict {q : Point ℝ} (h : c.Interior q) : -R ≤ q.x ∧ q.x ≤ R := by
    have mem := (same_filled valid (cell_convex c).isPreconnected off
      (a := Barish.point p) (b := Barish.point q) within h).mp inside
    exact abs_le.mp (bounded _ mem.1).1
  have left : ∃ l, c.left = some l := by
    cases hl : c.left with
    | some l => exact ⟨_, rfl⟩
    | none =>
      let x := min p.x (-R) - 1
      have low : x < p.x := (sub_lt_self _ zero_lt_one).trans_le (min_le_left ..)
      have far : x < -R := (sub_lt_self _ zero_lt_one).trans_le (min_le_right ..)
      have inCell : c.Interior ⟨x, p.y⟩ := by
        refine ⟨within.1, within.2.1, by simp [hl], ?_⟩
        cases hr : c.right with
        | none => trivial
        | some r => exact low.trans (by simpa [hr] using within.2.2.2)
      exact (far.not_ge (restrict inCell).1).elim
  have right : ∃ r, c.right = some r := by
    cases hr : c.right with
    | some r => exact ⟨_, rfl⟩
    | none =>
      let x := max p.x R + 1
      have high : p.x < x := (le_max_left ..).trans_lt (lt_add_one _)
      have far : R < x := (le_max_right ..).trans_lt (lt_add_one _)
      have inCell : c.Interior ⟨x, p.y⟩ := by
        refine ⟨within.1, within.2.1, ?_, by simp [hr]⟩
        cases hl : c.left with
        | none => trivial
        | some l => exact (show l.xAt p.y < p.x by simpa [hl] using within.2.2.1).trans high
      exact (far.not_ge (restrict inCell).2).elim
  obtain ⟨l, hl⟩ := left
  obtain ⟨r, hr⟩ := right
  have spans := (bounds.side l (Or.inl hl)).2
  cases hb : c.bottom with
  | none =>
    let y := min (l.lower.y - 1) p.y
    have between : c.BetweenWallsClosed y := by
      refine ⟨by simp [hb], ?_⟩
      cases ht : c.top with
      | none => trivial
      | some t => exact (min_le_right ..).trans (show p.y < t.y by simpa [ht] using within.2.1).le
    exact ((spans y between).1.not_gt ((min_le_left ..).trans_lt (sub_lt_self _ zero_lt_one))).elim
  | some b =>
    cases ht : c.top with
    | some t => exact ⟨b, t, l, r, rfl, rfl, hl, hr⟩
    | none =>
      let y := max (l.upper.y + 1) p.y
      have low : b.y ≤ y := (show b.y < p.y by simpa [hb] using within.1).le.trans (le_max_right ..)
      have between : c.BetweenWallsClosed y := ⟨by simpa [hb] using low, by simp [ht]⟩
      exact ((spans y between).2.not_gt ((lt_add_one _).trans_le (le_max_left ..))).elim

end Seidel.PolygonDomain
