import Seidel.PolygonParity

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Trapezoid

/-- Sample a cell with four finite bounds at the midpoint of its height
range and the midpoint between its supports at that height. -/
def sampleBounded (c : Trapezoid K) : Option (Point K) := do
  let b ← c.bottom
  let t ← c.top
  let l ← c.left
  let r ← c.right
  let y := (b.y + t.y) / 2
  return ⟨(l.xAt y + r.xAt y) / 2, y⟩

private theorem midpoint_between {a b : K} (order : a < b) :
    a < (a + b) / 2 ∧ (a + b) / 2 < b := by
  have twoPos : (0 : K) < 2 := by norm_num
  constructor
  · apply (lt_div_iff₀ twoPos).mpr
    rw [mul_two]
    exact add_lt_add_right order a
  · apply (div_lt_iff₀ twoPos).mpr
    rw [mul_two]
    exact add_lt_add_left order b

/-- A live cell with all four finite bounds has an interior sample point. -/
theorem sampleBounded_interior {c : Trapezoid K} {edges : List (Segment K)} {V : Point K → Prop}
    (bounds : c.BoundsFrom edges V) (nc : NonCrossingPrefix edges)
    {b t : Point K} {l r : Segment K}
    (bot : c.bottom = some b) (top : c.top = some t)
    (left : c.left = some l) (right : c.right = some r)
    {p : Point K} (inside : c.Interior p) :
    ∃ q, c.sampleBounded = some q ∧ c.Interior q := by
  have bp : b.y < p.y := by simpa [bot] using inside.1
  have pt : p.y < t.y := by simpa [top] using inside.2.1
  have lp : l.xAt p.y < p.x := by simpa [left] using inside.2.2.1
  have pr : p.x < r.xAt p.y := by simpa [right] using inside.2.2.2
  have different : l ≠ r := fun h => (lp.trans pr).ne (congrArg (fun s => s.xAt p.y) h)
  let y := (b.y + t.y) / 2
  obtain ⟨below, above⟩ := midpoint_between (bp.trans pt)
  have yBounds : c.BetweenWalls y := by simpa [BetweenWalls, bot, top] using And.intro below above
  have pBounds : c.BetweenWalls p.y := ⟨inside.1, inside.2.1⟩
  have order := Segment.xAt_order_on_overlap
    (nc l (bounds.side l (Or.inl left)).1 r (bounds.side r (Or.inr right)).1 different)
    (bounds.strictHeight (Or.inl left) pBounds) (bounds.strictHeight (Or.inr right) pBounds)
    (bounds.strictHeight (Or.inl left) yBounds) (bounds.strictHeight (Or.inr right) yBounds) (lp.trans pr)
  obtain ⟨xl, xr⟩ := midpoint_between order
  exact ⟨⟨(l.xAt y + r.xAt y) / 2, y⟩, by simp [sampleBounded, bot, top, left, right, y],
    ⟨yBounds.1, yBounds.2, by simpa [left] using xl, by simpa [right] using xr⟩⟩

end Trapezoid

namespace Polygon

variable (P : Polygon K)

private theorem span_intercepts (xs : List K) (x : K) :
    ∃ lo hi, lo < x ∧ x < hi ∧ ∀ a ∈ xs, lo < a ∧ a < hi := by
  induction xs with
  | nil =>
    exact ⟨x - 1, x + 1, sub_lt_self _ zero_lt_one, lt_add_one _, by simp⟩
  | cons a xs ih =>
    obtain ⟨lo, hi, low, high, inside⟩ := ih
    refine ⟨min lo (a - 1), max hi (a + 1), (min_le_left ..).trans_lt low,
      high.trans_le (le_max_left ..), ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | tail
    · exact ⟨(min_le_right ..).trans_lt (sub_lt_self _ zero_lt_one),
        (lt_add_one _).trans_le (le_max_right ..)⟩
    · exact ⟨(min_le_left ..).trans_lt (inside b tail).1,
        (inside b tail).2.trans_le (le_max_left ..)⟩

/-- A cell containing a polygon-interior point has four finite bounds. -/
theorem inside_bounded_cell {m : TrapezoidMap K} (realizes : m.Realizes P.edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c)
    (bounds : c.BoundsFrom P.edges (IsVertex P.edges))
    {p : Point K} (pIn : c.Interior p) (inPolygon : P.Inside p) :
    ∃ b t l r, c.bottom = some b ∧ c.top = some t ∧ c.left = some l ∧ c.right = some r := by
  obtain ⟨lo, hi, low, high, range⟩ := span_intercepts (P.edges.map (·.xAt p.y)) p.x
  have far (s : Segment K) (hs : s ∈ P.edges) : lo < s.xAt p.y ∧ s.xAt p.y < hi :=
    range _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have left : ∃ l, c.left = some l := by
    cases hl : c.left with
    | some l => exact ⟨l, rfl⟩
    | none =>
      let q : Point K := ⟨lo, p.y⟩
      have inside : c.Interior q := by
        refine ⟨pIn.1, pIn.2.1, by simp [hl], ?_⟩
        cases hr : c.right with
        | none => trivial
        | some r => exact low.trans (by simpa [hr] using pIn.2.2.2)
      have zero : P.rayIntersectionCount q = 0 := by
        have empty : (P.edges.filter fun s => decide (s.CrossesLeftRay q)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro s hs cross
          exact (far s hs).1.not_gt (of_decide_eq_true cross).2.2
        simp [rayIntersectionCount, empty]
      have parity := P.same_cell_parity realizes live pIn inside
      rw [inPolygon.2, zero] at parity
      contradiction
  have right : ∃ r, c.right = some r := by
    cases hr : c.right with
    | some r => exact ⟨r, rfl⟩
    | none =>
      let q : Point K := ⟨hi, p.y⟩
      have inside : c.Interior q := by
        refine ⟨pIn.1, pIn.2.1, ?_, by simp [hr]⟩
        cases hl : c.left with
        | none => trivial
        | some l => exact (show l.xAt p.y < p.x by simpa [hl] using pIn.2.2.1).trans high
      have zero := P.even_far_right q (fun s hs => (far s hs).2)
      have parity := P.same_cell_parity realizes live pIn inside
      rw [inPolygon.2, zero] at parity
      contradiction
  obtain ⟨l, hl⟩ := left
  obtain ⟨r, hr⟩ := right
  let spans := (bounds.side l (Or.inl hl)).2
  have bottom : ∃ b, c.bottom = some b := by
    cases hb : c.bottom with
    | some b => exact ⟨b, rfl⟩
    | none =>
      let y := min (l.lower.y - 1) p.y
      have valid : c.BetweenWallsClosed y := by
        refine ⟨by simp [hb], ?_⟩
        cases ht : c.top with
        | none => trivial
        | some t => exact (min_le_right ..).trans (show p.y < t.y by simpa [ht] using pIn.2.1).le
      exact ((spans y valid).1.not_gt ((min_le_left ..).trans_lt (sub_lt_self _ zero_lt_one))).elim
  have top : ∃ t, c.top = some t := by
    cases ht : c.top with
    | some t => exact ⟨t, rfl⟩
    | none =>
      let y := max (l.upper.y + 1) p.y
      have valid : c.BetweenWallsClosed y := by
        refine ⟨?_, by simp [ht]⟩
        cases hb : c.bottom with
        | none => trivial
        | some b => exact (show b.y < p.y by simpa [hb] using pIn.1).le.trans (le_max_right ..)
      exact ((spans y valid).2.not_gt ((lt_add_one _).trans_le (le_max_left ..))).elim
  obtain ⟨b, hb⟩ := bottom
  obtain ⟨t, ht⟩ := top
  exact ⟨b, t, l, r, hb, ht, hl, hr⟩

/-- Classify a cell by casting one reference ray through an interior sample.
This specification scans all polygon edges for that ray. -/
def sampleIsInside (c : Trapezoid K) : Bool :=
  match c.sampleBounded with
  | some q => decide (P.rayIntersectionCount q % 2 = 1)
  | none => false

/-- The reference classifier recognizes exactly the live polygon-interior cells. -/
theorem sampleIsInside_spec (simple : P.Simple)
    {m : TrapezoidMap K} (realizes : m.Realizes P.edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c)
    (bounds : c.BoundsFrom P.edges (IsVertex P.edges)) :
    P.sampleIsInside c = true ↔ ∃ q, c.Interior q ∧ P.Inside q := by
  have sample {b t l r} (hb : c.bottom = some b) (ht : c.top = some t)
      (hl : c.left = some l) (hr : c.right = some r) :
      ∃ q, c.sampleBounded = some q ∧ c.Interior q := by
    obtain ⟨p, inside⟩ := realizes.nonempty live
    exact c.sampleBounded_interior bounds (P.noncrossing_edges simple) hb ht hl hr inside
  constructor
  · intro isInside
    have finite : ∃ b t l r, c.bottom = some b ∧ c.top = some t ∧ c.left = some l ∧ c.right = some r := by
      cases hb : c.bottom <;> cases ht : c.top <;> cases hl : c.left <;> cases hr : c.right <;>
        simp_all [sampleIsInside, Trapezoid.sampleBounded]
    obtain ⟨b, t, l, r, hb, ht, hl, hr⟩ := finite
    obtain ⟨q, atSample, inside⟩ := sample hb ht hl hr
    have parity : P.rayIntersectionCount q % 2 = 1 := by simpa [sampleIsInside, atSample] using isInside
    exact ⟨q, inside, fun h => realizes.interiorOff live inside (Or.inl h), parity⟩
  · rintro ⟨q, qIn, qInside⟩
    obtain ⟨b, t, l, r, hb, ht, hl, hr⟩ := P.inside_bounded_cell realizes live bounds qIn qInside
    obtain ⟨p, atSample, inside⟩ := sample hb ht hl hr
    have parity := ((P.same_cell_inside realizes live qIn inside).mp qInside).2
    simp [sampleIsInside, atSample, parity]

end Polygon
end Seidel
