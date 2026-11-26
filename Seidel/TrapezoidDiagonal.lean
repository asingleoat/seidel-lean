import Seidel.NeighborDegree

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Trapezoid

/-- The top-to-bottom diagonal candidate of a bounded cell. If both origins
lie on a single lateral edge, that edge is already part of the boundary. -/
def diagonal? (c : Trapezoid K) : Option (Segment K) := do
  let b ← c.bottom
  let p ← c.top
  if h : b.y < p.y then
    let d : Segment K := ⟨b, p, h⟩
    if c.left = some d ∨ c.right = some d then none else some d
  else none

omit [Field K] [IsStrictOrderedRing K] in
theorem diagonal?_walls {c : Trapezoid K} {d : Segment K} (computed : c.diagonal? = some d) :
    c.bottom = some d.lower ∧ c.top = some d.upper ∧ c.left ≠ some d ∧ c.right ≠ some d := by
  cases bottom : c.bottom with
  | none => simp [diagonal?, bottom] at computed
  | some b =>
    cases top : c.top with
    | none => simp [diagonal?, bottom, top, Option.bind] at computed
    | some p =>
      by_cases height : b.y < p.y
      · let diag : Segment K := ⟨b, p, height⟩
        by_cases same : c.left = some diag ∨ c.right = some diag
        · dsimp [diag] at same
          simp [diagonal?, bottom, top, Option.bind, height, same] at computed
        · have selected : c.diagonal? = some diag := by
            change ¬(c.left = some (⟨b, p, height⟩ : Segment K) ∨ c.right = some ⟨b, p, height⟩) at same
            simp [diagonal?, bottom, top, Option.bind, height, same, diag]
          have eq := Option.some.inj (selected.symm.trans computed)
          subst d
          exact ⟨rfl, rfl, fun h => same (Or.inl h), fun h => same (Or.inr h)⟩
      · simp [diagonal?, bottom, top, Option.bind, height] at computed

end Trapezoid

namespace TrapezoidMap

private theorem support_eq_of_two_origins {edges : List (Segment K)} (noncrossing : NonCrossingPrefix edges)
    {c : Trapezoid K} (bounds : c.BoundsFrom edges (IsVertex edges)) {d t : Segment K}
    (lower : IsVertex edges d.lower) (upper : IsVertex edges d.upper)
    (side : c.left = some t ∨ c.right = some t)
    (lo : c.BetweenWallsClosed d.lower.y) (hi : c.BetweenWallsClosed d.upper.y)
    (lowerHit : d.lower.x = t.xAt d.lower.y) (upperHit : d.upper.x = t.xAt d.upper.y) : t = d := by
  obtain ⟨mem, heights⟩ := bounds.side t side
  have low := heights d.lower.y lo
  have high := heights d.upper.y hi
  have a := vertex_on_segment_is_endpoint noncrossing mem lower ⟨low.1, low.2, lowerHit⟩
  have b := vertex_on_segment_is_endpoint noncrossing mem upper ⟨high.1, high.2, upperHit⟩
  have lowerEq : d.lower = t.lower := a.resolve_right (fun eq =>
    (d.lower_lt_upper.trans_le high.2).ne (congrArg Point.y eq))
  have upperEq : d.upper = t.upper := b.resolve_left (fun eq =>
    (low.1.trans_lt d.lower_lt_upper).ne (congrArg Point.y eq).symm)
  cases t
  cases d
  simp_all

/-- The relative interior of a computed diagonal lies strictly in its
trapezoid. In particular, it crosses no polygon edge or live horizontal wall. -/
theorem diagonal?_interior {m : TrapezoidMap K} {edges : List (Segment K)}
    (realizes : m.Realizes edges) (noncrossing : NonCrossingPrefix edges) (heights : DistinctVertexHeights edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c) (bounds : c.BoundsFrom edges (IsVertex edges))
    {d : Segment K} (computed : c.diagonal? = some d) {q : Point K} (on : d.OnSegment q)
    (strict : d.StrictHeight q.y) : c.Interior q := by
  obtain ⟨bottom, top, noLeft, noRight⟩ := Trapezoid.diagonal?_walls computed
  have low := wall_origin_weak realizes noncrossing heights live bounds (Or.inl bottom)
  have high := wall_origin_weak realizes noncrossing heights live bounds (Or.inr top)
  have notBoth {t : Segment K} (member : c.left = some t ∨ c.right = some t)
      (lower : d.lower.x = t.xAt d.lower.y) (upper : d.upper.x = t.xAt d.upper.y) : t = d :=
    support_eq_of_two_origins noncrossing bounds (bounds.wall _ (Or.inl bottom)) (bounds.wall _ (Or.inr top))
      member ⟨low.1, low.2.1⟩ ⟨high.1, high.2.1⟩ lower upper
  have left : c.left.elim True (fun s => s.xAt d.lower.y < d.lower.x ∨ s.xAt d.upper.y < d.upper.x) := by
    cases hl : c.left with
    | none => trivial
    | some t =>
      change t.xAt d.lower.y < d.lower.x ∨ t.xAt d.upper.y < d.upper.x
      by_contra! neg
      have eqL := le_antisymm neg.1 (show t.xAt d.lower.y ≤ d.lower.x by simpa [hl] using low.2.2.1)
      have eqH := le_antisymm neg.2 (show t.xAt d.upper.y ≤ d.upper.x by simpa [hl] using high.2.2.1)
      exact noLeft (hl.trans (congrArg some (notBoth (Or.inl hl) eqL eqH)))
  have right : c.right.elim True (fun s => d.lower.x < s.xAt d.lower.y ∨ d.upper.x < s.xAt d.upper.y) := by
    cases hr : c.right with
    | none => trivial
    | some t =>
      change d.lower.x < t.xAt d.lower.y ∨ d.upper.x < t.xAt d.upper.y
      by_contra! neg
      have eqL := le_antisymm (show d.lower.x ≤ t.xAt d.lower.y by simpa [hr] using low.2.2.2) neg.1
      have eqH := le_antisymm (show d.upper.x ≤ t.xAt d.upper.y by simpa [hr] using high.2.2.2) neg.2
      exact noRight (hr.trans (congrArg some (notBoth (Or.inr hr) eqL eqH)))
  obtain ⟨u, nonnegative, leOne, rfl⟩ := (d.onSegment_iff_blend q).mp on
  have pos : 0 < u := lt_of_le_of_ne nonnegative (fun eq => by
    subst u
    simpa [Point.blend] using strict.1)
  have belowOne : u < 1 := lt_of_le_of_ne leOne (fun eq => by
    subst u
    simpa [Point.blend] using strict.2)
  exact c.interior_blend_wall_origins bottom top d.lower_lt_upper low high left right pos belowOne

/-- A diagonal candidate intersects a boundary edge only at a common endpoint. -/
theorem diagonal?_nonCrossing_edge {m : TrapezoidMap K} {edges : List (Segment K)}
    (realizes : m.Realizes edges) (noncrossing : NonCrossingPrefix edges) (heights : DistinctVertexHeights edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c) (bounds : c.BoundsFrom edges (IsVertex edges))
    {d t : Segment K} (computed : c.diagonal? = some d) (mem : t ∈ edges) : d.NonCrossing t := by
  intro q onD onT
  obtain ⟨bottom, top, _, _⟩ := Trapezoid.diagonal?_walls computed
  rcases d.onSegment_cases onD with (rfl | rfl) | strict
  ·
    exact ⟨Or.inl rfl, vertex_on_segment_is_endpoint noncrossing mem (bounds.wall _ (Or.inl bottom)) onT⟩
  ·
    exact ⟨Or.inr rfl, vertex_on_segment_is_endpoint noncrossing mem (bounds.wall _ (Or.inr top)) onT⟩
  · exact (realizes.interiorOff live (diagonal?_interior realizes noncrossing heights live bounds computed onD strict)
      (Or.inl ⟨t, mem, onT⟩)).elim

private theorem diagonal_endpoint_on_boundary {edges : List (Segment K)} {c : Trapezoid K}
    (bounds : c.BoundsFrom edges (IsVertex edges)) {d : Segment K} (computed : c.diagonal? = some d)
    {q : Point K} (endpoint : q = d.lower ∨ q = d.upper) : OnMapBoundary edges q := by
  obtain ⟨bottom, top, _, _⟩ := Trapezoid.diagonal?_walls computed
  have vertex : IsVertex edges q := by
    rcases endpoint with rfl | rfl
    · exact bounds.wall _ (Or.inl bottom)
    · exact bounds.wall _ (Or.inr top)
  obtain ⟨t, mem, endOfT⟩ := vertex
  exact Or.inl ⟨t, mem, t.onSegment_at_endpoint endOfT⟩

/-- The diagonal candidates of distinct open cells intersect only at common
endpoints. Hence restricting to polygon-interior cells keeps them noncrossing. -/
theorem diagonals_nonCrossing {m : TrapezoidMap K} {edges : List (Segment K)}
    (realizes : m.Realizes edges) (noncrossing : NonCrossingPrefix edges) (heights : DistinctVertexHeights edges)
    (unique : ∀ q i j, m.Contains i q → m.Contains j q → i = j)
    {i j : CellId} (distinct : i ≠ j) {c e : Trapezoid K}
    (cLive : m.cell? i = some c) (eLive : m.cell? j = some e)
    (cBounds : c.BoundsFrom edges (IsVertex edges)) (eBounds : e.BoundsFrom edges (IsVertex edges))
    {d f : Segment K} (dComputed : c.diagonal? = some d) (fComputed : e.diagonal? = some f) :
    d.NonCrossing f := by
  intro q dHit fHit
  rcases d.onSegment_cases dHit with dEnd | dInside <;> rcases f.onSegment_cases fHit with fEnd | fInside
  · exact ⟨dEnd, fEnd⟩
  · have inside := diagonal?_interior realizes noncrossing heights eLive eBounds fComputed fHit fInside
    exact (realizes.interiorOff eLive inside (diagonal_endpoint_on_boundary cBounds dComputed dEnd)).elim
  · have inside := diagonal?_interior realizes noncrossing heights cLive cBounds dComputed dHit dInside
    exact (realizes.interiorOff cLive inside (diagonal_endpoint_on_boundary eBounds fComputed fEnd)).elim
  · have first := diagonal?_interior realizes noncrossing heights cLive cBounds dComputed dHit dInside
    have second := diagonal?_interior realizes noncrossing heights eLive eBounds fComputed fHit fInside
    exact (distinct (unique q i j ⟨c, cLive, first⟩ ⟨e, eLive, second⟩)).elim

end TrapezoidMap
end Seidel
