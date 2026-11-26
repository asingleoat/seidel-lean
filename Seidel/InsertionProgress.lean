import Seidel.EndpointStage

namespace Seidel.LinkedMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The upper endpoint stage succeeds, whether it opens a wall or reuses one. -/
theorem prepareUpper_spec {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (base : m.EndpointStage edges []) (noncrossing : NonCrossingPrefix (s :: edges))
    (heights : DistinctVertexHeights (s :: edges)) {fresh : Bool}
    (flag : fresh = true ↔ ¬ IsVertex edges s.upper) :
    ∃ n, m.prepareUpper s 0 fresh = some n ∧ n.EndpointStage edges [s.upper] := by
  cases fresh with
  | false =>
    have old : IsVertex edges s.upper := by
      by_contra absent
      have := flag.mpr absent
      contradiction
    exact ⟨m, rfl, base.reuse old⟩
  | true =>
    let down : Point K := ⟨-s.direction.x, -s.direction.y⟩
    have vertical : down.y ≠ 0 := neg_ne_zero.mpr (sub_pos.mpr s.lower_lt_upper).ne'
    obtain ⟨_, _, n, _, _, found, split, next⟩ := base.open_fresh_endpoint noncrossing heights
      (d := down) (Or.inr rfl) (flag.mp rfl) (by simp) vertical
    dsimp [down] at found
    exact ⟨n, by simp [prepareUpper, found, split, Option.bind], next⟩

private theorem short_lower_ray {edges : List (Segment K)} {s : Segment K}
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) :
    ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      s.StrictHeight (s.lower.y + ε * s.direction.y) ∧
      ¬ BeforeCutBoundary edges s (s.lower.advance s.direction ε) := by
  obtain ⟨r, hr, short⟩ := BeforeCutBoundary.avoids_above disjoint le_rfl s.lower_lt_upper
  have dy : 0 < s.direction.y := sub_pos.mpr s.lower_lt_upper
  refine ⟨r / s.direction.y, div_pos hr dy, fun ε he small => ?_⟩
  rw [← s.pointAt_lower, ← s.pointAt_advance_direction]
  exact short (ε * s.direction.y) (mul_pos he dy) ((lt_div_iff₀ dy).mp small)

private theorem seed_of_ray {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (prepared : m.PreparedGeometry edges s) (disjoint : ∀ t ∈ edges, s.NonCrossing t)
    (heights : DistinctVertexHeights (s :: edges)) {id : CellId} {c : Trapezoid K}
    (live : m.history.cell? id = some c) {δ : K} (positive : 0 < δ)
    (enters : ∀ ε, 0 < ε → ε < δ → c.Interior (s.lower.advance s.direction ε)) :
    c.bottom = some s.lower ∧ ∃ y, s.StrictHeight y ∧ c.Interior (s.pointAt y) := by
  obtain ⟨r, hr, short⟩ := short_lower_ray disjoint
  obtain ⟨ε, he, small⟩ := exists_between (lt_min positive hr)
  have strict := (short ε he (lt_min_iff.mp small).2).1
  have sample := enters ε he (lt_min_iff.mp small).1
  rw [← s.pointAt_lower, ← s.pointAt_advance_direction] at sample
  obtain ⟨b, _, hb, _, lower, _, _, _⟩ := prepared.slice_of_crossed disjoint live strict sample
  have weak := c.weakInterior_of_ray s.lower s.direction positive enters
  have level := le_antisymm (show b.y ≤ s.lower.y by simpa [hb] using weak.1) lower
  have origin := heights b s.lower ((prepared.bounds live).wall b (Or.inl hb)) ⟨s, by simp, Or.inl rfl⟩ level
  exact ⟨origin ▸ hb, ⟨_, strict, sample⟩⟩

/-- The lower endpoint stage returns the cell entered along the new segment.
For a fresh vertex this is the newly allocated upper child. For a reused
vertex this is the result of the directional history query. -/
theorem prepareLower_spec {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (upper : m.EndpointStage edges [s.upper]) (noncrossing : NonCrossingPrefix (s :: edges))
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) (heights : DistinctVertexHeights (s :: edges))
    {fresh : Bool} (flag : fresh = true ↔ ¬ IsVertex edges s.lower) :
    ∃ n id c y, m.prepareLower s 0 fresh = some (n, id) ∧
      n.EndpointStage edges [s.lower, s.upper] ∧ n.history.cell? id = some c ∧
      c.bottom = some s.lower ∧ s.StrictHeight y ∧ c.Interior (s.pointAt y) := by
  have vertical : 0 < s.direction.y := sub_pos.mpr s.lower_lt_upper
  cases fresh with
  | false =>
    have old : IsVertex edges s.lower := by
      by_contra absent
      have := flag.mpr absent
      contradiction
    have stage := upper.reuse old
    have prepared := stage.prepared (s := s)
    obtain ⟨r, hr, short⟩ := short_lower_ray disjoint
    obtain ⟨id, c, δ, live, positive, enters⟩ := prepared.realizes.exists_cell_on_ray
      s.lower s.direction hr (fun ε he hε => (short ε he hε).2)
    have located := TrapezoidMap.Locates.locateAlong_of_ray stage.locates vertical.ne' positive
      (fun ε he hε => ⟨c, live, enters ε he hε⟩)
    obtain ⟨bottom, y, strict, sample⟩ := seed_of_ray prepared disjoint heights live positive enters
    exact ⟨m, id, c, y, by simp [prepareLower, located, Option.bind], stage, live, bottom, strict, sample⟩
  | true =>
    have newHeight : ∀ p ∈ [s.upper], p.y ≠ s.lower.y := by
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact s.lower_lt_upper.ne'
    obtain ⟨id, c, n, live, inside, found, split, stage⟩ := upper.open_fresh_endpoint noncrossing heights
      (Or.inl rfl) (flag.mp rfl) newHeight vertical.ne'
    let child := { c with bottom := some s.lower }
    let childId := m.history.nodes.size + 1
    have childLive : n.history.cell? childId = some child := by
      simp [childId, child, openWall_cells upper.aligned live split]
    obtain ⟨δ, positive, enters⟩ := child.interior_along_from_bottom (d := s.direction) rfl rfl
      inside.2.1 inside.2.2 vertical
    obtain ⟨bottom, y, strict, sample⟩ := seed_of_ray stage.prepared disjoint heights childLive positive enters
    exact ⟨n, childId, child, y, by simp [prepareLower, found, split, childId, Option.bind],
      stage, childLive, bottom, strict, sample⟩

/-- Root-based insertion reaches the cut update for an admissible next edge.
The output is obtained using the actual executable wall and threading code. -/
theorem insert_succeeds_of_endpointStage {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (base : m.EndpointStage edges []) (newEdge : s ∉ edges)
    (noncrossing : NonCrossingPrefix (s :: edges)) (heights : DistinctVertexHeights (s :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges s.upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges s.lower) :
    ∃ (prepared : LinkedMap K) (start : CellId) (rows : List (CellId × Trapezoid K))
      (c : Trapezoid K) (y : K),
      prepared.EndpointStage edges [s.lower, s.upper] ∧ prepared.history.cell? start = some c ∧
      c.bottom = some s.lower ∧ s.StrictHeight y ∧ c.Interior (s.pointAt y) ∧
      prepared.findThreadFrom s start = some rows ∧
      m.insert s upperNew lowerNew = some (prepared.cutThread s rows) := by
  have disjoint (t : Segment K) (mem : t ∈ edges) : s.NonCrossing t :=
    noncrossing s (by simp) t (by simp [mem]) (fun eq => newEdge (eq.symm ▸ mem))
  obtain ⟨upper, first, upperStage⟩ := prepareUpper_spec base noncrossing heights upperFlag
  obtain ⟨prepared, start, c, y, second, stage, live, bottom, strict, inside⟩ :=
    prepareLower_spec upperStage noncrossing disjoint heights lowerFlag
  obtain ⟨rows, result⟩ := findThreadFrom_succeeds_of_geometry stage.prepared disjoint heights strict
    ⟨c, live, inside⟩
  exact ⟨prepared, start, rows, c, y, stage, live, bottom, strict, inside, result,
    by simp [insert, insertFrom, first, second, result, Option.bind]⟩

/-- The inserted segment misses the interior of every unvisited old cell. -/
theorem findThreadFrom_avoids_unvisited {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (prepared : m.PreparedGeometry edges s) (locates : m.history.Locates)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) (heights : DistinctVertexHeights (s :: edges))
    {start : CellId} {c : Trapezoid K} (live : m.history.cell? start = some c) (bottom : c.bottom = some s.lower)
    {a : K} (ha : s.StrictHeight a) (seed : c.Interior (s.pointAt a))
    {rows} (result : m.findThreadFrom s start = some rows) {id : CellId} {d : Trapezoid K}
    (hc : m.history.cell? id = some d) (unvisited : id ∉ rows.map Prod.fst) {q : Point K}
    (inside : d.Interior q) : ¬ s.OnSegment q := by
  intro onSegment
  have line := s.pointAt_eq_of_onSegment onSegment
  have lower : s.lower.y < q.y := lt_of_le_of_ne onSegment.1 (fun eq => by
    have hq : q = s.lower := by rw [← line, ← eq, Segment.pointAt_lower]
    exact prepared.realizes.interiorOff hc inside (BeforeCutBoundary.endpoint (Or.inl hq)))
  have upper : q.y < s.upper.y := lt_of_le_of_ne onSegment.2.1 (fun eq => by
    have hq : q = s.upper := by rw [← line, eq, Segment.pointAt_upper]
    exact prepared.realizes.interiorOff hc inside (BeforeCutBoundary.endpoint (Or.inr hq)))
  obtain ⟨row, hr, insideRow | ⟨p, hp, level⟩⟩ := findThreadFrom_row_or_wall prepared disjoint heights
    live bottom ha seed result ⟨lower, upper⟩
  · have hrLive := (findThreadFrom_spec.mp result).1.all_live row hr
    have eq := TrapezoidMap.Locates.unique locates q row.1 id
      ⟨row.2, hrLive, line ▸ insideRow⟩ ⟨d, hc, inside⟩
    exact unvisited (List.mem_map.mpr ⟨row, hr, eq⟩)
  · have cross := (findThreadFrom_crossesExtension_iff prepared disjoint heights live bottom ha seed result p).mp
      ⟨row, hr, hp, level ▸ upper⟩
    have vertex : IsVertex (s :: edges) p := (isVertex_cons _ _ _).mpr (Or.inr (Or.inr cross.1))
    exact prepared.realizes.interiorOff hc inside (Or.inr ⟨p, vertex, by simpa only [level, line] using cross.2.2⟩)

end Seidel.LinkedMap
