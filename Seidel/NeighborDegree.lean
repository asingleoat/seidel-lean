import Seidel.Neighbors
import Seidel.CellBounds
import Seidel.Determinacy
import Seidel.BoundaryUpdate

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private inductive WallSide where
  | bottom | top

private def WallSide.wall (side : WallSide) (c : Trapezoid K) :=
  match side with | .bottom => c.bottom | .top => c.top

private def WallSide.direction (side : WallSide) : Point K :=
  match side with | .bottom => ⟨0, 1⟩ | .top => ⟨0, -1⟩

omit [IsStrictOrderedRing K] in
private theorem wall_height {side : WallSide} {c : Trapezoid K} {p : Point K}
    (wall : side.wall c = some p) (nonempty : ∃ q, c.Interior q) :
    c.BetweenWallsClosed p.y ∧
    (match side with | .bottom => c.top.elim True (fun u => p.y < u.y)
                     | .top => c.bottom.elim True (fun l => l.y < p.y)) := by
  obtain ⟨q, low, high, _⟩ := nonempty
  cases side with
  | bottom =>
    change c.bottom = some p at wall
    cases ht : c.top with
    | none => simp [Trapezoid.BetweenWallsClosed, wall, ht]
    | some t =>
      have h := (show p.y < q.y by simpa [wall] using low).trans (show q.y < t.y by simpa [ht] using high)
      simp [Trapezoid.BetweenWallsClosed, wall, ht, h, h.le]
  | top =>
    change c.top = some p at wall
    cases hb : c.bottom with
    | none => simp [Trapezoid.BetweenWallsClosed, wall, hb]
    | some b =>
      have h := (show b.y < q.y by simpa [hb] using low).trans (show q.y < p.y by simpa [wall] using high)
      simp [Trapezoid.BetweenWallsClosed, wall, hb, h, h.le]

private theorem enter_wall {side : WallSide} {c : Trapezoid K} {p : Point K} {x : K}
    (wall : side.wall c = some p) (nonempty : ∃ q, c.Interior q) (slice : c.OpenSlice p.y x) :
    ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      c.Interior ((Point.mk x p.y).advance side.direction ε) := by
  have other := (wall_height wall nonempty).2
  cases side with
  | bottom => exact Trapezoid.interior_along_from_bottom wall rfl other slice zero_lt_one
  | top =>
    let expanded := { c with top := none }
    have inside : expanded.Interior ⟨x, p.y⟩ := ⟨other, trivial, slice⟩
    obtain ⟨δ, hδ, stays⟩ := expanded.interior_stays_along _ (WallSide.top.direction) inside
    refine ⟨δ, hδ, fun ε he hr => ?_⟩
    obtain ⟨low, _, sides⟩ := stays ε he hr
    refine ⟨low, ?_, sides⟩
    change c.top = some p at wall
    simpa [wall, Point.advance, WallSide.direction] using (sub_lt_self p.y he)

private theorem wall_facet {side : WallSide} {c : Trapezoid K} {p : Point K} {x : K}
    (wall : side.wall c = some p) (nonempty : ∃ q, c.Interior q) (slice : c.OpenSlice p.y x) :
    c.OnFacet ⟨x, p.y⟩ := by
  obtain ⟨low, high⟩ := (wall_height wall nonempty).1
  apply (c.onFacet_iff _).mpr
  constructor
  · refine ⟨low, high, ?_, ?_⟩
    · cases hl : c.left with
      | none => trivial
      | some t => exact (show t.xAt p.y < x by simpa [hl] using slice.1).le
    · cases hr : c.right with
      | none => trivial
      | some t => exact (show x < t.xAt p.y by simpa [hr] using slice.2).le
  · rintro ⟨lo, hi, _⟩
    cases side with
    | bottom => change c.bottom = some p at wall; simp [wall] at lo
    | top => change c.top = some p at wall; simp [wall] at hi

private theorem between_avoiding (xs : List K) {l r : K} (h : l < r) :
    ∃ x, l < x ∧ x < r ∧ x ∉ xs := by
  induction xs generalizing r with
  | nil => obtain ⟨x, hx, hy⟩ := exists_between h; exact ⟨x, hx, hy, by simp⟩
  | cons v vs ih =>
    by_cases hv : l < v
    · obtain ⟨x, hx, hy, no⟩ := ih (lt_min h hv)
      exact ⟨x, hx, hy.trans_le (min_le_left ..), fun mem =>
        (List.mem_cons.mp mem).elim (hy.trans_le (min_le_right ..)).ne no⟩
    · obtain ⟨x, hx, hy, no⟩ := ih h
      exact ⟨x, hx, hy, fun mem => (List.mem_cons.mp mem).elim (fun eq => hv (eq ▸ hx)) no⟩

/-- A neighbor's open wall interval contains a point on the originating
vertex's extension, away from the vertex and every segment intercept. -/
private theorem extension_witness {m : TrapezoidMap K} {edges : List (Segment K)}
    (valid : m.Realizes edges) (heights : DistinctVertexHeights edges)
    {id : CellId} {c : Trapezoid K} {side : WallSide} {p : Point K}
    (live : m.cell? id = some c) (wall : side.wall c = some p) (vertex : IsVertex edges p)
    {x : K} (slice : c.OpenSlice p.y x) :
    ∃ w, w ≠ p.x ∧ c.OpenSlice p.y w ∧ OnExtension edges p ⟨w, p.y⟩ := by
  have room : ∃ r, x < r ∧ ∀ w, x < w → w < r → c.OpenSlice p.y w := by
    have left (w : K) (hw : x < w) : c.left.elim True (fun t => t.xAt p.y < w) := by
      cases hl : c.left with
      | none => trivial
      | some t => exact (show t.xAt p.y < x by simpa [hl] using slice.1).trans hw
    cases hr : c.right with
    | none => exact ⟨x+1, lt_add_one _, fun w hw _ => ⟨left w hw, by simp [hr]⟩⟩
    | some t => exact ⟨t.xAt p.y, by simpa [hr] using slice.2, fun w hw hy => ⟨left w hw, by simpa [hr] using hy⟩⟩
  obtain ⟨r, hr, inside⟩ := room
  obtain ⟨w, hw, wr, away⟩ := between_avoiding (p.x :: edges.map (fun t => t.xAt p.y)) hr
  have sw := inside w hw wr
  refine ⟨w, fun eq => away (List.mem_cons.mpr (Or.inl eq)), sw, ?_⟩
  rcases (onMapBoundary_iff_vertices ..).mp (valid.facetOn live (wall_facet wall (valid.nonempty live) sw)) with
    ⟨t, ht, _, _, hit⟩ | ⟨v, hv, ext⟩
  · exact (away (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, hit.symm⟩))).elim
  · exact (heights v p hv vertex ext.1.symm) ▸ ext

private theorem origin_on_closed_wall {m : TrapezoidMap K} {edges : List (Segment K)}
    (valid : m.Realizes edges) (noncrossing : NonCrossingPrefix edges) (heights : DistinctVertexHeights edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c) (bounds : c.BoundsFrom edges (IsVertex edges))
    {side : WallSide} {p : Point K} (wall : side.wall c = some p) (vertex : IsVertex edges p) :
    c.WeakInterior p := by
  have range := (wall_height wall (valid.nonempty live)).1
  refine ⟨range.1, range.2, ?_⟩
  by_cases openWall : ∃ x, c.OpenSlice p.y x
  · obtain ⟨x, slice⟩ := openWall
    obtain ⟨w, _, sw, extension⟩ := extension_witness valid heights live wall vertex slice
    constructor
    · cases hl : c.left with
      | none => trivial
      | some t =>
        change t.xAt p.y ≤ p.x
        apply le_of_not_gt
        intro h
        obtain ⟨mem, spans⟩ := bounds.side t (Or.inl hl)
        exact extension.2 ⟨t, mem, spans _ range, Or.inl ⟨h, by simpa [hl] using sw.1⟩⟩
    · cases hr : c.right with
      | none => trivial
      | some t =>
        change p.x ≤ t.xAt p.y
        apply le_of_not_gt
        intro h
        obtain ⟨mem, spans⟩ := bounds.side t (Or.inr hr)
        exact extension.2 ⟨t, mem, spans _ range, Or.inr ⟨by simpa [hr] using sw.2, h⟩⟩
  · have mustLeft : ∃ t, c.left = some t := by
      cases hl : c.left with
      | some t => exact ⟨t, rfl⟩
      | none =>
        exfalso
        apply openWall
        cases hr : c.right with
        | none => exact ⟨0, by simp [Trapezoid.OpenSlice, hl, hr]⟩
        | some t => exact ⟨t.xAt p.y - 1, by simp [Trapezoid.OpenSlice, hl, hr]⟩
    have mustRight : ∃ t, c.right = some t := by
      cases hr : c.right with
      | some t => exact ⟨t, rfl⟩
      | none =>
        exfalso
        apply openWall
        cases hl : c.left with
        | none => exact ⟨0, by simp [Trapezoid.OpenSlice, hl, hr]⟩
        | some t => exact ⟨t.xAt p.y + 1, by simp [Trapezoid.OpenSlice, hl, hr]⟩
    obtain ⟨l, hl⟩ := mustLeft
    obtain ⟨r, hr⟩ := mustRight
    obtain ⟨q, qIn⟩ := valid.nonempty live
    have lq : l.xAt q.y < q.x := by simpa [hl] using qIn.2.2.1
    have rq : q.x < r.xAt q.y := by simpa [hr] using qIn.2.2.2
    have ne : l ≠ r := fun eq => lt_irrefl _ (lq.trans (eq.symm ▸ rq))
    obtain ⟨lm, lspan⟩ := bounds.side l (Or.inl hl)
    obtain ⟨rm, rspan⟩ := bounds.side r (Or.inr hr)
    have lactive := lspan _ range
    have ractive := rspan _ range
    have qHeight := ((c.interior_iff_betweenWalls q).mp qIn).1
    have nc := noncrossing l lm r rm ne
    have weakOrder := Segment.xAt_le_on_closed_overlap nc (bounds.strictHeight (Or.inl hl) qHeight)
      (bounds.strictHeight (Or.inr hr) qHeight) lactive ractive (lq.trans rq)
    have reverse : r.xAt p.y ≤ l.xAt p.y := le_of_not_gt (fun lt => by
      obtain ⟨x, left, right⟩ := exists_between lt
      exact openWall ⟨x, by simp [Trapezoid.OpenSlice, hl, hr, left, right]⟩)
    have together := le_antisymm weakOrder reverse
    let meet : Point K := ⟨l.xAt p.y, p.y⟩
    have atBoth := nc meet ⟨lactive.1, lactive.2, rfl⟩ ⟨ractive.1, ractive.2, together⟩
    have meetVertex : IsVertex edges meet := ⟨l, lm, atBoth.1⟩
    have same := heights meet p meetVertex vertex rfl
    have px : l.xAt p.y = p.x := congrArg Point.x same
    exact ⟨by simp [hl, px], by simp [hr, ← together, px]⟩

/-- Each finite wall origin lies in the closed trapezoid. This includes
a wall with a zero-width slice at a shared segment endpoint. -/
theorem TrapezoidMap.wall_origin_weak {m : TrapezoidMap K} {edges : List (Segment K)}
    (valid : m.Realizes edges) (noncrossing : NonCrossingPrefix edges) (heights : DistinctVertexHeights edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c) (bounds : c.BoundsFrom edges (IsVertex edges))
    {p : Point K} (wall : c.bottom = some p ∨ c.top = some p) : c.WeakInterior p := by
  have vertex := bounds.wall p wall
  rcases wall with lower | upper
  · exact origin_on_closed_wall valid noncrossing heights live bounds (side := .bottom) lower vertex
  · exact origin_on_closed_wall valid noncrossing heights live bounds (side := .top) upper vertex

/-- The whole finite horizontal facet belongs to its originating extension.
This includes the endpoints where the extension stops at a segment. -/
theorem TrapezoidMap.wall_extension {m : TrapezoidMap K} {edges : List (Segment K)}
    (valid : m.Realizes edges) (noncrossing : NonCrossingPrefix edges)
    (heights : DistinctVertexHeights edges) {id : CellId} {c : Trapezoid K}
    (live : m.cell? id = some c) (bounds : c.BoundsFrom edges (IsVertex edges))
    {p q : Point K} (wall : c.bottom = some p ∨ c.top = some p)
    (weak : c.WeakInterior q) (level : q.y = p.y) : OnExtension edges p q := by
  refine ⟨level, ?_⟩
  rintro ⟨t, mem, _, blocked⟩
  let z := t.xAt p.y
  have block : StrictlyBetween p.x q.x z := blocked
  let intercepts := edges.map (fun s => s.xAt p.y)
  have seek : ∃ w, StrictlyBetween p.x q.x w ∧ StrictlyBetween p.x w z ∧ w ∉ intercepts := by
    rcases block with ⟨left, right⟩ | ⟨left, right⟩
    · obtain ⟨w, zw, wq, away⟩ := between_avoiding intercepts right
      exact ⟨w, Or.inl ⟨left.trans zw, wq⟩, Or.inl ⟨left, zw⟩, away⟩
    · obtain ⟨w, qw, wz, away⟩ := between_avoiding intercepts left
      exact ⟨w, Or.inr ⟨qw, wz.trans right⟩, Or.inr ⟨wz, right⟩, away⟩
  obtain ⟨w, inner, hit, away⟩ := seek
  have origin := wall_origin_weak valid noncrossing heights live bounds wall
  have slice : c.OpenSlice p.y w := by
    constructor
    · cases hl : c.left with
      | none => trivial
      | some s =>
        have lp : s.xAt p.y ≤ p.x := by simpa [hl] using origin.2.2.1
        have lq : s.xAt p.y ≤ q.x := by simpa [hl, level] using weak.2.2.1
        change s.xAt p.y < w
        exact inner.elim (fun h => lp.trans_lt h.1) (fun h => lq.trans_lt h.1)
    · cases hr : c.right with
      | none => trivial
      | some s =>
        have rp : p.x ≤ s.xAt p.y := by simpa [hr] using origin.2.2.2
        have rq : q.x ≤ s.xAt p.y := by simpa [hr, level] using weak.2.2.2
        change w < s.xAt p.y
        exact inner.elim (fun h => h.2.trans_le rq) (fun h => h.2.trans_le rp)
  have facet : c.OnFacet ⟨w, p.y⟩ := by
    rcases wall with lower | upper
    · exact wall_facet (side := .bottom) lower (valid.nonempty live) slice
    · exact wall_facet (side := .top) upper (valid.nonempty live) slice
  rcases (onMapBoundary_iff_vertices ..).mp (valid.facetOn live facet) with
    ⟨s, ms, _, _, xEq⟩ | ⟨v, vertex, ext⟩
  · exact away (List.mem_map.mpr ⟨s, ms, xEq.symm⟩)
  · have eq := heights v p vertex (bounds.wall p wall) ext.1.symm
    subst v
    exact ext.2 ⟨t, mem, ‹t.SpansHeight p.y›, hit⟩

private theorem slice_toward_origin {c : Trapezoid K} {edges : List (Segment K)}
    (bounds : c.BoundsFrom edges (IsVertex edges)) {p : Point K} {w z : K}
    (range : c.BetweenWallsClosed p.y) (sw : c.OpenSlice p.y w)
    (ext : OnExtension edges p ⟨w, p.y⟩) (between : StrictlyBetween p.x w z) : c.OpenSlice p.y z := by
  have clear (t : Segment K) (side : c.left = some t ∨ c.right = some t) :
      ¬ StrictlyBetween p.x w (t.xAt p.y) :=
    fun block => ext.2 ⟨t, (bounds.side t side).1, (bounds.side t side).2 _ range, block⟩
  constructor
  · cases hl : c.left with
    | none => trivial
    | some t =>
      have hx : t.xAt p.y < w := by simpa [hl] using sw.1
      have no := clear t (Or.inl hl)
      change t.xAt p.y < z
      unfold StrictlyBetween at between no
      grind
  · cases hr : c.right with
    | none => trivial
    | some t =>
      have hx : w < t.xAt p.y := by simpa [hr] using sw.2
      have no := clear t (Or.inr hr)
      change z < t.xAt p.y
      unfold StrictlyBetween at between no
      grind

private theorem same_side_unique {m : TrapezoidMap K} {edges : List (Segment K)}
    (valid : m.Realizes edges) (bounds : ∀ {i c}, m.cell? i = some c → c.BoundsFrom edges (IsVertex edges))
    (unique : ∀ q i j, m.Contains i q → m.Contains j q → i = j)
    {side : WallSide} {p : Point K} {i j : CellId} {c d : Trapezoid K} {x y : K}
    (ci : m.cell? i = some c) (dj : m.cell? j = some d)
    (cw : side.wall c = some p) (dw : side.wall d = some p)
    (sx : c.OpenSlice p.y x) (sy : d.OpenSlice p.y y)
    (ex : OnExtension edges p ⟨x, p.y⟩) (ey : OnExtension edges p ⟨y, p.y⟩)
    (sameSide : (x < p.x ∧ y < p.x) ∨ (p.x < x ∧ p.x < y)) : i = j := by
  have common : ∃ z, StrictlyBetween p.x x z ∧ StrictlyBetween p.x y z := by
    rcases sameSide with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · obtain ⟨z, lo, hi⟩ := exists_between (max_lt hx hy)
      exact ⟨z, Or.inr ⟨(le_max_left ..).trans_lt lo, hi⟩,
        Or.inr ⟨(le_max_right ..).trans_lt lo, hi⟩⟩
    · obtain ⟨z, lo, hi⟩ := exists_between (lt_min hx hy)
      exact ⟨z, Or.inl ⟨lo, hi.trans_le (min_le_left ..)⟩,
        Or.inl ⟨lo, hi.trans_le (min_le_right ..)⟩⟩
  obtain ⟨z, zx, zy⟩ := common
  have enters {id : CellId} {cell : Trapezoid K} {w : K} (live : m.cell? id = some cell)
      (wall : side.wall cell = some p) (slice : cell.OpenSlice p.y w)
      (ext : OnExtension edges p ⟨w, p.y⟩) (middle : StrictlyBetween p.x w z) :=
    enter_wall wall (valid.nonempty live) (slice_toward_origin (bounds live)
      (wall_height wall (valid.nonempty live)).1 slice ext middle)
  obtain ⟨r, hr, cr⟩ := enters ci cw sx ex zx
  obtain ⟨t, ht, dt⟩ := enters dj dw sy ey zy
  obtain ⟨ε, he, small⟩ := exists_between (lt_min hr ht)
  exact unique _ _ _ ⟨c, ci, cr ε he (small.trans_le (min_le_left ..))⟩
    ⟨d, dj, dt ε he (small.trans_le (min_le_right ..))⟩

private theorem wall_degree {m : TrapezoidMap K} {edges : List (Segment K)}
    (valid : m.Realizes edges) (bounds : ∀ {i c}, m.cell? i = some c → c.BoundsFrom edges (IsVertex edges))
    (unique : ∀ q i j, m.Contains i q → m.Contains j q → i = j) (heights : DistinctVertexHeights edges)
    (side : WallSide) (p : Point K) (vertex : IsVertex edges p) (ids : List CellId) (d : ids.Nodup)
    (attached : ∀ i ∈ ids, ∃ c, m.cell? i = some c ∧ side.wall c = some p ∧ ∃ x, c.OpenSlice p.y x) :
    ids.length ≤ 2 := by
  have witness (i : CellId) (mem : i ∈ ids) :
      ∃ c x, m.cell? i = some c ∧ side.wall c = some p ∧ x ≠ p.x ∧
        c.OpenSlice p.y x ∧ OnExtension edges p ⟨x, p.y⟩ := by
    obtain ⟨c, live, wall, x, slice⟩ := attached i mem
    obtain ⟨w, ne, sw, ext⟩ := extension_witness valid heights live wall vertex slice
    exact ⟨c, w, live, wall, ne, sw, ext⟩
  cases ids with
  | nil => simp
  | cons i rest =>
    cases rest with
    | nil => simp
    | cons j rest =>
      cases rest with
      | nil => simp
      | cons k tail =>
        obtain ⟨c, x, ci, cw, nx, sx, ex⟩ := witness i (by simp)
        obtain ⟨e, y, ej, ew, ny, sy, ey⟩ := witness j (by simp)
        obtain ⟨f, z, fk, fw, nz, sz, ez⟩ := witness k (by simp)
        have ij := same_side_unique valid bounds unique ci ej cw ew sx sy ex ey
        have ik := same_side_unique valid bounds unique ci fk cw fw sx sz ex ez
        have jk := same_side_unique valid bounds unique ej fk ew fw sy sz ey ez
        simp only [List.nodup_cons, List.mem_cons, not_or] at d
        grind

namespace LinkedMap

/-- At most two distinct live trapezoids meet the top wall of a given cell
with positive-width overlap. Each occupies one side of its vertex. -/
theorem aboveNeighbor_degree_le_two {m : LinkedMap K} {edges : List (Segment K)}
    (valid : m.history.Realizes edges)
    (bounds : ∀ {i c}, m.history.cell? i = some c → c.BoundsFrom edges (IsVertex edges))
    (unique : ∀ q i j, m.history.Contains i q → m.history.Contains j q → i = j)
    (heights : DistinctVertexHeights edges) (id : CellId) (ids : List CellId) (d : ids.Nodup)
    (neighbors : ∀ i ∈ ids, m.IsAboveNeighbor id i) : ids.length ≤ 2 := by
  cases ids with
  | nil => simp
  | cons i rest =>
    obtain ⟨c, _, hc, _, p, top, _, _⟩ := neighbors i List.mem_cons_self
    apply wall_degree valid bounds unique heights .bottom p ((bounds hc).wall p (Or.inr top)) _ d
    intro j hj
    obtain ⟨other, cell, ho, hd, v, cap, bottom, x, _, sw⟩ := neighbors j hj
    cases Option.some.inj (ho.symm.trans hc)
    cases Option.some.inj (cap.symm.trans top)
    exact ⟨cell, hd, bottom, x, sw⟩

/-- The same two-neighbor bound holds across the bottom wall. -/
theorem belowNeighbor_degree_le_two {m : LinkedMap K} {edges : List (Segment K)}
    (valid : m.history.Realizes edges)
    (bounds : ∀ {i c}, m.history.cell? i = some c → c.BoundsFrom edges (IsVertex edges))
    (unique : ∀ q i j, m.history.Contains i q → m.history.Contains j q → i = j)
    (heights : DistinctVertexHeights edges) (id : CellId) (ids : List CellId) (d : ids.Nodup)
    (neighbors : ∀ i ∈ ids, m.IsAboveNeighbor i id) : ids.length ≤ 2 := by
  cases ids with
  | nil => simp
  | cons i rest =>
    obtain ⟨_, c, _, hc, p, _, bottom, _⟩ := neighbors i List.mem_cons_self
    apply wall_degree valid bounds unique heights .top p ((bounds hc).wall p (Or.inl bottom)) _ d
    intro j hj
    obtain ⟨cell, other, hd, ho, v, top, cap, x, sw, _⟩ := neighbors j hj
    cases Option.some.inj (ho.symm.trans hc)
    cases Option.some.inj (cap.symm.trans bottom)
    exact ⟨cell, hd, top, x, sw⟩

end LinkedMap
end Seidel
