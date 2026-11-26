import Seidel.CellBounds
import Seidel.BoundaryUpdate
import Seidel.CutGeometry
import Seidel.Determinacy
import Seidel.ThreadGeometry
import Seidel.ThreadTermination

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Trapezoid

/-- At the height of a new segment endpoint, an old cell which the segment
enters either has a horizontal bound there or ends before reaching it. -/
theorem endpoint_not_betweenWalls {c : Trapezoid K} {s : Segment K} {edges : List (Segment K)}
    {vertices : Point K → Prop} (bounds : c.BoundsFrom edges vertices)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) {a : K} (ha : s.StrictHeight a)
    (sample : c.Interior (s.pointAt a)) {p : Point K} (endpoint : p = s.lower ∨ p = s.upper)
    (outside : ¬ c.Interior p) : ¬ c.BetweenWalls p.y := by
  intro hp
  have span : s.SpansHeight p.y := by
    rcases endpoint with rfl | rfl
    · exact ⟨le_rfl, s.lower_lt_upper.le⟩
    · exact ⟨s.lower_lt_upper.le, le_rfl⟩
  have px : p.x = s.xAt p.y := (s.onSegment_at_endpoint endpoint).2.2
  obtain ⟨sampleHeight, sampleSlice⟩ := (c.interior_iff_betweenWalls _).mp sample
  have side (t : Segment K) (ht : c.left = some t ∨ c.right = some t) :
      t.StrictHeight a ∧ t.StrictHeight p.y ∧ s.NonCrossing t ∧ p.x ≠ t.xAt p.y := by
    have atSample := bounds.strictHeight ht sampleHeight
    have atEnd := bounds.strictHeight ht hp
    have noncross := disjoint t (bounds.side t ht).1
    refine ⟨atSample, atEnd, noncross, fun eq => ?_⟩
    have meet := (noncross p (s.onSegment_at_endpoint endpoint) ⟨atEnd.1.le, atEnd.2.le, eq⟩).2
    rcases meet with he | he
    · exact atEnd.1.ne (congrArg Point.y he).symm
    · exact atEnd.2.ne (congrArg Point.y he)
  apply outside ((c.interior_iff_betweenWalls _).mpr ⟨hp, ?_⟩)
  constructor
  · cases hl : c.left with
    | none => trivial
    | some t =>
      obtain ⟨atSample, atEnd, nc, ne⟩ := side t (Or.inl hl)
      have order : t.xAt a < s.xAt a := by simpa [hl, Segment.pointAt] using sampleSlice.1
      have le := Segment.xAt_le_on_closed_overlap nc.symm atSample ha
        ⟨atEnd.1.le, atEnd.2.le⟩ span order
      rw [Option.elim, px]
      exact lt_of_le_of_ne le (px ▸ ne).symm
  · cases hr : c.right with
    | none => trivial
    | some t =>
      obtain ⟨atSample, atEnd, nc, ne⟩ := side t (Or.inr hr)
      have order : s.xAt a < t.xAt a := by simpa [hr, Segment.pointAt] using sampleSlice.2
      have le := Segment.xAt_le_on_closed_overlap nc ha atSample span
        ⟨atEnd.1.le, atEnd.2.le⟩ order
      rw [Option.elim, px]
      exact lt_of_le_of_ne le (px ▸ ne)

/-- A cell hit by the relative interior of a segment, after opening endpoint
walls, has two finite horizontal bounds between the endpoints. -/
theorem height_range_of_cut {c : Trapezoid K} {s : Segment K} {edges : List (Segment K)}
    {vertices : Point K → Prop} (bounds : c.BoundsFrom edges vertices)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) {a : K} (ha : s.StrictHeight a)
    (sample : c.Interior (s.pointAt a)) (lowerOff : ¬ c.Interior s.lower)
    (upperOff : ¬ c.Interior s.upper) :
    ∃ b p, c.bottom = some b ∧ c.top = some p ∧ s.lower.y ≤ b.y ∧ b.y < p.y ∧ p.y ≤ s.upper.y := by
  obtain ⟨⟨sampleBot, sampleTop⟩, _⟩ := (c.interior_iff_betweenWalls _).mp sample
  have noLower := c.endpoint_not_betweenWalls bounds disjoint ha sample (Or.inl rfl) lowerOff
  have noUpper := c.endpoint_not_betweenWalls bounds disjoint ha sample (Or.inr rfl) upperOff
  have upperAboveBottom : c.bottom.elim True (fun b => b.y < s.upper.y) := by
    cases h : c.bottom with
    | none => trivial
    | some b => exact (show b.y < a by simpa [h, Segment.pointAt] using sampleBot).trans ha.2
  have lowerBelowTop : c.top.elim True (fun p => s.lower.y < p.y) := by
    cases h : c.top with
    | none => trivial
    | some p => exact ha.1.trans (show a < p.y by simpa [h, Segment.pointAt] using sampleTop)
  have getBot : ∃ b, c.bottom = some b ∧ s.lower.y ≤ b.y := by
    cases h : c.bottom with
    | none => exact (noLower ⟨by simp [h], lowerBelowTop⟩).elim
    | some b => exact ⟨b, rfl, le_of_not_gt (fun hlt => noLower ⟨by simpa [h], lowerBelowTop⟩)⟩
  have getTop : ∃ p, c.top = some p ∧ p.y ≤ s.upper.y := by
    cases h : c.top with
    | none => exact (noUpper ⟨upperAboveBottom, by simp [h]⟩).elim
    | some p => exact ⟨p, rfl, le_of_not_gt (fun hlt => noUpper ⟨upperAboveBottom, by simpa [h]⟩)⟩
  obtain ⟨b, hb, hlo⟩ := getBot
  obtain ⟨p, hp, hhi⟩ := getTop
  have lt : b.y < p.y :=
    (show b.y < a by simpa [hb, Segment.pointAt] using sampleBot).trans
      (show a < p.y by simpa [hp, Segment.pointAt] using sampleTop)
  exact ⟨b, p, hb, hp, hlo, lt, hhi⟩

end Trapezoid

/-- Temporary boundary after both endpoint walls are present, before the
inserted segment has clipped any of the old walls. -/
def BeforeCutBoundary (edges : List (Segment K)) (s : Segment K) (q : Point K) : Prop :=
  (∃ t ∈ edges, t.OnSegment q) ∨ ∃ p, IsVertex (s :: edges) p ∧ OnExtension edges p q

/-- The relative interior of the inserted edge crosses the old horizontal
extension at this origin. The origin represents both rays of its wall. -/
def CrossesExtension (edges : List (Segment K)) (s : Segment K) (p : Point K) : Prop :=
  IsVertex edges p ∧ s.StrictHeight p.y ∧ OnExtension edges p (s.pointAt p.y)

omit [IsStrictOrderedRing K] in
theorem BeforeCutBoundary.endpoint {edges : List (Segment K)} {s : Segment K} {p : Point K}
    (endpoint : p = s.lower ∨ p = s.upper) : BeforeCutBoundary edges s p := by
  refine Or.inr ⟨p, ⟨s, by simp, endpoint⟩, rfl, ?_⟩
  rintro ⟨_, _, _, ⟨lt, gt⟩ | ⟨lt, gt⟩⟩ <;> exact lt_asymm lt gt

private theorem step_avoids_heights (ys : List K) (a : K) :
    ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ∀ y ∈ ys, a + ε ≠ y := by
  induction ys with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons y ys ih =>
    obtain ⟨r, hr, rest⟩ := ih
    by_cases h : a < y
    · refine ⟨min (y - a) r, lt_min (sub_pos.mpr h) hr, fun ε he her z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (lt_sub_iff_add_lt'.mp (lt_min_iff.mp her).1).ne
      · exact rest ε he (lt_min_iff.mp her).2 z hz
    · refine ⟨r, hr, fun ε he her z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ((le_of_not_gt h).trans_lt (lt_add_of_pos_right _ he)).ne'
      · exact rest ε he her z hz

omit [IsStrictOrderedRing K] in
private theorem off_old_on_open_edge {s : Segment K} {edges : List (Segment K)}
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) {y : K} (hy : s.StrictHeight y) :
    ∀ t ∈ edges, ¬ t.OnSegment (s.pointAt y) := by
  intro t ht hit
  have onEdge : s.OnSegment (s.pointAt y) := ⟨hy.1.le, hy.2.le, rfl⟩
  rcases (disjoint t ht _ onEdge hit).1 with hlo | hhi
  · exact hy.1.ne (congrArg Point.y hlo).symm
  · exact hy.2.ne (congrArg Point.y hhi)

/-- Immediately above a height within the inserted edge's range, the line
avoids the old segments and the finite set of wall heights. -/
theorem BeforeCutBoundary.avoids_above {s : Segment K} {edges : List (Segment K)}
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) {y : K} (lo : s.lower.y ≤ y) (hi : y < s.upper.y) :
    ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      s.StrictHeight (y + ε) ∧ ¬ BeforeCutBoundary edges s (s.pointAt (y + ε)) := by
  let heights := (s :: edges).flatMap fun t => [t.lower.y, t.upper.y]
  obtain ⟨r, hr, avoids⟩ := step_avoids_heights heights y
  refine ⟨min r (s.upper.y - y), lt_min hr (sub_pos.mpr hi), fun ε he her => ?_⟩
  have strict : s.StrictHeight (y + ε) :=
    ⟨lo.trans_lt (lt_add_of_pos_right _ he), lt_sub_iff_add_lt'.mp (lt_min_iff.mp her).2⟩
  refine ⟨strict, ?_⟩
  rintro (⟨t, ht, onEdge⟩ | ⟨v, ⟨t, ht, hv⟩, onWall⟩)
  · exact off_old_on_open_edge disjoint strict t ht onEdge
  · have hv' : v.y ∈ heights := by
      apply List.mem_flatMap.mpr
      exact ⟨t, ht, by rcases hv with rfl | rfl <;> simp⟩
    exact avoids ε he (lt_min_iff.mp her).1 v.y hv' onWall.1

namespace LinkedMap

/-- Invariant immediately before threading. Both endpoint walls are present,
and the lateral supports still come from the old prefix. -/
structure PreparedGeometry (m : LinkedMap K) (edges : List (Segment K)) (s : Segment K) : Prop where
  realizes : m.history.RealizesBoundary (BeforeCutBoundary edges s)
  bounds : ∀ {id c}, m.history.cell? id = some c → c.BoundsFrom edges (IsVertex (s :: edges))
  neighbors : m.NeighborsCorrect

private def Crossed (m : LinkedMap K) (s : Segment K) (id : CellId) : Prop :=
  ∃ a, s.StrictHeight a ∧ m.history.Contains id (s.pointAt a)

private theorem PreparedGeometry.range_of_crossed {m : LinkedMap K} {edges : List (Segment K)}
    {s : Segment K} (prepared : m.PreparedGeometry edges s)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) {a : K} {id : CellId} {c : Trapezoid K}
    (hc : m.history.cell? id = some c) (ha : s.StrictHeight a) (sample : c.Interior (s.pointAt a)) :
    ∃ b p, c.bottom = some b ∧ c.top = some p ∧ s.lower.y ≤ b.y ∧ b.y < p.y ∧ p.y ≤ s.upper.y :=
  c.height_range_of_cut (prepared.bounds hc) disjoint ha sample
    (fun h => prepared.realizes.interiorOff hc h (BeforeCutBoundary.endpoint (Or.inl rfl)))
    (fun h => prepared.realizes.interiorOff hc h (BeforeCutBoundary.endpoint (Or.inr rfl)))

/-- Throughout the open range of a crossed row the cut lies strictly between
its old supports. This makes both halves of the row nonempty. -/
theorem PreparedGeometry.slice_of_crossed {m : LinkedMap K} {edges : List (Segment K)}
    {s : Segment K} (prepared : m.PreparedGeometry edges s)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) {a : K} {id : CellId} {c : Trapezoid K}
    (hc : m.history.cell? id = some c) (ha : s.StrictHeight a) (sample : c.Interior (s.pointAt a)) :
    ∃ b p, c.bottom = some b ∧ c.top = some p ∧ s.lower.y ≤ b.y ∧ b.y < p.y ∧ p.y ≤ s.upper.y ∧
      ∀ y, b.y < y → y < p.y → c.Interior (s.pointAt y) := by
  obtain ⟨b, p, hb, hp, lo, lt, hi⟩ := prepared.range_of_crossed disjoint hc ha sample
  refine ⟨b, p, hb, hp, lo, lt, hi, fun y below above => ?_⟩
  have ha' := (c.interior_iff_betweenWalls _).mp sample
  have hbetween : c.BetweenWalls y := ⟨by simpa [hb], by simpa [hp]⟩
  have bounds := prepared.bounds hc
  have slice := Trapezoid.cut_stays_in_slice ha'.2 ha ⟨lo.trans_lt below, above.trans_le hi⟩
    (fun t ht => ⟨bounds.strictHeight ht ha'.1, bounds.strictHeight ht hbetween,
      disjoint t (bounds.side t ht).1⟩)
  exact (c.interior_iff_betweenWalls _).mpr ⟨hbetween, slice⟩

/-- The cut line stays in the closed row across its whole vertical range,
including intersections with the old support at a shared endpoint. -/
theorem PreparedGeometry.cut_on_closed_row {m : LinkedMap K} {edges : List (Segment K)}
    {s : Segment K} (prepared : m.PreparedGeometry edges s)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t)
    {id : CellId} {c : Trapezoid K} {a y : K} (ha : s.StrictHeight a)
    (sample : c.Interior (s.pointAt a)) (hc : m.history.cell? id = some c)
    (span : s.SpansHeight y) (rowHeight : c.BetweenWallsClosed y) : c.WeakInterior (s.pointAt y) := by
  have hsample := (c.interior_iff_betweenWalls _).mp sample
  have provenance := prepared.bounds hc
  have sides (t : Segment K) (ht : c.left = some t ∨ c.right = some t) :
      t.StrictHeight a ∧ (t.lower.y ≤ y ∧ y ≤ t.upper.y) ∧ s.NonCrossing t :=
    ⟨provenance.strictHeight ht hsample.1, (provenance.side t ht).2 _ rowHeight,
      disjoint t (provenance.side t ht).1⟩
  exact ⟨rowHeight.1, rowHeight.2, Trapezoid.cut_weak_side_bounds hsample.2 ha span sides⟩

/-- The line is strictly between the supports at every closed row height
which is still in the relative interior of the inserted edge. -/
theorem PreparedGeometry.open_slice_closed {m : LinkedMap K} {edges : List (Segment K)}
    {s : Segment K} (prepared : m.PreparedGeometry edges s)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t)
    {id : CellId} {c : Trapezoid K} {a y : K} (ha : s.StrictHeight a)
    (sample : c.Interior (s.pointAt a)) (hc : m.history.cell? id = some c)
    (hy : s.StrictHeight y) (rowHeight : c.BetweenWallsClosed y) : c.OpenSlice y (s.xAt y) :=
  (prepared.bounds hc).openSlice_of_weak
    (prepared.cut_on_closed_row disjoint ha sample hc ⟨hy.1.le, hy.2.le⟩ rowHeight)
    (off_old_on_open_edge disjoint hy)

theorem PreparedGeometry.top_crossing {m : LinkedMap K} {edges : List (Segment K)}
    {s : Segment K} (prepared : m.PreparedGeometry edges s)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t)
    {id : CellId} {c : Trapezoid K} {p : Point K} {a : K} (ha : s.StrictHeight a)
    (sample : c.Interior (s.pointAt a))
    (hc : m.history.cell? id = some c) (hp : c.top = some p) (beforeEnd : p.y < s.upper.y) :
    s.StrictHeight p.y ∧ c.OpenSlice p.y (s.xAt p.y) ∧ BeforeCutBoundary edges s (s.pointAt p.y) := by
  obtain ⟨b, p', hb, hp', afterStart, hbp, _⟩ := prepared.range_of_crossed disjoint hc ha sample
  have eq := Option.some.inj (hp'.symm.trans hp)
  subst p'
  have strict : s.StrictHeight p.y := ⟨afterStart.trans_lt hbp, beforeEnd⟩
  have qheight : c.BetweenWallsClosed p.y :=
    ⟨by simpa [hb] using hbp.le, by simp [hp]⟩
  let base := s.pointAt p.y
  have openLow := prepared.open_slice_closed disjoint ha sample hc strict qheight
  have weak : c.WeakInterior base := Trapezoid.weakInterior_of_slice qheight openLow
  have onWall : BeforeCutBoundary edges s base := prepared.realizes.facetOn hc
    ((c.onFacet_iff _).mpr ⟨weak, fun inside => (lt_irrefl p.y) (by simpa [hp, base, Segment.pointAt]
      using inside.2.1)⟩)
  exact ⟨strict, openLow, onWall⟩

private theorem PreparedGeometry.next_of_crossed {m : LinkedMap K} {edges : List (Segment K)}
    {s : Segment K} (prepared : m.PreparedGeometry edges s)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) (heights : DistinctVertexHeights (s :: edges))
    {id : CellId} {c : Trapezoid K} {p : Point K} (crossed : m.Crossed s id)
    (hc : m.history.cell? id = some c) (hp : c.top = some p) (beforeEnd : p.y < s.upper.y) :
    ∃ j d q, m.nextAbove id p.y (s.xAt p.y) = some j ∧ m.Crossed s j ∧
      m.history.cell? j = some d ∧ d.top = some q ∧ p.y < q.y := by
  obtain ⟨a, ha, d, hd, sample⟩ := crossed
  have eq := Option.some.inj (hd.symm.trans hc)
  subst d
  obtain ⟨strict, openLow, onWall⟩ := prepared.top_crossing disjoint ha sample hc hp beforeEnd
  let base := s.pointAt p.y
  have baseOff := off_old_on_open_edge disjoint strict
  let dir : Point K := ⟨(s.upper.x - s.lower.x) / (s.upper.y - s.lower.y), 1⟩
  have along (ε : K) : base.advance dir ε = s.pointAt (p.y + ε) := (s.pointAt_advance _ _).symm
  obtain ⟨r, hr, short⟩ := BeforeCutBoundary.avoids_above disjoint strict.1.le strict.2
  obtain ⟨j, d, δ, hd, hδ, enters⟩ := prepared.realizes.exists_cell_on_ray base dir hr
    (fun ε he hε => by rw [along]; exact (short ε he hε).2)
  have weakUp := d.weakInterior_of_ray base dir hδ enters
  have openUp := (prepared.bounds hd).openSlice_of_weak weakUp baseOff
  obtain ⟨ε, he, hε⟩ := exists_between hδ
  have laterTop : d.top.elim True (fun t => p.y < t.y) := by
    have higher := (enters ε he hε).2.1
    rw [along] at higher
    cases ht : d.top with
    | none => trivial
    | some t =>
      exact (lt_add_of_pos_right p.y he).trans (by simpa [ht, Segment.pointAt] using higher)
  have hwitness : ∃ v, d.bottom = some v ∧ v.y = p.y := by
    have notInt : ¬ d.Interior base := fun h => prepared.realizes.interiorOff hd h onWall
    cases hv : d.bottom with
    | none => exact (notInt ⟨by simp [hv], laterTop, openUp⟩).elim
    | some v =>
      have le : v.y ≤ p.y := by simpa [hv, base, Segment.pointAt] using weakUp.1
      exact ⟨v, rfl, eq_of_le_of_not_lt le (fun h => notInt
        ⟨by simpa [hv, base, Segment.pointAt] using h, laterTop, openUp⟩)⟩
  obtain ⟨v, hv, level⟩ := hwitness
  have origin := heights v p ((prepared.bounds hd).wall v (Or.inl hv))
    ((prepared.bounds hc).wall p (Or.inr hp)) level
  have wallKey : d.bottom = some p := origin ▸ hv
  have share : m.IsAboveNeighbor id j :=
    ⟨c, d, hc, hd, p, hp, wallKey, s.xAt p.y, openLow, openUp⟩
  obtain ⟨next, found⟩ := nextAbove_exists prepared.neighbors share hd openUp
  obtain ⟨⟨low, up, hlow, hup, key, hkey, upBot, _⟩, upCell, hcell, upSlice⟩ :=
    nextAbove_sound prepared.neighbors ⟨c, hc⟩ found
  have leq := Option.some.inj (hlow.symm.trans hc)
  subst low
  have keq := Option.some.inj (hkey.symm.trans hp)
  subst key
  have ueq := Option.some.inj (hcell.symm.trans hup)
  subst upCell
  obtain ⟨w, interior⟩ := prepared.realizes.nonempty hup
  have top : up.top.elim True (fun t => p.y < t.y) := by
    cases htop : up.top with
    | none => trivial
    | some t =>
      exact (show p.y < w.y by simpa [upBot] using interior.1).trans
        (by simpa [htop] using interior.2.1)
  obtain ⟨τ, hτ, upRay⟩ := up.interior_along_from_bottom upBot (q := base) (d := dir)
    rfl top upSlice zero_lt_one
  obtain ⟨η, hη, hη'⟩ := exists_between (lt_min hr hτ)
  have sz := (short η hη (lt_min_iff.mp hη').1).1
  have upSample := upRay η hη (lt_min_iff.mp hη').2
  rw [along] at upSample
  obtain ⟨_, cap, _, hcap, _, _, _⟩ := prepared.range_of_crossed disjoint hup sz upSample
  exact ⟨next, up, cap, found, ⟨_, sz, up, hup, upSample⟩, hup, hcap, by simpa [hcap] using top⟩

/-- A correctly prepared map can thread a noncrossing segment starting
from any live cell met by its relative interior. -/
theorem findThreadFrom_succeeds_of_geometry {m : LinkedMap K} {edges : List (Segment K)}
    {s : Segment K} (prepared : m.PreparedGeometry edges s)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) (heights : DistinctVertexHeights (s :: edges))
    {id : CellId} {y : K} (hy : s.StrictHeight y) (seed : m.history.Contains id (s.pointAt y)) :
    ∃ rows, m.findThreadFrom s id = some rows := by
  apply m.findThreadFrom_succeeds_of_progress s id (m.Crossed s) ⟨y, hy, seed⟩
  · rintro i ⟨a, ha, c, hc, sample⟩
    obtain ⟨_, p, _, hp, _, _, limit⟩ := prepared.range_of_crossed disjoint hc ha sample
    exact ⟨c, p, hc, hp, limit⟩
  · intro i c p crossed hc hp strict
    exact prepared.next_of_crossed disjoint heights crossed hc hp strict

private theorem ThreadPath.all_crossed {m : LinkedMap K} {edges : List (Segment K)}
    {s : Segment K} (prepared : m.PreparedGeometry edges s)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) (heights : DistinctVertexHeights (s :: edges))
    {id rows} (path : m.ThreadPath s id rows) (seed : m.Crossed s id) :
    ∀ row ∈ rows, ∃ a, s.StrictHeight a ∧ row.2.Interior (s.pointAt a) := by
  have first {i c} (live : m.history.cell? i = some c) (hit : m.Crossed s i) :
      ∃ a, s.StrictHeight a ∧ c.Interior (s.pointAt a) := by
    obtain ⟨a, ha, d, hd, inside⟩ := hit
    have eq := Option.some.inj (hd.symm.trans live)
    subst d
    exact ⟨a, ha, inside⟩
  induction path with
  | last hc _ _ =>
    intro row hm
    obtain rfl := List.mem_singleton.mp hm
    exact first hc seed
  | step hc hp beforeEnd found _ ih =>
    intro row hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact first hc seed
    · obtain ⟨next, _, _, hn, nextCrossed, _⟩ := prepared.next_of_crossed disjoint heights seed hc hp beforeEnd
      have h := Option.some.inj (hn.symm.trans found)
      subst next
      exact ih nextCrossed row hm

/-- At every height strictly between the walls of any returned row, the
segment is in that row's interior. All row heights lie between its endpoints. -/
theorem findThreadFrom_rows_of_geometry {m : LinkedMap K} {edges : List (Segment K)}
    {s : Segment K} (prepared : m.PreparedGeometry edges s)
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) (heights : DistinctVertexHeights (s :: edges))
    {id : CellId} {y : K} (hy : s.StrictHeight y) (seed : m.history.Contains id (s.pointAt y))
    {rows} (result : m.findThreadFrom s id = some rows) :
    ∀ row ∈ rows, ∃ b p, row.2.bottom = some b ∧ row.2.top = some p ∧
      s.lower.y ≤ b.y ∧ b.y < p.y ∧ p.y ≤ s.upper.y ∧
      ∀ y, b.y < y → y < p.y → row.2.Interior (s.pointAt y) := by
  have path := (findThreadFrom_spec.mp result).1
  intro row hm
  obtain ⟨a, ha, inside⟩ := path.all_crossed prepared disjoint heights ⟨y, hy, seed⟩ row hm
  exact prepared.slice_of_crossed disjoint (path.all_live row hm) ha inside

omit [IsStrictOrderedRing K] in
private theorem ThreadPath.row_or_wall_at_height {m : LinkedMap K} {s : Segment K} {id rows}
    (path : m.ThreadPath s id rows) (neighbors : m.NeighborsCorrect) {y : K} (beforeEnd : y < s.upper.y)
    (afterStart : ∀ c, m.history.cell? id = some c → c.bottom.elim True (fun b => b.y < y))
    (inside : ∀ row ∈ rows, row.2.BetweenWalls y → row.2.Interior (s.pointAt y)) :
    ∃ row ∈ rows, row.2.Interior (s.pointAt y) ∨ ∃ p, row.2.top = some p ∧ p.y = y := by
  induction path with
  | @last id c p hc hp endHeight =>
    have below : y < p.y := endHeight ▸ beforeEnd
    exact ⟨(id, c), List.mem_cons_self, Or.inl (inside _ List.mem_cons_self
      ⟨afterStart c hc, by simpa [hp] using below⟩)⟩
  | @step id c p next rest hc hp _ found tail ih =>
    rcases lt_trichotomy y p.y with below | level | above
    · exact ⟨(id, c), List.mem_cons_self, Or.inl (inside _ List.mem_cons_self
        ⟨afterStart c hc, by simpa [hp] using below⟩)⟩
    · exact ⟨(id, c), List.mem_cons_self, Or.inr ⟨p, hp, level.symm⟩⟩
    · obtain ⟨⟨lo, hi, hlo, hhi, key, upper, lower, _⟩, _⟩ := nextAbove_sound neighbors ⟨c, hc⟩ found
      have eq := Option.some.inj (hlo.symm.trans hc)
      subst lo
      have eq := Option.some.inj (upper.symm.trans hp)
      subst key
      have restAfter (d : Trapezoid K) (hd : m.history.cell? next = some d) :
          d.bottom.elim True (fun b => b.y < y) := by
        have eq := Option.some.inj (hd.symm.trans hhi)
        subst d
        simpa [lower] using above
      obtain ⟨row, hm, result⟩ := ih restAfter (fun row hm => inside row (List.mem_cons_of_mem _ hm))
      exact ⟨row, List.mem_cons_of_mem _ hm, result⟩

/-- Every height in the relative interior of the edge belongs to a visited
row or is the height of one of the walls between successive rows. -/
theorem findThreadFrom_row_or_wall {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (prepared : m.PreparedGeometry edges s) (disjoint : ∀ t ∈ edges, s.NonCrossing t)
    (heights : DistinctVertexHeights (s :: edges)) {id : CellId} {c : Trapezoid K}
    (live : m.history.cell? id = some c) (bottom : c.bottom = some s.lower)
    {a : K} (ha : s.StrictHeight a) (seed : c.Interior (s.pointAt a))
    {rows} (result : m.findThreadFrom s id = some rows) {y : K} (hy : s.StrictHeight y) :
    ∃ row ∈ rows, row.2.Interior (s.pointAt y) ∨ ∃ p, row.2.top = some p ∧ p.y = y := by
  apply (findThreadFrom_spec.mp result).1.row_or_wall_at_height prepared.neighbors hy.2
  · intro d hd
    have eq := Option.some.inj (hd.symm.trans live)
    subst d
    simpa [bottom] using hy.1
  · intro row hm height
    obtain ⟨b, p, hb, hp, _, _, _, inside⟩ := findThreadFrom_rows_of_geometry prepared disjoint
      heights ha ⟨c, live, seed⟩ result row hm
    exact inside y (by simpa [hb] using height.1) (by simpa [hp] using height.2)

/-- A nonterminal top in the computed thread is exactly an old extension
crossed by the relative interior of the edge. -/
theorem findThreadFrom_crossesExtension_iff {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (prepared : m.PreparedGeometry edges s) (disjoint : ∀ t ∈ edges, s.NonCrossing t)
    (heights : DistinctVertexHeights (s :: edges)) {id : CellId} {c : Trapezoid K}
    (live : m.history.cell? id = some c) (bottom : c.bottom = some s.lower)
    {a : K} (ha : s.StrictHeight a) (seed : c.Interior (s.pointAt a))
    {rows} (result : m.findThreadFrom s id = some rows) (p : Point K) :
    (∃ row ∈ rows, row.2.top = some p ∧ p.y < s.upper.y) ↔ CrossesExtension edges s p := by
  have path := (findThreadFrom_spec.mp result).1
  constructor
  · rintro ⟨row, member, top, beforeEnd⟩
    have hc := path.all_live row member
    obtain ⟨v, hv, sample⟩ := path.all_crossed prepared disjoint heights ⟨a, ha, c, live, seed⟩ row member
    obtain ⟨strict, _, onBoundary⟩ := prepared.top_crossing disjoint hv sample hc top beforeEnd
    have origin := (prepared.bounds hc).wall p (Or.inr top)
    rcases onBoundary with ⟨t, ht, hit⟩ | ⟨q, hq, wall⟩
    · exact (off_old_on_open_edge disjoint strict t ht hit).elim
    · have same := heights q p hq origin wall.1.symm
      subst q
      have old : IsVertex edges p := by
        rcases (isVertex_cons edges s p).mp hq with rfl | rfl | old
        · exact (lt_irrefl _ strict.1).elim
        · exact (lt_irrefl _ strict.2).elim
        · exact old
      exact ⟨old, strict, wall⟩
  · rintro ⟨old, strict, wall⟩
    have hv : IsVertex (s :: edges) p := (isVertex_cons edges s p).mpr (Or.inr (Or.inr old))
    obtain ⟨row, member, inside | ⟨q, top, level⟩⟩ := findThreadFrom_row_or_wall prepared disjoint
      heights live bottom ha seed result strict
    · exact (prepared.realizes.interiorOff (path.all_live row member) inside
        (Or.inr ⟨p, hv, wall⟩)).elim
    · have same := heights q p ((prepared.bounds (path.all_live row member)).wall q (Or.inr top)) hv level
      exact ⟨row, member, same ▸ top, strict.2⟩

private def crossedWall (s : Segment K) (row : CellId × Trapezoid K) : Option (Point K) := do
  let p ← row.2.top
  if p.y < s.upper.y then some p else none

omit [Field K] [IsStrictOrderedRing K] in
private theorem crossedWall_eq_some {s : Segment K} {row : CellId × Trapezoid K} {p : Point K} :
    crossedWall s row = some p ↔ row.2.top = some p ∧ p.y < s.upper.y := by
  cases top : row.2.top with
  | none => simp [crossedWall, top]
  | some q =>
    by_cases earlier : q.y < s.upper.y
    · simp [crossedWall, top, earlier, Option.bind]
      exact fun eq => eq ▸ earlier
    · simp [crossedWall, top, earlier, Option.bind]
      exact fun eq => eq ▸ le_of_not_gt earlier

omit [IsStrictOrderedRing K] in
private theorem ThreadPath.crossings_length {m : LinkedMap K} {s : Segment K} {id rows}
    (path : m.ThreadPath s id rows) : (rows.filterMap (crossedWall s)).length + 1 = rows.length := by
  induction path with
  | last _ top final => simp [crossedWall, top, final, Option.bind]
  | @step id c p _ rest _ top earlier _ _ ih =>
    have wall : crossedWall s (id, c) = some p := crossedWall_eq_some.mpr ⟨top, earlier⟩
    rw [List.filterMap_cons, wall]
    simp only [List.length_cons]
    omega

/-- The traversal processes one cell for each distinct old extension crossed,
plus the cell entered at the lower endpoint. This is the geometric count
that enters the backward analysis of the threading cost. -/
theorem findThreadFrom_crossing_count {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (prepared : m.PreparedGeometry edges s) (disjoint : ∀ t ∈ edges, s.NonCrossing t)
    (heights : DistinctVertexHeights (s :: edges)) {id : CellId} {c : Trapezoid K}
    (live : m.history.cell? id = some c) (bottom : c.bottom = some s.lower)
    {a : K} (ha : s.StrictHeight a) (seed : c.Interior (s.pointAt a))
    {rows} (result : m.findThreadFrom s id = some rows) :
    ∃ walls : List (Point K), walls.Nodup ∧ rows.length = walls.length + 1 ∧
      ∀ p, p ∈ walls ↔ CrossesExtension edges s p := by
  have path := (findThreadFrom_spec.mp result).1
  refine ⟨rows.filterMap (crossedWall s), ?_, path.crossings_length.symm, ?_⟩
  · apply (path.top_heights_increasing prepared.neighbors (fun _ _ h => prepared.realizes.nonempty h)).filterMap
    intro lo hi ordered p hp q hq
    have hTop := (crossedWall_eq_some.mp hp).1
    have hTop' := (crossedWall_eq_some.mp hq).1
    have lt : p.y < q.y := by simpa [hTop, hTop'] using ordered
    exact fun eq => lt.ne (congrArg Point.y eq)
  · intro p
    simp only [List.mem_filterMap, crossedWall_eq_some]
    exact findThreadFrom_crossesExtension_iff prepared disjoint heights live bottom ha seed result p

end LinkedMap

end Seidel
