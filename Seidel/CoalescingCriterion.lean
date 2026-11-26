import Seidel.ThreadProgress

namespace Seidel.LinkedMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}

/-- An old segment reaching a top wall from below cannot pass through its open slice. -/
theorem PreparedGeometry.clear_top_slice (g : m.PreparedGeometry edges s) {i c p} (hc : m.history.cell? i = some c)
    (wall : c.top = some p) {t} (mem : t ∈ edges) (lo : t.lower.y < p.y) (hi : p.y ≤ t.upper.y) :
    ¬ c.OpenSlice p.y (t.xAt p.y) := by
  intro slice
  obtain ⟨w, hw⟩ := g.realizes.nonempty hc
  have above : c.bottom.elim True (fun v => v.y < p.y) := by
    cases hb : c.bottom with
    | none => trivial
    | some b => exact (show b.y < w.y by simpa [hb] using hw.1).trans
                        (show w.y < p.y by simpa [wall] using hw.2.1)
  let partialCell := {c with top := none}
  let slope := (t.upper.x - t.lower.x) / (t.upper.y - t.lower.y)
  let dir : Point K := ⟨-slope,-1⟩
  obtain ⟨r, hr, within⟩ := partialCell.interior_stays_along (t.pointAt p.y) dir ⟨above, trivial, slice⟩
  obtain ⟨ε, he, cap⟩ := exists_between (lt_min hr (sub_pos.mpr lo))
  have move : (t.pointAt p.y).advance dir ε = t.pointAt (p.y + -ε) := by
    rw [t.pointAt_advance]
    simp [dir, slope, Point.advance]
  have inside := within ε he (lt_min_iff.mp cap).1
  rw [move] at inside
  have lower : t.lower.y < p.y + -ε := by have := (lt_min_iff.mp cap).2; grind
  have upper : p.y + -ε < p.y := by grind
  exact g.realizes.interiorOff hc ⟨inside.1, by simpa [wall, Segment.pointAt] using upper, inside.2.2⟩
    (Or.inl ⟨t, mem, lower.le, upper.le.trans hi, rfl⟩)

/-- An old segment reaching a bottom wall from above cannot pass through its open slice. -/
theorem PreparedGeometry.clear_bottom_slice (g : m.PreparedGeometry edges s) {i c p} (hc : m.history.cell? i = some c)
    (wall : c.bottom = some p) {t} (mem : t ∈ edges) (lo : t.lower.y ≤ p.y) (hi : p.y < t.upper.y) :
    ¬ c.OpenSlice p.y (t.xAt p.y) := by
  intro slice
  obtain ⟨w, hw⟩ := g.realizes.nonempty hc
  have below : c.top.elim True (fun v => p.y < v.y) := by
    cases ht : c.top with
    | none => trivial
    | some b => exact (show p.y < w.y by simpa [wall] using hw.1).trans
                        (show w.y < b.y by simpa [ht] using hw.2.1)
  let dir : Point K := ⟨(t.upper.x - t.lower.x) / (t.upper.y - t.lower.y),1⟩
  obtain ⟨r, hr, within⟩ := c.interior_along_from_bottom wall (q := t.pointAt p.y) (d := dir)
    rfl below slice zero_lt_one
  obtain ⟨ε, he, cap⟩ := exists_between (lt_min hr (sub_pos.mpr hi))
  have inside := within ε he (lt_min_iff.mp cap).1
  rw [← t.pointAt_advance] at inside
  have upper : p.y + ε < t.upper.y := by have := (lt_min_iff.mp cap).2; grind
  exact g.realizes.interiorOff hc inside (Or.inl ⟨t, mem, lo.trans (le_add_of_nonneg_right he.le), upper.le, rfl⟩)

omit [Field K] [IsStrictOrderedRing K] in
/-- Two finite or infinite lateral bounds are the same if each live support
lies outside the other open slice and equal intercepts identify the supports. -/
private theorem matchBounds {a b : Option (Segment K)} {v : Segment K → K}
    (outsideA : ∀ t, b = some t → ¬ a.elim True (fun u => v t < v u))
    (outsideB : ∀ t, a = some t → ¬ b.elim True (fun u => v t < v u))
    (unique : ∀ t u, a = some t → b = some u → v t = v u → t = u) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some t => exact (outsideA t rfl trivial).elim
  | some t =>
    cases b with
    | none => exact (outsideB t rfl trivial).elim
    | some u =>
      exact congrArg some (unique t u rfl rfl (le_antisymm (le_of_not_gt (outsideA u rfl))
        (le_of_not_gt (outsideB t rfl))))

/-- At a crossed horizontal wall exactly the half opposite its vertex coalesces. -/
theorem PreparedGeometry.coalescing_iff (g : m.PreparedGeometry edges s)
    (old : NonCrossingPrefix edges) (disjoint : ∀ t ∈ edges, s.NonCrossing t)
    (heights : DistinctVertexHeights (s :: edges)) {i j a b p}
    (ha : m.history.cell? i = some a) (hb : m.history.cell? j = some b)
    (top : a.top = some p) (bottom : b.bottom = some p) (strict : s.StrictHeight p.y)
    (sa : a.OpenSlice p.y (s.xAt p.y)) (sb : b.OpenSlice p.y (s.xAt p.y)) :
    (a.right = b.right ↔ p.x < s.xAt p.y) ∧ (a.left = b.left ↔ s.xAt p.y < p.x) := by
  let x := s.xAt p.y
  let v := fun t : Segment K => t.xAt p.y
  have vertex := (g.bounds ha).wall p (Or.inr top)
  have oldVertex : IsVertex edges p := by
    rcases (isVertex_cons _ _ _).mp vertex with eq | eq | h
    · exact (strict.1.ne (congrArg Point.y eq).symm).elim
    · exact (strict.2.ne (congrArg Point.y eq)).elim
    · exact h
  obtain ⟨inc, memInc, endpoint⟩ := oldVertex
  have onInc := inc.onSegment_at_endpoint endpoint
  have off (t : Segment K) (ht : t ∈ edges) : ¬ t.OnSegment (s.pointAt p.y) := by
    intro hit
    rcases (disjoint t ht (s.pointAt p.y) ⟨strict.1.le, strict.2.le, rfl⟩ hit).1 with h | h
    · exact strict.1.ne (congrArg Point.y h).symm
    · have eq := congrArg Point.y h
      exact strict.2.ne eq
  have px : p.x ≠ x := by
    intro h
    exact off inc memInc ⟨onInc.1, onInc.2.1, h.symm.trans onInc.2.2⟩
  obtain ⟨u, hu⟩ := g.realizes.nonempty ha
  obtain ⟨w, hw⟩ := g.realizes.nonempty hb
  have below : u.y < p.y := by simpa [top] using hu.2.1
  have above : p.y < w.y := by simpa [bottom] using hw.1
  have closedA : a.BetweenWallsClosed p.y := by
    constructor
    · cases h : a.bottom with
      | none => trivial
      | some q => exact (show q.y < u.y by simpa [h] using hu.1).le.trans below.le
    · simp [top]
  have closedB : b.BetweenWallsClosed p.y := by
    constructor
    · simp [bottom]
    · cases h : b.top with
      | none => trivial
      | some q => exact above.le.trans (show w.y < q.y by simpa [h] using hw.2.1).le
  have supportA {t} (side : a.left = some t ∨ a.right = some t) :
      t ∈ edges ∧ t.lower.y < p.y ∧ p.y ≤ t.upper.y := by
    obtain ⟨mem, span⟩ := (g.bounds ha).side t side
    exact ⟨mem, ((g.bounds ha).strictHeight side ((a.interior_iff_betweenWalls _).mp hu).1).1.trans below,
      (span _ closedA).2⟩
  have supportB {t} (side : b.left = some t ∨ b.right = some t) :
      t ∈ edges ∧ t.lower.y ≤ p.y ∧ p.y < t.upper.y := by
    obtain ⟨mem, span⟩ := (g.bounds hb).side t side
    exact ⟨mem, (span _ closedB).1,
      above.trans ((g.bounds hb).strictHeight side ((b.interior_iff_betweenWalls _).mp hw).1).2⟩
  have strictAt {t : Segment K} (mem : t ∈ edges) (span : t.SpansHeight p.y)
      (away : v t ≠ p.x) : t.StrictHeight p.y := by
    have neq (q : Point K) (endpt : q = t.lower ∨ q = t.upper) : p.y ≠ q.y := by
      intro eq
      have same := heights p q vertex ⟨t, List.mem_cons_of_mem _ mem, endpt⟩ eq
      subst q
      exact away (t.onSegment_at_endpoint endpt).2.2.symm
    exact ⟨lt_of_le_of_ne span.1 (neq t.lower (Or.inl rfl)).symm,
      lt_of_le_of_ne span.2 (neq t.upper (Or.inr rfl))⟩
  have unique {t u : Segment K} (mt : t ∈ edges) (mu : u ∈ edges)
      (st : t.StrictHeight p.y) (su : u.StrictHeight p.y) (eq : v t = v u) : t = u := by
    by_contra h
    exact Segment.xAt_ne_of_nonCrossing (old t mt u mu h) st su eq
  have noBoth : ¬ (a.OpenSlice p.y p.x ∧ b.OpenSlice p.y p.x) := by
    intro h
    rcases endpoint with rfl | rfl
    · exact g.clear_bottom_slice hb bottom memInc le_rfl inc.lower_lt_upper (by simpa using h.2)
    · exact g.clear_top_slice ha top memInc inc.lower_lt_upper le_rfl (by simpa using h.1)
  have facet : a.OnFacet (s.pointAt p.y) := by
    apply (a.onFacet_iff _).mpr
    refine ⟨⟨closedA.1, closedA.2, ?_⟩, fun h => (lt_irrefl p.y) (by simpa [top, Segment.pointAt] using h.2.1)⟩
    exact (Trapezoid.weakInterior_of_interior ({ a with top := none, bottom := none })
      (q := s.pointAt p.y) ⟨trivial, trivial, sa⟩).2.2
  have extension : OnExtension edges p (s.pointAt p.y) := by
    rcases g.realizes.facetOn ha facet with ⟨t, mt, hit⟩ | ⟨q, vq, ext⟩
    · exact (off t mt hit).elim
    · exact (heights p q vertex vq ext.1) ▸ ext
  have commonAway {t} (atA : a.left = some t ∨ a.right = some t)
      (atB : b.left = some t ∨ b.right = some t) : v t ≠ p.x := by
    obtain ⟨mt, lo, _⟩ := supportA atA
    obtain ⟨_, _, hi⟩ := supportB atB
    intro eq
    have ne : t ≠ inc := by
      rintro rfl
      rcases endpoint with rfl | rfl
      · exact lt_irrefl _ lo
      · exact lt_irrefl _ hi
    rcases (old t mt inc memInc ne p ⟨lo.le, hi.le, eq.symm⟩ onInc).1 with h | h
    · exact lo.ne (congrArg Point.y h).symm
    · exact hi.ne (congrArg Point.y h)
  constructor
  · constructor
    · intro same
      change p.x < x
      by_contra h
      have rev : x < p.x := by grind
      have otherA : a.left.elim True (fun t => v t < p.x) := by
        cases h : a.left with
        | none => trivial
        | some t =>
          have prev := sa.1
          simp only [h, Option.elim] at prev
          change v t < x at prev
          grind
      have otherB : b.left.elim True (fun t => v t < p.x) := by
        cases h : b.left with
        | none => trivial
        | some t =>
          have prev := sb.1
          simp only [h, Option.elim] at prev
          change v t < x at prev
          grind
      apply noBoth
      have bound : a.right.elim True (fun t => p.x < v t) := by
        cases h : a.right with
        | none => trivial
        | some t =>
          have h' := same.symm.trans h
          obtain ⟨mem,lo,hi⟩ := supportA (Or.inr h)
          have away := commonAway (Or.inr h) (Or.inr h')
          have toward := sa.2
          simp only [h, Option.elim] at toward
          change x < v t at toward
          change p.x < v t
          by_contra hn
          exact extension.2 ⟨t, mem, ⟨lo.le,hi⟩, Or.inr ⟨toward, by change v t < p.x; grind⟩⟩
      exact ⟨⟨otherA, bound⟩, ⟨otherB, same ▸ bound⟩⟩
    · intro orient
      change p.x < x at orient
      apply matchBounds (v := fun t => v t)
      · intro t ht inside
        obtain ⟨mem,lo,hi⟩ := supportB (Or.inr ht)
        have toward := sb.2
        simp only [ht, Option.elim] at toward
        change x < v t at toward
        have st := strictAt mem ⟨lo, hi.le⟩ (by grind : v t ≠ p.x)
        apply g.clear_top_slice ha top mem st.1 st.2.le
        constructor
        · cases h : a.left with
          | none => trivial
          | some u =>
            have prev := sa.1
            simp only [h, Option.elim] at prev
            change v u < x at prev
            change v u < v t
            grind
        · exact inside
      · intro t ht inside
        obtain ⟨mem,lo,hi⟩ := supportA (Or.inr ht)
        have toward := sa.2
        simp only [ht, Option.elim] at toward
        change x < v t at toward
        have st := strictAt mem ⟨lo.le, hi⟩ (by grind : v t ≠ p.x)
        apply g.clear_bottom_slice hb bottom mem st.1.le st.2
        constructor
        · cases h : b.left with
          | none => trivial
          | some u =>
            have prev := sb.1
            simp only [h, Option.elim] at prev
            change v u < x at prev
            change v u < v t
            grind
        · exact inside
      · intro t u ht hu eq
        obtain ⟨mt,lo,hi⟩ := supportA (Or.inr ht)
        obtain ⟨mu,lo',hi'⟩ := supportB (Or.inr hu)
        have tx := sa.2
        have ux := sb.2
        simp only [ht, Option.elim] at tx
        simp only [hu, Option.elim] at ux
        change x < v t at tx
        change x < v u at ux
        exact unique mt mu (strictAt mt ⟨lo.le, hi⟩ (by grind))
          (strictAt mu ⟨lo', hi'.le⟩ (by grind)) (by simpa using eq)
  · constructor
    · intro same
      change x < p.x
      by_contra h
      have rev : p.x < x := by grind
      have otherA : a.right.elim True (fun t => p.x < v t) := by
        cases h : a.right with
        | none => trivial
        | some t =>
          have prev := sa.2
          simp only [h, Option.elim] at prev
          change x < v t at prev
          grind
      have otherB : b.right.elim True (fun t => p.x < v t) := by
        cases h : b.right with
        | none => trivial
        | some t =>
          have prev := sb.2
          simp only [h, Option.elim] at prev
          change x < v t at prev
          grind
      apply noBoth
      have bound : a.left.elim True (fun t => v t < p.x) := by
        cases h : a.left with
        | none => trivial
        | some t =>
          have h' := same.symm.trans h
          obtain ⟨mem,lo,hi⟩ := supportA (Or.inl h)
          have away := commonAway (Or.inl h) (Or.inl h')
          have toward := sa.1
          simp only [h, Option.elim] at toward
          change v t < x at toward
          change v t < p.x
          by_contra hn
          exact extension.2 ⟨t, mem, ⟨lo.le,hi⟩, Or.inl ⟨by change p.x < v t; grind, toward⟩⟩
      exact ⟨⟨bound, otherA⟩, ⟨same ▸ bound, otherB⟩⟩
    · intro orient
      change x < p.x at orient
      apply matchBounds (v := fun t => -v t)
      · intro t ht inside
        obtain ⟨mem,lo,hi⟩ := supportB (Or.inl ht)
        have toward := sb.1
        simp only [ht, Option.elim] at toward
        change v t < x at toward
        have st := strictAt mem ⟨lo, hi.le⟩ (by grind : v t ≠ p.x)
        apply g.clear_top_slice ha top mem st.1 st.2.le
        constructor
        · cases h : a.left with
          | none => trivial
          | some u => simpa [h] using inside
        · cases h : a.right with
          | none => trivial
          | some u =>
            have prev := sa.2
            simp only [h, Option.elim] at prev
            change x < v u at prev
            change v t < v u
            grind
      · intro t ht inside
        obtain ⟨mem,lo,hi⟩ := supportA (Or.inl ht)
        have toward := sa.1
        simp only [ht, Option.elim] at toward
        change v t < x at toward
        have st := strictAt mem ⟨lo.le, hi⟩ (by grind : v t ≠ p.x)
        apply g.clear_bottom_slice hb bottom mem st.1.le st.2
        constructor
        · cases h : b.left with
          | none => trivial
          | some u => simpa [h] using inside
        · cases h : b.right with
          | none => trivial
          | some u =>
            have prev := sb.2
            simp only [h, Option.elim] at prev
            change x < v u at prev
            change v t < v u
            grind
      · intro t u ht hu eq
        obtain ⟨mt,lo,hi⟩ := supportA (Or.inl ht)
        obtain ⟨mu,lo',hi'⟩ := supportB (Or.inl hu)
        have tx := sa.1
        have ux := sb.1
        simp only [ht, Option.elim] at tx
        simp only [hu, Option.elim] at ux
        change v t < x at tx
        change v u < x at ux
        exact unique mt mu (strictAt mt ⟨lo.le, hi⟩ (by grind))
          (strictAt mu ⟨lo', hi'.le⟩ (by grind)) (by simpa using eq)

end Seidel.LinkedMap
