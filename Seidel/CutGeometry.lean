import Seidel.CellGeometry

namespace Seidel
namespace Trapezoid

variable {K : Type} [Field K] [LinearOrder K]

/-- The segment is strictly between the old lateral supports throughout the
cell height range. Replacing the right or left support restricts the old
cell to the corresponding side of the segment. -/
theorem interior_cut (c : Trapezoid K) (s : Segment K) (q : Point K)
    (crosses : ∀ y, c.bottom.elim True (fun p => p.y < y) →
      c.top.elim True (fun p => y < p.y) → c.OpenSlice y (s.xAt y)) :
    (Interior { c with right := some s } q ↔ c.Interior q ∧ q.x < s.xAt q.y) ∧
    (Interior { c with left := some s } q ↔ c.Interior q ∧ s.xAt q.y < q.x) := by
  constructor
  · constructor
    · rintro ⟨bot, top, lo, cut⟩
      refine ⟨⟨bot, top, lo, ?_⟩, cut⟩
      have right := (crosses q.y bot top).2
      cases h : c.right with
      | none => trivial
      | some edge => exact cut.trans (by simpa [h] using right)
    · rintro ⟨⟨bot, top, lo, _⟩, cut⟩
      exact ⟨bot, top, lo, cut⟩
  · constructor
    · rintro ⟨bot, top, cut, hi⟩
      refine ⟨⟨bot, top, ?_, hi⟩, cut⟩
      have left := (crosses q.y bot top).1
      cases h : c.left with
      | none => trivial
      | some edge => exact (show edge.xAt q.y < s.xAt q.y by simpa [h] using left).trans cut
    · rintro ⟨⟨bot, top, _, hi⟩, cut⟩
      exact ⟨bot, top, cut, hi⟩

/-- The two strict halves cover the old interior off the inserted segment. -/
theorem interior_cut_covers (c : Trapezoid K) (s : Segment K) (q : Point K)
    (crosses : ∀ y, c.bottom.elim True (fun p => p.y < y) →
      c.top.elim True (fun p => y < p.y) → c.OpenSlice y (s.xAt y))
    (spans : c.Interior q → s.lower.y ≤ q.y ∧ q.y ≤ s.upper.y) :
    (Interior { c with right := some s } q ∨ Interior { c with left := some s } q) ↔
      c.Interior q ∧ ¬ s.OnSegment q := by
  rw [(c.interior_cut s q crosses).1, (c.interior_cut s q crosses).2]
  constructor
  · rintro (⟨h, lt⟩ | ⟨h, gt⟩)
    · exact ⟨h, fun hit => lt.ne hit.2.2⟩
    · exact ⟨h, fun hit => gt.ne' hit.2.2⟩
  · rintro ⟨h, avoid⟩
    have range := spans h
    have hx : q.x ≠ s.xAt q.y := fun eq => avoid ⟨range.1, range.2, eq⟩
    exact (lt_or_gt_of_ne hx).imp (And.intro h) (And.intro h)

variable [IsStrictOrderedRing K]

/-- A noncrossing edge keeps its place between any lateral supports that
are active throughout the traversed height interval. -/
theorem cut_stays_in_slice {c : Trapezoid K} {s : Segment K} {a b : K}
    (atA : c.OpenSlice a (s.xAt a)) (ha : s.StrictHeight a) (hb : s.StrictHeight b)
    (sides : ∀ t, (c.left = some t ∨ c.right = some t) →
      t.StrictHeight a ∧ t.StrictHeight b ∧ s.NonCrossing t) :
    c.OpenSlice b (s.xAt b) := by
  constructor
  · cases h : c.left with
    | none => trivial
    | some t =>
      obtain ⟨ta, tb, disjoint⟩ := sides t (Or.inl h)
      exact Segment.xAt_order_on_overlap disjoint.symm ta ha tb hb (by simpa [h] using atA.1)
  · cases h : c.right with
    | none => trivial
    | some t =>
      obtain ⟨ta, tb, disjoint⟩ := sides t (Or.inr h)
      exact Segment.xAt_order_on_overlap disjoint ha ta hb tb (by simpa [h] using atA.2)

/-- At an endpoint height, the order between supports and the cut may
become equality. It cannot reverse. -/
theorem cut_weak_side_bounds {c : Trapezoid K} {s : Segment K} {a b : K}
    (atA : c.OpenSlice a (s.xAt a)) (ha : s.StrictHeight a)
    (hb : s.lower.y ≤ b ∧ b ≤ s.upper.y)
    (sides : ∀ t, (c.left = some t ∨ c.right = some t) →
      t.StrictHeight a ∧ (t.lower.y ≤ b ∧ b ≤ t.upper.y) ∧ s.NonCrossing t) :
    c.left.elim True (fun t => t.xAt b ≤ s.xAt b) ∧
    c.right.elim True (fun t => s.xAt b ≤ t.xAt b) := by
  constructor
  · cases h : c.left with
    | none => trivial
    | some t =>
      obtain ⟨ta, tb, disjoint⟩ := sides t (Or.inl h)
      exact Segment.xAt_le_on_closed_overlap disjoint.symm ta ha tb hb (by simpa [h] using atA.1)
  · cases h : c.right with
    | none => trivial
    | some t =>
      obtain ⟨ta, tb, disjoint⟩ := sides t (Or.inr h)
      exact Segment.xAt_le_on_closed_overlap disjoint ha ta hb tb (by simpa [h] using atA.2)

/-- Before merging, the only new boundary introduced by the cut inside the
old trapezoid is the inserted segment. -/
theorem cut_facet (c : Trapezoid K) (s : Segment K) (q : Point K)
    (crosses : ∀ y, c.bottom.elim True (fun p => p.y < y) →
      c.top.elim True (fun p => y < p.y) → c.OpenSlice y (s.xAt y))
    (weakCut : c.WeakInterior ⟨s.xAt q.y, q.y⟩)
    (spans : c.Interior q → s.lower.y ≤ q.y ∧ q.y ≤ s.upper.y)
    (hf : OnFacet { c with right := some s } q ∨ OnFacet { c with left := some s } q) :
    c.OnFacet q ∨ s.OnSegment q := by
  have finish (oldWeak : c.WeakInterior q) (eqAt : c.Interior q → q.x = s.xAt q.y) :
      c.OnFacet q ∨ s.OnSegment q := by
    by_cases h : c.Interior q
    · exact Or.inr ⟨(spans h).1, (spans h).2, eqAt h⟩
    · exact Or.inl ((c.onFacet_iff q).mpr ⟨oldWeak, h⟩)
  rcases hf with h | h
  · obtain ⟨⟨bot, top, left, hit⟩, no⟩ := (onFacet_iff _ q).mp h
    have right : c.right.elim True (fun t => q.x ≤ t.xAt q.y) := by
      have b := weakCut.2.2.2
      cases hr : c.right with
      | none => trivial
      | some t => exact (show q.x ≤ s.xAt q.y from hit).trans (by simpa [hr] using b)
    apply finish ⟨bot, top, left, right⟩
    intro hold
    by_contra hne
    exact no ((c.interior_cut s q crosses).1.mpr ⟨hold, lt_of_le_of_ne hit hne⟩)
  · obtain ⟨⟨bot, top, hit, right⟩, no⟩ := (onFacet_iff _ q).mp h
    have left : c.left.elim True (fun t => t.xAt q.y ≤ q.x) := by
      have b := weakCut.2.2.1
      cases hl : c.left with
      | none => trivial
      | some t => exact (show t.xAt q.y ≤ s.xAt q.y by simpa [hl] using b).trans hit
    apply finish ⟨bot, top, left, right⟩
    intro hold
    by_contra hne
    exact no ((c.interior_cut s q crosses).2.mpr ⟨hold, lt_of_le_of_ne hit (Ne.symm hne)⟩)

omit [IsStrictOrderedRing K] in

/-- Joining at a common horizontal wall adds its open slice to the two old
interiors when both cells have the same lateral supports. -/
theorem interior_join (lower upper : Trapezoid K) (wall q : Point K)
    (hTop : lower.top = some wall) (hBottom : upper.bottom = some wall)
    (hLeft : lower.left = upper.left) (hRight : lower.right = upper.right)
    (below : lower.bottom.elim True (fun p => p.y < wall.y))
    (above : upper.top.elim True (fun p => wall.y < p.y)) :
    Interior { lower with top := upper.top } q ↔
      lower.Interior q ∨ upper.Interior q ∨ (q.y = wall.y ∧ lower.OpenSlice q.y q.x) := by
  have sides : lower.OpenSlice q.y q.x ↔ upper.OpenSlice q.y q.x := by
    simp [OpenSlice, hLeft, hRight]
  constructor
  · rintro ⟨bot, top, slice⟩
    rcases lt_trichotomy q.y wall.y with hl | he | hh
    · exact Or.inl ⟨bot, by simpa [hTop] using hl, slice⟩
    · exact Or.inr (Or.inr ⟨he, slice⟩)
    · exact Or.inr (Or.inl ⟨by simpa [hBottom] using hh, top, sides.mp slice⟩)
  · rintro (⟨bot, top, slice⟩ | ⟨bot, top, slice⟩ | ⟨he, slice⟩)
    · refine ⟨bot, ?_, slice⟩
      have hl : q.y < wall.y := by simpa [hTop] using top
      cases ht : upper.top with
      | none => trivial
      | some p => exact hl.trans (by simpa [ht] using above)
    · refine ⟨?_, top, sides.mpr slice⟩
      have hh : wall.y < q.y := by simpa [hBottom] using bot
      cases hb : lower.bottom with
      | none => trivial
      | some p => exact (show p.y < wall.y by simpa [hb] using below).trans hh
    · exact ⟨he ▸ below, he ▸ above, slice⟩

end Trapezoid
end Seidel
