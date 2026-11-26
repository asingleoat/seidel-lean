import Seidel.Determinacy
import Seidel.Input
import Seidel.WallSplit

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem blend_at_height {a b : Point K} (hy : b.y = a.y) (u : K) :
    (a.blend b u).y = a.y := by
  simp only [Point.blend, hy]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem blend_one (a b : Point K) : a.blend b 1 = b := by
  cases b
  simp [Point.blend]

private theorem blend_x_near {a b : Point K} (hne : a.x ≠ b.x) {u : K}
    (hu : 0 < u) (hu' : u < 1) : StrictlyBetween a.x b.x (a.blend b u).x := by
  have positive : 0 < 1 - u := sub_pos.mpr hu'
  have fromStart : (a.blend b u).x - a.x = u * (b.x - a.x) := by
    simp only [Point.blend]
    ring
  have fromEnd : b.x - (a.blend b u).x = (1 - u) * (b.x - a.x) := by
    simp only [Point.blend]
    ring
  rcases lt_or_gt_of_ne hne with lt | gt
  · refine Or.inl ⟨sub_pos.mp ?_, sub_pos.mp ?_⟩
    · rw [fromStart]; exact mul_pos hu (sub_pos.mpr lt)
    · rw [fromEnd]; exact mul_pos positive (sub_pos.mpr lt)
  · refine Or.inr ⟨sub_neg.mp ?_, sub_neg.mp ?_⟩
    · rw [fromEnd]; exact mul_neg_of_pos_of_neg positive (sub_neg.mpr gt)
    · rw [fromStart]; exact mul_neg_of_pos_of_neg hu (sub_neg.mpr gt)

private theorem exists_blend_x {a b : Point K} {x : K} (h : StrictlyBetween a.x b.x x) :
    ∃ u : K, 0 < u ∧ u < 1 ∧ (a.blend b u).x = x := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have d : 0 < b.x - a.x := sub_pos.mpr (ha.trans hb)
    let u := (x - a.x) / (b.x - a.x)
    refine ⟨u, div_pos (sub_pos.mpr ha) d, (div_lt_one₀ d).mpr (sub_lt_sub_right hb _), ?_⟩
    calc
      (a.blend b u).x = a.x + u * (b.x - a.x) := by simp only [Point.blend]; ring
      _ = x := by simp [u, d.ne']
  · have d : 0 < a.x - b.x := sub_pos.mpr (hb.trans ha)
    let u := (a.x - x) / (a.x - b.x)
    refine ⟨u, div_pos (sub_pos.mpr ha) d, (div_lt_one₀ d).mpr (sub_lt_sub_left hb _), ?_⟩
    calc
      (a.blend b u).x = a.x - u * (a.x - b.x) := by simp only [Point.blend]; ring
      _ = x := by simp [u, d.ne']

namespace TrapezoidMap

/-- A horizontal slice with only segment boundary at its height determines
the fresh extension, even when another endpoint wall has already been opened. -/
theorem fresh_wall_eq_slice_of_height {m : TrapezoidMap K} {edges : List (Segment K)}
    {boundary : Point K → Prop} (valid : m.RealizesBoundary boundary)
    {id : CellId} {c : Trapezoid K} (hc : m.cell? id = some c) {p : Point K} (inside : c.Interior p)
    (atHeight : ∀ r, r.y = p.y → (boundary r ↔ ∃ s ∈ edges, s.OnSegment r))
    (q : Point K) : OnExtension edges p q ↔ q.y = p.y ∧ c.WeakInterior q := by
  constructor
  · rintro ⟨hy, clear⟩
    refine ⟨hy, ?_⟩
    by_contra outside
    have hn : ¬ c.Interior q := fun h => outside (c.weakInterior_of_interior h)
    obtain ⟨u, hu, hu', facet⟩ := c.exists_facet_on_exit inside hn
    have lt : u < 1 := lt_of_le_of_ne hu' fun he => by
      subst u
      rw [blend_one] at facet
      exact outside ((c.onFacet_iff q).mp facet).1
    have xNe : p.x ≠ q.x := by
      intro he
      have eq : p = q := by cases p; cases q; simp_all
      exact outside (eq ▸ c.weakInterior_of_interior inside)
    have blendY := blend_at_height hy u
    have between := blend_x_near xNe hu lt
    obtain ⟨s, hs, hit⟩ := (atHeight _ blendY).mp (valid.facetOn hc facet)
    have blendX : (p.blend q u).x = s.xAt p.y := by simpa only [blendY] using hit.2.2
    exact clear ⟨s, hs,
      by simpa [Segment.SpansHeight, blendY] using And.intro hit.1 hit.2.1, blendX ▸ between⟩
  · rintro ⟨hy, weak⟩
    refine ⟨hy, ?_⟩
    rintro ⟨s, hs, span, between⟩
    obtain ⟨u, hu, hu', blendX⟩ := exists_blend_x between
    have blendY := blend_at_height hy u
    have mem : s.OnSegment (p.blend q u) := by
      unfold Segment.SpansHeight at span
      exact ⟨by simpa [blendY] using span.1, by simpa [blendY] using span.2,
        by simpa [blendY] using blendX⟩
    exact valid.interiorOff hc (c.interior_blend_to_weak inside weak hu.le hu')
      ((atHeight _ blendY).mpr ⟨s, hs, mem⟩)

/-- At a fresh vertex height the old cell determines the entire clipped
horizontal extension, including both stopping points. -/
theorem fresh_wall_eq_slice {m : TrapezoidMap K} {edges : List (Segment K)}
    (valid : m.Realizes edges) {id : CellId} {c : Trapezoid K} (hc : m.cell? id = some c)
    {p : Point K} (inside : c.Interior p) (fresh : ∀ v, IsVertex edges v → v.y ≠ p.y)
    (q : Point K) : OnExtension edges p q ↔ q.y = p.y ∧ c.WeakInterior q := by
  apply fresh_wall_eq_slice_of_height valid hc inside ?_ q
  intro r hr
  constructor
  · rintro (hit | ⟨s, hs, h | h⟩)
    · exact hit
    · exact (fresh s.lower ⟨s, hs, Or.inl rfl⟩ (h.1.symm.trans hr)).elim
    · exact (fresh s.upper ⟨s, hs, Or.inr rfl⟩ (h.1.symm.trans hr)).elim
  · exact Or.inl

end TrapezoidMap

namespace LinkedMap

/-- Opening a fresh wall removes exactly its clipped extension from the
complement of the old boundary. -/
theorem openWall_complement {m n : LinkedMap K} {edges : List (Segment K)}
    {boundary : Point K → Prop} (valid : m.history.RealizesBoundary boundary)
    (unique : ∀ q i j, m.history.Contains i q → m.history.Contains j q → i = j)
    (aligned : m.links.size = m.history.nodes.size) {id : CellId} {c : Trapezoid K}
    (hc : m.history.cell? id = some c) {p : Point K} (inside : c.Interior p)
    (atHeight : ∀ r, r.y = p.y → (boundary r ↔ ∃ s ∈ edges, s.OnSegment r))
    (split : m.openWall id p = some n) (q : Point K) :
    (∃ j, n.history.Contains j q) ↔ ¬ boundary q ∧ ¬ OnExtension edges p q := by
  have wall := TrapezoidMap.fresh_wall_eq_slice_of_height valid hc inside atHeight q
  rw [openWall_coverage aligned hc inside split]
  constructor
  · rintro (⟨j, hne, d, hd, hi⟩ | ⟨hi, hy⟩)
    · have off := valid.interiorOff hd hi
      refine ⟨off, fun hit => ?_⟩
      have hWeak := (wall.mp hit).2
      have int : c.Interior q := by
        by_contra ni
        exact off (valid.facetOn hc ((c.onFacet_iff q).mpr ⟨hWeak, ni⟩))
      exact hne (unique q j id ⟨d, hd, hi⟩ ⟨c, hc, int⟩)
    · exact ⟨valid.interiorOff hc hi, fun hit => hy (wall.mp hit).1⟩
  · rintro ⟨off, notWall⟩
    obtain ⟨j, d, hd, int⟩ := valid.covers q off
    by_cases hj : j = id
    · subst j
      have eq := Option.some.inj (hc.symm.trans hd)
      subst d
      exact Or.inr ⟨int, fun hy => notWall (wall.mpr ⟨hy, c.weakInterior_of_interior int⟩)⟩
    · exact Or.inl ⟨j, hj, d, hd, int⟩

/-- The endpoint-opening stage preserves the geometric realization invariant,
with the fresh clipped extension added to its temporary boundary. -/
theorem openWall_realizesBoundary {m n : LinkedMap K} {edges : List (Segment K)}
    {boundary : Point K → Prop} (valid : m.history.RealizesBoundary boundary)
    (unique : ∀ q i j, m.history.Contains i q → m.history.Contains j q → i = j)
    (aligned : m.links.size = m.history.nodes.size) {id : CellId} {c : Trapezoid K}
    (hc : m.history.cell? id = some c) {p : Point K} (inside : c.Interior p)
    (atHeight : ∀ r, r.y = p.y → (boundary r ↔ ∃ s ∈ edges, s.OnSegment r))
    (split : m.openWall id p = some n) :
    n.history.RealizesBoundary (fun q => boundary q ∨ OnExtension edges p q) := by
  let lo := { c with top := some p }
  let hi := { c with bottom := some p }
  have newCell {j : CellId} {d : Trapezoid K} (h : n.history.cell? j = some d) :
      d = lo ∨ d = hi ∨ m.history.cell? j = some d := by
    rw [openWall_cells aligned hc split] at h
    split_ifs at h
    · exact Or.inr (Or.inl (Option.some.inj h).symm)
    · exact Or.inl (Option.some.inj h).symm
    · exact Or.inr (Or.inr h)
  have complement := openWall_complement valid unique aligned hc inside atHeight split
  have finish (q : Point K) (weak : c.WeakInterior q) (onWall : c.Interior q → q.y = p.y) :
      boundary q ∨ OnExtension edges p q := by
    by_cases h : c.Interior q
    · exact Or.inr ((TrapezoidMap.fresh_wall_eq_slice_of_height valid hc inside atHeight q).mpr
        ⟨onWall h, weak⟩)
    · exact Or.inl (valid.facetOn hc ((c.onFacet_iff q).mpr ⟨weak, h⟩))
  have vertical_point (dy : K) : ∃ ε : K, 0 < ε ∧ c.Interior (p.advance ⟨0, dy⟩ ε) := by
    obtain ⟨radius, hr, h⟩ := c.interior_stays_along p ⟨0, dy⟩ inside
    have two : (0 : K) < 2 := by simp
    have half : radius / 2 < radius := (div_lt_iff₀ two).mpr (by
      rw [mul_two]
      exact lt_add_of_pos_right _ hr)
    exact ⟨radius / 2, div_pos hr two, h _ (div_pos hr two) half⟩
  constructor
  · intro q h
    exact (complement q).mpr (not_or.mp h)
  · intro j d hd q h
    exact not_or.mpr ((complement q).mp ⟨j, d, hd, h⟩)
  · intro j d hd q h
    rcases newCell hd with rfl | rfl | held
    · obtain ⟨weakOld, hle⟩ := (c.weakInterior_split p q inside).1.mp ((lo.onFacet_iff q).mp h).1
      apply finish q weakOld
      intro hOld
      by_contra hne
      exact ((lo.onFacet_iff q).mp h).2 ((c.interior_split p q inside).1.mpr
        ⟨hOld, lt_of_le_of_ne hle hne⟩)
    · obtain ⟨weakOld, hle⟩ := (c.weakInterior_split p q inside).2.mp ((hi.onFacet_iff q).mp h).1
      apply finish q weakOld
      intro hOld
      by_contra hne
      exact ((hi.onFacet_iff q).mp h).2 ((c.interior_split p q inside).2.mpr
        ⟨hOld, lt_of_le_of_ne hle (Ne.symm hne)⟩)
    · exact Or.inl (valid.facetOn held h)
  · intro j d hd
    rcases newCell hd with rfl | rfl | held
    · obtain ⟨ε, hε, hp⟩ := vertical_point (-1)
      exact ⟨_, (c.interior_split p _ inside).1.mpr
        ⟨hp, by simpa [Point.advance, sub_eq_add_neg] using sub_lt_self p.y hε⟩⟩
    · obtain ⟨ε, hε, hp⟩ := vertical_point 1
      exact ⟨_, (c.interior_split p _ inside).2.mpr
        ⟨hp, by simpa [Point.advance] using lt_add_of_pos_right p.y hε⟩⟩
    · exact valid.nonempty held

end LinkedMap
end Seidel
