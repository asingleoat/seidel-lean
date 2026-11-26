import Seidel.Build
import Seidel.NeighborDegree
import Mathlib.Data.Finset.Card

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Trapezoid

/-- The finite supporting edges and wall origins of the cell survive in
the smaller edge set. An origin survives if either incident edge remains. -/
def DefinersIn (c : Trapezoid K) (edges : List (Segment K)) : Prop :=
  (∀ s, c.left = some s ∨ c.right = some s → s ∈ edges) ∧
  (∀ p, c.bottom = some p ∨ c.top = some p → IsVertex edges p)

omit [Field K] [IsStrictOrderedRing K] in
/-- Two lateral supports and one witness edge per finite wall origin suffice
to determine the cell. The witnesses can be fixed before choosing a deletion. -/
theorem exists_four_definers {edges : List (Segment K)} {c : Trapezoid K}
    (bounds : c.BoundsFrom edges (IsVertex edges)) :
    ∃ witnesses : Finset (Segment K), witnesses.card ≤ 4 ∧
      (∀ s ∈ witnesses, s ∈ edges) ∧
      ∀ old, (∀ s ∈ witnesses, s ∈ old) → c.DefinersIn old := by
  classical
  let wallEdge (p : Point K) : Option (Segment K) :=
    if h : IsVertex edges p then some (Classical.choose h) else none
  let parts := c.left.toList ++ c.right.toList ++
    (c.bottom.bind wallEdge).toList ++ (c.top.bind wallEdge).toList
  refine ⟨parts.toFinset, (List.toFinset_card_le (l := parts)).trans ?_, ?_, ?_⟩
  · have l : c.left.toList.length ≤ 1 := Option.length_toList_le
    have r : c.right.toList.length ≤ 1 := Option.length_toList_le
    have b : (c.bottom.bind wallEdge).toList.length ≤ 1 := Option.length_toList_le
    have t : (c.top.bind wallEdge).toList.length ≤ 1 := Option.length_toList_le
    simp only [parts, List.length_append]
    omega
  · intro s mem
    simp only [List.mem_toFinset, parts, List.mem_append, Option.mem_toList] at mem
    have fromWall (o : Option (Point K)) (here : o.bind wallEdge = some s) : s ∈ edges := by
      obtain ⟨p, _, picked⟩ := Option.bind_eq_some_iff.mp here
      unfold wallEdge at picked
      split at picked
      · obtain rfl := Option.some.inj picked
        exact (Classical.choose_spec (by assumption : IsVertex edges p)).1
      · cases picked
    rcases mem with ((left | right) | bottom) | top
    · exact (bounds.side s (Or.inl left)).1
    · exact (bounds.side s (Or.inr right)).1
    · exact fromWall c.bottom bottom
    · exact fromWall c.top top
  · intro old contains
    have has (s : Segment K) (mem : s ∈ parts) : s ∈ old := contains s (List.mem_toFinset.mpr mem)
    constructor
    · intro s side
      apply has s
      simp only [parts, List.mem_append, Option.mem_toList]
      exact Or.inl (Or.inl side)
    · intro p wall
      have v := bounds.wall p wall
      obtain ⟨inEdges, ep⟩ := Classical.choose_spec v
      refine ⟨Classical.choose v, has _ ?_, ep⟩
      rcases wall with lo | hi
      · simp [parts, lo, wallEdge, v]
      · simp [parts, hi, wallEdge, v]

end Trapezoid

namespace TrapezoidMap

private theorem interior_off_of_retained_sides {m : TrapezoidMap K} {edges old : List (Segment K)}
    (valid : m.Realizes edges) (nc : NonCrossingPrefix edges)
    (included : ∀ s ∈ old, s ∈ edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c)
    (bounds : c.BoundsFrom edges (IsVertex edges))
    (keepSides : ∀ s, c.left = some s ∨ c.right = some s → s ∈ old)
    {q : Point K} (inside : c.Interior q) : ¬ OnMapBoundary old q := by
  intro bad
  rcases (onMapBoundary_iff_vertices old q).mp bad with ⟨s, mem, on⟩ | ⟨p, vertex, wall⟩
  · exact valid.interiorOff live inside (Or.inl ⟨s, included s mem, on⟩)
  · obtain ⟨t, mt, endpoint⟩ := vertex
    have origin : IsVertex edges p := ⟨t, included t mt, endpoint⟩
    have height : c.BetweenWalls p.y :=
      wall.1 ▸ ((c.interior_iff_betweenWalls q).mp inside).1
    have avoids (s : Segment K) (side : c.left = some s ∨ c.right = some s) : p.x ≠ s.xAt p.y := by
      intro eq
      have span := bounds.strictHeight side height
      rcases vertex_on_segment_is_endpoint nc (bounds.side s side).1 origin ⟨span.1.le, span.2.le, eq⟩ with h | h
      · exact span.1.ne' (congrArg Point.y h)
      · exact span.2.ne (congrArg Point.y h)
    have openSlice : c.OpenSlice p.y p.x := by
      constructor
      · cases hl : c.left with
        | none => trivial
        | some s =>
          change s.xAt p.y < p.x
          by_contra! miss
          have before := lt_of_le_of_ne miss (avoids s (Or.inl hl))
          have after : s.xAt p.y < q.x := by simpa [hl, wall.1] using inside.2.2.1
          exact wall.2 ⟨s, keepSides s (Or.inl hl), (bounds.side s (Or.inl hl)).2 _ height.closed,
            Or.inl ⟨before, after⟩⟩
      · cases hr : c.right with
        | none => trivial
        | some s =>
          change p.x < s.xAt p.y
          by_contra! miss
          have after := lt_of_le_of_ne miss (avoids s (Or.inr hr)).symm
          have before : q.x < s.xAt p.y := by simpa [hr, wall.1] using inside.2.2.2
          exact wall.2 ⟨s, keepSides s (Or.inr hr), (bounds.side s (Or.inr hr)).2 _ height.closed,
            Or.inr ⟨before, after⟩⟩
    exact valid.interiorOff live ((c.interior_iff_betweenWalls p).mpr ⟨height, openSlice⟩)
      (Or.inl ⟨t, included t mt, t.onSegment_at_endpoint endpoint⟩)

private theorem facet_on_of_retained_definers {m : TrapezoidMap K} {edges old : List (Segment K)}
    (valid : m.Realizes edges) (nc : NonCrossingPrefix edges) (heights : DistinctVertexHeights edges)
    (included : ∀ s ∈ old, s ∈ edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c)
    (bounds : c.BoundsFrom edges (IsVertex edges)) (kept : c.DefinersIn old)
    {q : Point K} (facet : c.OnFacet q) : OnMapBoundary old q := by
  obtain ⟨weak, notInside⟩ := (c.onFacet_iff q).mp facet
  by_contra off
  have wallHeight (p : Point K) (h : c.bottom = some p ∨ c.top = some p) : q.y ≠ p.y := by
    intro level
    have ext := wall_extension valid nc heights live bounds h weak level
    apply off
    exact (onMapBoundary_iff_vertices old q).mpr
      (Or.inr ⟨p, kept.2 p h, ext.1, fun ⟨s, mem, blocked⟩ => ext.2 ⟨s, included s mem, blocked⟩⟩)
  have sideX (s : Segment K) (h : c.left = some s ∨ c.right = some s) : q.x ≠ s.xAt q.y := by
    intro eq
    have span := (bounds.side s h).2 q.y ⟨weak.1, weak.2.1⟩
    exact off (Or.inl ⟨s, kept.1 s h, span.1, span.2, eq⟩)
  apply notInside
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases h : c.bottom with
    | none => trivial
    | some p => exact lt_of_le_of_ne (by simpa [h] using weak.1) (wallHeight p (Or.inl h)).symm
  · cases h : c.top with
    | none => trivial
    | some p => exact lt_of_le_of_ne (by simpa [h] using weak.2.1) (wallHeight p (Or.inr h))
  · cases h : c.left with
    | none => trivial
    | some s => exact lt_of_le_of_ne (by simpa [h] using weak.2.2.1) (sideX s (Or.inl h)).symm
  · cases h : c.right with
    | none => trivial
    | some s => exact lt_of_le_of_ne (by simpa [h] using weak.2.2.2) (sideX s (Or.inr h))

/-- Deleting edges while retaining the four defining bounds preserves the
open cell in every realization of the smaller set. -/
theorem cell_survives_deletion {m n : TrapezoidMap K} {edges old : List (Segment K)}
    (valid : m.Realizes edges) (older : n.Realizes old)
    (nc : NonCrossingPrefix edges) (heights : DistinctVertexHeights edges)
    (included : ∀ s ∈ old, s ∈ edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c)
    (bounds : c.BoundsFrom edges (IsVertex edges)) (kept : c.DefinersIn old) :
    ∃ j d, n.cell? j = some d ∧ ∀ q, c.Interior q ↔ d.Interior q := by
  have off {q : Point K} (h : c.Interior q) : ¬ OnMapBoundary old q :=
    interior_off_of_retained_sides valid nc included live bounds kept.1 h
  obtain ⟨p, hp⟩ := valid.nonempty live
  obtain ⟨j, d, stored, dp⟩ := older.covers p (off hp)
  refine ⟨j, d, stored, fun q => ⟨?_, ?_⟩⟩
  · intro cq
    by_contra miss
    obtain ⟨u, nonneg, cap, facet⟩ := d.exists_facet_on_exit dp miss
    exact off (c.interior_blend hp cq nonneg.le cap) (older.facetOn stored facet)
  · intro dq
    by_contra miss
    obtain ⟨u, nonneg, cap, facet⟩ := c.exists_facet_on_exit hp miss
    exact older.interiorOff stored (d.interior_blend dp dq nonneg.le cap)
      (facet_on_of_retained_definers valid nc heights included live bounds kept facet)

end TrapezoidMap
end Seidel
