import Seidel.Input

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K]

theorem onMapBoundary_iff_vertices (edges : List (Segment K)) (q : Point K) :
    OnMapBoundary edges q ↔
      (∃ s ∈ edges, s.OnSegment q) ∨ ∃ p, IsVertex edges p ∧ OnExtension edges p q := by
  constructor
  · rintro (seg | ⟨s, hs, lo | hi⟩)
    · exact Or.inl seg
    · exact Or.inr ⟨s.lower, ⟨s, hs, Or.inl rfl⟩, lo⟩
    · exact Or.inr ⟨s.upper, ⟨s, hs, Or.inr rfl⟩, hi⟩
  · rintro (seg | ⟨_, ⟨s, hs, rfl | rfl⟩, wall⟩)
    · exact Or.inl seg
    · exact Or.inr ⟨s, hs, Or.inl wall⟩
    · exact Or.inr ⟨s, hs, Or.inr wall⟩

variable [IsStrictOrderedRing K]

theorem onExtension_insert_at_own_endpoint (edges : List (Segment K)) (s : Segment K)
    {p : Point K} (hp : p = s.lower ∨ p = s.upper) (q : Point K) :
    OnExtension (s :: edges) p q ↔ OnExtension edges p q := by
  rcases hp with rfl | rfl <;> simp [onExtension_cons_iff, StrictlyBetween]

/-- The new boundary consists of both endpoint extensions, all segments, and
the portions of old extensions for which the new segment is not in the way. -/
theorem onMapBoundary_insert_iff (edges : List (Segment K)) (s : Segment K) (q : Point K) :
    OnMapBoundary (s :: edges) q ↔ s.OnSegment q ∨ (∃ t ∈ edges, t.OnSegment q) ∨
      OnExtension edges s.lower q ∨ OnExtension edges s.upper q ∨
      ∃ p, IsVertex edges p ∧ OnExtension edges p q ∧
        ¬(s.SpansHeight p.y ∧ StrictlyBetween p.x q.x (s.xAt p.y)) := by
  rw [onMapBoundary_iff_vertices]
  have segment : (∃ t ∈ s :: edges, t.OnSegment q) ↔ s.OnSegment q ∨ (∃ t ∈ edges, t.OnSegment q) := by
    simp only [List.mem_cons]
    constructor
    · rintro ⟨t, rfl | ht, hit⟩
      · exact Or.inl hit
      · exact Or.inr ⟨t, ht, hit⟩
    · rintro (hit | ⟨t, ht, hit⟩)
      · exact ⟨s, Or.inl rfl, hit⟩
      · exact ⟨t, Or.inr ht, hit⟩
  have extension : (∃ p, IsVertex (s :: edges) p ∧ OnExtension (s :: edges) p q) ↔
      OnExtension edges s.lower q ∨ OnExtension edges s.upper q ∨
      ∃ p, IsVertex edges p ∧ OnExtension edges p q ∧
        ¬(s.SpansHeight p.y ∧ StrictlyBetween p.x q.x (s.xAt p.y)) := by
    have lo := onExtension_insert_at_own_endpoint edges s (Or.inl rfl) q
    have hi := onExtension_insert_at_own_endpoint edges s (Or.inr rfl) q
    constructor
    · rintro ⟨p, hv, h⟩
      rcases (isVertex_cons edges s p).mp hv with rfl | rfl | old
      · exact Or.inl (lo.mp h)
      · exact Or.inr (Or.inl (hi.mp h))
      · exact Or.inr (Or.inr ⟨p, old, (onExtension_cons_iff edges s p q).mp h⟩)
    · rintro (h | h | ⟨p, old, h⟩)
      · exact ⟨s.lower, (isVertex_cons edges s _).mpr (Or.inl rfl), lo.mpr h⟩
      · exact ⟨s.upper, (isVertex_cons edges s _).mpr (Or.inr (Or.inl rfl)), hi.mpr h⟩
      · exact ⟨p, (isVertex_cons edges s p).mpr (Or.inr (Or.inr old)),
          (onExtension_cons_iff edges s p q).mpr h⟩
  rw [segment, extension]
  exact or_assoc

end Seidel
