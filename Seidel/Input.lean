import Seidel.Slice
import Seidel.Walls

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K]

def IsVertex (edges : List (Segment K)) (p : Point K) : Prop :=
  ∃ s ∈ edges, p = s.lower ∨ p = s.upper

/-- Distinct vertices have distinct sweep heights. Two edges may share a vertex. -/
def DistinctVertexHeights (edges : List (Segment K)) : Prop :=
  ∀ p q, IsVertex edges p → IsVertex edges q → p.y = q.y → p = q

omit [Field K] in
@[simp] theorem isVertex_cons (edges : List (Segment K)) (s : Segment K) (p : Point K) :
    IsVertex (s :: edges) p ↔ p = s.lower ∨ p = s.upper ∨ IsVertex edges p := by
  unfold IsVertex
  simp only [List.mem_cons]
  constructor
  · rintro ⟨t, rfl | ht, hp⟩
    · exact hp.imp id Or.inl
    · exact Or.inr (Or.inr ⟨t, ht, hp⟩)
  · rintro (hp | hp | ⟨t, ht, hp⟩)
    · exact ⟨s, Or.inl rfl, Or.inl hp⟩
    · exact ⟨s, Or.inl rfl, Or.inr hp⟩
    · exact ⟨t, Or.inr ht, hp⟩

theorem NonCrossingPrefix.mono {edges other : List (Segment K)}
    (h : NonCrossingPrefix edges) (included : ∀ s ∈ other, s ∈ edges) :
    NonCrossingPrefix other := by
  intro s hs t ht hne
  exact h s (included s hs) t (included t ht) hne

omit [Field K] in
theorem DistinctVertexHeights.mono {edges other : List (Segment K)}
    (h : DistinctVertexHeights edges) (included : ∀ s ∈ other, s ∈ edges) :
    DistinctVertexHeights other := by
  rintro p q ⟨s, hs, ep⟩ ⟨t, ht, eq⟩ level
  exact h p q ⟨s, included s hs, ep⟩ ⟨t, included t ht, eq⟩ level

variable [IsStrictOrderedRing K]

theorem Segment.onSegment_at_endpoint (s : Segment K) {p : Point K}
    (h : p = s.lower ∨ p = s.upper) : s.OnSegment p := by
  rcases h with rfl | rfl <;> simp [Segment.OnSegment, s.lower_lt_upper.le]

/-- A known vertex on an input segment must be one of its endpoints. -/
theorem vertex_on_segment_is_endpoint {edges : List (Segment K)} (noncrossing : NonCrossingPrefix edges)
    {s : Segment K} (mem : s ∈ edges) {p : Point K} (vertex : IsVertex edges p) (on : s.OnSegment p) :
    p = s.lower ∨ p = s.upper := by
  obtain ⟨t, ht, endpoint⟩ := vertex
  by_cases same : s = t
  · exact same.symm ▸ endpoint
  · exact (noncrossing s mem t ht same p on (t.onSegment_at_endpoint endpoint)).1

/-- A fresh endpoint in an admissible insertion lies in the complement of the
old segments and clipped walls. Shared endpoints are handled directionally. -/
theorem fresh_endpoint_offBoundary {edges : List (Segment K)} {s : Segment K} {p : Point K}
    (hCross : NonCrossingPrefix (s :: edges)) (hHeights : DistinctVertexHeights (s :: edges))
    (hp : p = s.lower ∨ p = s.upper) (fresh : ¬ IsVertex edges p) :
    ¬ OnMapBoundary edges p := by
  have pin : IsVertex (s :: edges) p := ⟨s, by simp, hp⟩
  rintro (⟨t, ht, htp⟩ | ⟨t, ht, hw⟩)
  · have distinct : s ≠ t := by
      intro he
      subst t
      exact fresh ⟨s, ht, hp⟩
    have meet := hCross s (by simp) t (by simp [ht]) distinct p (s.onSegment_at_endpoint hp) htp
    exact fresh ⟨t, ht, meet.2⟩
  · have noWall (v : Point K) (hv : v = t.lower ∨ v = t.upper) (hit : OnExtension edges v p) : False := by
      have vin : IsVertex (s :: edges) v := ⟨t, by simp [ht], hv⟩
      have eq := hHeights p v pin vin hit.1
      subst p
      exact fresh ⟨t, ht, hv⟩
    exact hw.elim (noWall _ (Or.inl rfl)) (noWall _ (Or.inr rfl))

end Seidel
