import Seidel.Geometry

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K]

def Segment.SpansHeight (s : Segment K) (y : K) : Prop :=
  s.lower.y ≤ y ∧ y ≤ s.upper.y

def StrictlyBetween (start stop x : K) : Prop :=
  (start < x ∧ x < stop) ∨ (stop < x ∧ x < start)

omit [Field K] in
theorem StrictlyBetween.before {a b x z : K} (hit : StrictlyBetween a b x)
    (beforeHit : StrictlyBetween a x z) : StrictlyBetween a b z := by
  rcases hit with ⟨ax, xb⟩ | ⟨bx, xa⟩ <;> rcases beforeHit with ⟨az, zx⟩ | ⟨xz, za⟩
  · exact Or.inl ⟨az, zx.trans xb⟩
  · exact (lt_asymm ax (xz.trans za)).elim
  · exact (lt_asymm xa (az.trans zx)).elim
  · exact Or.inr ⟨bx.trans xz, za⟩

/-- Both horizontal rays from `p`, stopped at the first other segment hit in
each direction. The strict interior of the interval from `p` to `q` must be
clear. This includes the stopping points and ignores segments incident to `p`. -/
def OnExtension (edges : List (Segment K)) (p q : Point K) : Prop :=
  q.y = p.y ∧ ¬ ∃ s ∈ edges,
    s.SpansHeight p.y ∧ StrictlyBetween p.x q.x (s.xAt p.y)

/-- The independent geometric boundary of an insertion prefix. -/
def OnMapBoundary (edges : List (Segment K)) (q : Point K) : Prop :=
  (∃ s ∈ edges, s.OnSegment q) ∨
    ∃ s ∈ edges, OnExtension edges s.lower q ∨ OnExtension edges s.upper q

theorem onExtension_congr {edges other : List (Segment K)}
    (h : ∀ s, s ∈ edges ↔ s ∈ other) (p q : Point K) :
    OnExtension edges p q ↔ OnExtension other p q := by
  simp only [OnExtension, h]

theorem onMapBoundary_congr {edges other : List (Segment K)}
    (h : ∀ s, s ∈ edges ↔ s ∈ other) (q : Point K) :
    OnMapBoundary edges q ↔ OnMapBoundary other q := by
  simp only [OnMapBoundary, h, onExtension_congr h]

/-- Insertion shortens an old extension precisely where the new segment lies
strictly between its origin and the candidate point. -/
theorem onExtension_cons_iff (edges : List (Segment K)) (s : Segment K) (p q : Point K) :
    OnExtension (s :: edges) p q ↔ OnExtension edges p q ∧
      ¬ (s.SpansHeight p.y ∧ StrictlyBetween p.x q.x (s.xAt p.y)) := by
  simp only [OnExtension, List.mem_cons]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨⟨hy, fun ⟨t, ht, hblock⟩ => h ⟨t, Or.inr ht, hblock⟩⟩,
      fun hblock => h ⟨s, Or.inl rfl, hblock⟩⟩
  · rintro ⟨⟨hy, hold⟩, hnew⟩
    refine ⟨hy, ?_⟩
    rintro ⟨t, rfl | ht, hblock⟩
    · exact hnew hblock
    · exact hold ⟨t, ht, hblock⟩

/-- The intercept of an old extension with an inserted segment remains on the
extension after insertion. The new segment can block points beyond the intercept. -/
theorem onExtension_at_intercept_iff (edges : List (Segment K)) (s : Segment K)
    (p : Point K) :
    OnExtension (s :: edges) p ⟨s.xAt p.y, p.y⟩ ↔
      OnExtension edges p ⟨s.xAt p.y, p.y⟩ := by
  simp [onExtension_cons_iff, StrictlyBetween]

end Seidel
