import Seidel.Polygon

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K]

/-- A crossing of the open horizontal ray to the left of a query. Lower
endpoints are counted and upper endpoints are excluded, so a shared vertex
is handled consistently by its two incident edges. -/
def Segment.CrossesLeftRay (s : Segment K) (q : Point K) : Prop :=
  s.lower.y ≤ q.y ∧ q.y < s.upper.y ∧ s.xAt q.y < q.x

instance (s : Segment K) (q : Point K) : Decidable (s.CrossesLeftRay q) := by
  unfold Segment.CrossesLeftRay
  infer_instance

namespace Polygon

variable (P : Polygon K)

def Boundary (q : Point K) : Prop := ∃ s ∈ P.edges, s.OnSegment q

def rayIntersectionCount (q : Point K) : Nat := (P.edges.filter fun s => decide (s.CrossesLeftRay q)).length

/-- The opposite ray uses the same half-open rule at vertex heights. -/
def rightRayIntersectionCount (q : Point K) : Nat :=
  (P.edges.filter fun s => decide (s.lower.y ≤ q.y ∧ q.y < s.upper.y ∧ q.x < s.xAt q.y)).length

/-- The even-odd interior, using half-open crossings for rays through vertices. -/
def Inside (q : Point K) : Prop := ¬ P.Boundary q ∧ P.rayIntersectionCount q % 2 = 1

/-- The filled polygon includes its entire boundary. -/
def ClosedRegion (q : Point K) : Prop := P.Boundary q ∨ P.Inside q

private theorem crossing_preserved_in_slice {c : Trapezoid K} {s : Segment K}
    (edgeAvoids : ∀ {r}, c.Interior r → ¬ s.OnSegment r) {p q : Point K}
    (pIn : c.Interior p) (qIn : c.Interior q) (level : p.y = q.y) (crosses : s.CrossesLeftRay p) :
    s.CrossesLeftRay q := by
  have ray := crosses.2.2
  refine ⟨by simpa only [← level] using crosses.1, by simpa only [← level] using crosses.2.1, ?_⟩
  rw [← level]
  by_contra! qBefore
  let e := s.pointAt p.y
  have inCell : c.Interior e := by
    refine ⟨pIn.1, pIn.2.1, ?_, ?_⟩
    · cases hl : c.left with
      | none => trivial
      | some t =>
        have left : t.xAt p.y < q.x := by simpa [hl, ← level] using qIn.2.2.1
        exact left.trans_le qBefore
    · cases hr : c.right with
      | none => trivial
      | some t => exact ray.trans (by simpa [hr, e, Segment.pointAt] using pIn.2.2.2)
  exact edgeAvoids inCell ⟨crosses.1, crosses.2.1.le, rfl⟩

/-- Horizontal points in the same live open cell have exactly the same
ray crossings. This also applies at the height of a vertex outside the cell. -/
theorem same_slice_rayIntersectionCount {m : TrapezoidMap K} (realizes : m.Realizes P.edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c) {p q : Point K}
    (pIn : c.Interior p) (qIn : c.Interior q) (level : p.y = q.y) :
    P.rayIntersectionCount p = P.rayIntersectionCount q := by
  unfold rayIntersectionCount
  apply congrArg List.length
  apply List.filter_congr
  intro s member
  have edgeAvoids {r : Point K} (inside : c.Interior r) (hit : s.OnSegment r) : False :=
    realizes.interiorOff live inside (Or.inl ⟨s, member, hit⟩)
  apply decide_eq_decide.mpr
  exact ⟨crossing_preserved_in_slice edgeAvoids pIn qIn level,
    crossing_preserved_in_slice edgeAvoids qIn pIn level.symm⟩

end Polygon
end Seidel
