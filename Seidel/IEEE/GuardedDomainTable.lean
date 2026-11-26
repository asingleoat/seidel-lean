import Seidel.IEEE.GuardedDomainMap
import Seidel.PolygonDomainCells

namespace Seidel.IEEE.Binary64.GuardedDomain

open Chazelle.Final (TrapRec TrapTable)

/-- Every successfully classified bounded cell has a record exactly when
its interior belongs to the closed domain, including along a hole support. -/
theorem record_bounded {rings : PolygonRings} {d : GuardedDomain}
    (prepared : prepare rings = some d) (valid : rings.model.Valid)
    (ready : d.sweep.Valid rings.points) (t : GuardedMap.SuccessorSpec ready.polygon d.successor)
    {c : ready.polygon.CellIndices} {b u l r : ready.polygon.Index}
    (bottom : c.bottom = some b) (top : c.top = some u)
    (left : c.left = some l) (right : c.right = some r)
    {edges : List (Segment ℝ)} {V : Point ℝ → Prop}
    (bounds : (c.geometryWith t.segment).BoundsFrom edges V)
    (off : ∀ p ∈ Barish.cellSet (c.geometryWith t.segment),
      p ∉ (rings.model.shear (Interval.modelValue d.sweep.shear)).boundary)
    {row : Option TrapRec} (checked : d.record (GuardedMap.tags c) = some row)
    {p : Chazelle.Point} (inside : p ∈ Barish.cellSet (c.geometryWith t.segment)) :
    row = (some ⟨l.val,r.val,u.val,b.val⟩) ↔
      p ∈ (rings.model.shear (Interval.modelValue d.sweep.shear)).filled := by
  obtain ⟨flag, polygon, i, known, bound, start, finish, trueSide⟩ :=
    prepare_sheared_side prepared valid ready t l
  have nonhor : Chazelle.Visibility.NonHoriz polygon i := by
    unfold Chazelle.Visibility.NonHoriz
    rw [start, finish]
    intro eq
    exact t.next_ne l (ready.polygon.heights eq.symm)
  have support : t.segment l = Segment.between (Barish.ofPoint (polygon.vtx i))
      (Barish.ofPoint (polygon.vtx ((i+1)%polygon.n))) nonhor := by
    simp only [start, finish, GuardedMap.SuccessorSpec.segment]
    rfl
  have rule := PolygonDomain.cell_selected ((PolygonDomain.shear_valid_iff _ _).mpr valid)
    bound nonhor
    (c := c.geometryWith t.segment) (b := ready.polygon.vertex b) (t := ready.polygon.vertex u)
    (r := t.segment r) (by simp [Polygon.CellIndices.geometryWith, bottom])
    (by simp [Polygon.CellIndices.geometryWith, top])
    (by simp [Polygon.CellIndices.geometryWith, left, support])
    (by simp [Polygon.CellIndices.geometryWith, right]) bounds off inside (if flag then 1 else -1)
    trueSide
  rw [start, finish] at rule
  simp only [record, GuardedMap.tags, bottom, top, left, right, Option.map_some,
    t.read, known, bind, Option.bind] at checked
  cases tested : GuardedMap.heightLess d.sweep.points l.val (t.next l).val with
  | none => simp [tested] at checked
  | some up =>
    have rising := GuardedMap.height_geometry ready (ready.points ▸ tested)
    rw [GuardedMap.vertex_index, GuardedMap.vertex_index] at rising
    have notFlat : (ready.polygon.vertex (t.next l)).y ≠ (ready.polygon.vertex l).y :=
      fun eq => t.next_ne l (ready.polygon.heights eq)
    rw [rule]
    change row = some ⟨l.val, r.val, u.val, b.val⟩ ↔
      (if flag then (1 : ℝ) else -1) *
        ((ready.polygon.vertex (t.next l)).y - (ready.polygon.vertex l).y) < 0
    cases flag <;> cases up <;> simp [tested] at checked rising ⊢
    all_goals
      subst row
      simp [rising] <;> try linarith
    exact lt_of_le_of_ne rising notFlat

end Seidel.IEEE.Binary64.GuardedDomain
