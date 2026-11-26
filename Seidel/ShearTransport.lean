import Chazelle.Core.ShearInv

namespace Seidel.Barish

/-- The shear used to realize the lexicographic sweep on a finite input. -/
noncomputable abbrev shearPoint := Chazelle.Core.shearPt

/-- Apply the shear to the boundary vertices in their original index order. -/
noncomputable abbrev shearPolygon := Chazelle.Core.shear

@[simp] theorem shearPolygon_n (ε : ℝ) (P : Chazelle.Polygon) :
    (shearPolygon ε P).n = P.n :=
  Chazelle.Core.shear_n ε P

@[simp] theorem shearPolygon_vtx (ε : ℝ) (P : Chazelle.Polygon) (i : ℕ) :
    (shearPolygon ε P).vtx i = shearPoint ε (P.vtx i) :=
  Chazelle.Core.shear_vtx ε P i

theorem shearPolygon_simple_iff (ε : ℝ) (P : Chazelle.Polygon) :
    (shearPolygon ε P).Simple ↔ P.Simple := by
  refine ⟨fun simple => ?_, Chazelle.Core.shear_simple⟩
  simpa only [Chazelle.Core.shear_shear] using Chazelle.Core.shear_simple (ε := -ε) simple

/-- The same index triples cover the closed input polygon and meet conformingly
before and after a shear, including at horizontal edges and straight angles. -/
theorem shearPolygon_triangulates_iff (ε : ℝ) (P : Chazelle.Polygon)
    (triangles : List Chazelle.Polygon.Triangle) :
    (shearPolygon ε P).Triangulates triangles ↔ P.Triangulates triangles :=
  Chazelle.Core.shear_triangulates_iff ε P triangles

end Seidel.Barish
