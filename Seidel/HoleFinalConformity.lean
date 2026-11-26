import Seidel.HoleFinalMesh
import Seidel.PolygonDomainCoverage
import Chazelle.Geometry.Conformity
import Chazelle.Hardening.Combinatorics.TriLocal

namespace Seidel.HoleFinal.MeshCheck

open Set Chazelle.Geometry
open Chazelle.Polygon (Triangle)

private theorem triangle_cycle {P : Chazelle.Polygon} {t : Triangle} {a b : Nat}
    (pos : 0 < Chazelle.det (P.vtx t.1) (P.vtx t.2.1) (P.vtx t.2.2))
    (edge : (a,b) ∈ triEdges t) :
    ∃ c : Nat, 0 < Chazelle.det (P.vtx a) (P.vtx b) (P.vtx c) ∧
      P.triSet t = convexHull ℝ ({P.vtx a,P.vtx b,P.vtx c} : Set Chazelle.Point) ∧
      P.triVertices t = ({P.vtx a,P.vtx b,P.vtx c} : Set Chazelle.Point) := by
  rcases t with ⟨i,j,k⟩
  simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at edge
  rcases edge with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · subst a b
    exact ⟨k,pos,rfl,rfl⟩
  · subst a b
    have eq : ({P.vtx i, P.vtx j, P.vtx k} : Set Chazelle.Point) = {P.vtx j,P.vtx k,P.vtx i} := by
      ext; simp; tauto
    exact ⟨i, by rwa [det_cyclic], congrArg (convexHull ℝ) eq, eq⟩
  · subst a b
    have eq : ({P.vtx i, P.vtx j, P.vtx k} : Set Chazelle.Point) = {P.vtx k,P.vtx i,P.vtx j} := by
      ext; simp; tauto
    exact ⟨j, by rwa [det_cyclic_right], congrArg (convexHull ℝ) eq, eq⟩

/-- Oppositely oriented incidence across an interior triangle side fills an
open neighborhood of that side. Since every input vertex is on the domain
boundary, none can lie strictly inside a shared side. Boundary sides inherit
the corresponding no-extra-vertex property from the input rings. -/
theorem conforming_of_paired {domain : PolygonDomain} (valid : domain.Valid)
    {ts : List Triangle} {es : List (Nat × Nat)}
    (letP : Chazelle.Polygon)
    (positive : ∀ t ∈ ts, letP.validTriangle t ∧
      0 < Chazelle.det (letP.vtx t.1) (letP.vtx t.2.1) (letP.vtx t.2.2))
    (inside : ∀ t ∈ ts, letP.triSet t ⊆ domain.filled)
    (disjoint : ts.Pairwise fun a b => Disjoint (interior (letP.triSet a)) (interior (letP.triSet b)))
    (inputBoundary : ∀ i < letP.n, letP.vtx i ∈ domain.boundary)
    (boundarySide : ∀ a b, (a,b) ∈ es → ∀ i < letP.n,
      letP.vtx i ∈ Chazelle.segment (letP.vtx a) (letP.vtx b) →
      letP.vtx i = letP.vtx a ∨ letP.vtx i = letP.vtx b)
    (paired : ∀ e ∈ ts.flatMap triEdges, e ∈ es ∨ e.swap ∈ ts.flatMap triEdges) :
    ts.Pairwise fun a b => letP.triSet a ∩ letP.triSet b =
      convexHull ℝ (letP.triVertices a ∩ letP.triVertices b) := by
  let P := letP
  have side {t : Triangle} (ht : t ∈ ts) {a b i : Nat} (hi : i < P.n)
      (edge : (a,b) ∈ triEdges t) (hit : P.vtx i ∈ Chazelle.segment (P.vtx a) (P.vtx b)) :
      P.vtx i ∈ P.triVertices t := by
    obtain ⟨c,ccw,setT,verts⟩ := triangle_cycle (positive t ht).2 edge
    rw [verts]
    by_cases eqA : P.vtx i = P.vtx a
    · exact Or.inl eqA
    by_cases eqB : P.vtx i = P.vtx b
    · exact Or.inr (Or.inl eqB)
    exfalso
    rcases paired (a,b) (List.mem_flatMap.mpr ⟨t, ht, edge⟩) with external | internal
    · exact (boundarySide a b external i hi hit).elim eqA eqB
    · obtain ⟨u, hu, reverse⟩ := List.mem_flatMap.mp internal
      obtain ⟨e,other,setU,_⟩ := triangle_cycle (positive u hu).2 reverse
      rw [det_swap12] at other
      have cw : Chazelle.det (P.vtx a) (P.vtx b) (P.vtx e) < 0 := by linarith
      obtain ⟨s,hs₀,hs₁,location⟩ := mem_segment_iff_lerp.mp hit
      have strict₀ : 0 < s := by
        obtain eq | lt := hs₀.eq_or_lt
        · exact (eqA (by simpa [← eq] using location)).elim
        · exact lt
      have strict₁ : s < 1 := by
        obtain eq | lt := hs₁.eq_or_lt
        · exact (eqB (by simpa [eq] using location)).elim
        · exact lt
      have neighbor := Chazelle.Hardening.Combinatorics.lerp_mem_interior_union
        ccw.ne' cw.ne (mul_neg_of_pos_of_neg ccw cw) strict₀ strict₁
      rw [← location] at neighbor
      have swap : ({P.vtx a,P.vtx b,P.vtx e} : Set Chazelle.Point) = {P.vtx b,P.vtx a,P.vtx e} := by
        ext; simp; tauto
      rw [← setT, swap, ← setU] at neighbor
      exact PolygonDomain.boundary_not_mem_interior valid (inputBoundary i hi)
        (interior_mono (union_subset (inside _ ht) (inside _ hu)) neighbor)
  have noForeign {t : Triangle} (ht : t ∈ ts) {i : Nat} (hi : i < P.n)
      (hit : P.vtx i ∈ P.triSet t) : P.vtx i ∈ P.triVertices t := by
    have out : P.vtx i ∉ interior (P.triSet t) := fun inT =>
      PolygonDomain.boundary_not_mem_interior valid (inputBoundary i hi)
        (interior_mono (inside _ ht) inT)
    rcases mem_edge_of_not_mem_interior (positive t ht).1.2.2.2 hit out with h | h | h
    · exact side ht hi (by simp [triEdges]) h
    · exact side ht hi (by simp [triEdges]) h
    · rw [Chazelle.Geometry.segment_comm] at h
      exact side ht hi (by simp [triEdges]) h
  apply disjoint.imp_of_mem
  intro a b ha hb separate
  have foreign (t u : Triangle) (ht : t ∈ ts) (hu : u ∈ ts) {q : Chazelle.Point}
      (vertex : q ∈ P.triVertices t) (hit : q ∈ P.triSet u) : q ∈ P.triVertices u := by
    have bound := (positive t ht).1
    simp only [Chazelle.Polygon.triVertices, mem_insert_iff, mem_singleton_iff] at vertex
    rcases vertex with rfl | rfl | rfl
    · exact noForeign hu bound.1 hit
    · exact noForeign hu bound.2.1 hit
    · exact noForeign hu bound.2.2.1 hit
  exact conforming_of_disjoint_interiors (positive a ha).1.2.2.2 (positive b hb).1.2.2.2 separate
    (fun _ h hit => foreign b a hb ha h hit) (fun _ h hit => foreign a b ha hb h hit)

end Seidel.HoleFinal.MeshCheck
