import Seidel.BarishBridge
import Seidel.ShearTransport
import Mathlib.Topology.Sets.Closeds

namespace Seidel

open Set
open Chazelle.Polygon (Triangle)

/-- One exterior boundary with zero or more interior boundary rings. Vertex
IDs run through the outer ring first, then through each hole in input order. -/
structure PolygonDomain where
  outer : Chazelle.Polygon
  holes : List Chazelle.Polygon

namespace PolygonDomain

def vertices (d : PolygonDomain) : List Chazelle.Point :=
  d.outer.vertices ++ d.holes.flatMap Chazelle.Polygon.vertices

/-- Each hole is strictly inside the outer polygon. Distinct closed holes
are disjoint, so their boundaries neither cross nor touch. -/
def Valid (d : PolygonDomain) : Prop :=
  d.outer.Simple ∧
  (∀ h ∈ d.holes, h.Simple ∧ h.filled ⊆ interior d.outer.filled) ∧
  d.holes.Pairwise (fun h k => Disjoint h.filled k.filled)

/-- The outer boundary and all hole boundaries belong to the closed domain. -/
def filled (d : PolygonDomain) : Set Chazelle.Point :=
  d.outer.filled \ {p | ∃ h ∈ d.holes, p ∈ interior h.filled}

/-- The polygon value is used only for indexed point and triangle geometry. -/
def indexedVertices (d : PolygonDomain) : Chazelle.Polygon := ⟨d.vertices⟩

def Triangulates (d : PolygonDomain) (ts : List Triangle) : Prop :=
  let p := d.indexedVertices
  (∀ t ∈ ts, p.validTriangle t) ∧
  ts.length + 2 = d.vertices.length + 2 * d.holes.length ∧
  {q | ∃ t ∈ ts, q ∈ p.triSet t} = d.filled ∧
  ts.Pairwise (fun a b => Disjoint (interior (p.triSet a)) (interior (p.triSet b))) ∧
  ts.Pairwise (fun a b =>
    p.triSet a ∩ p.triSet b = convexHull ℝ (p.triVertices a ∩ p.triVertices b))

@[simp] theorem filled_no_holes (outer : Chazelle.Polygon) :
    (PolygonDomain.mk outer []).filled = outer.filled := by simp [filled]

@[simp] theorem triangulates_no_holes (outer : Chazelle.Polygon) (ts : List Triangle) :
    (PolygonDomain.mk outer []).Triangulates ts ↔ outer.Triangulates ts := by
  cases outer
  simp [Triangulates, indexedVertices, vertices, Chazelle.Polygon.Triangulates, Chazelle.Polygon.n]

open Chazelle.Core

noncomputable def shear (ε : ℝ) (d : PolygonDomain) : PolygonDomain :=
  ⟨Chazelle.Core.shear ε d.outer, d.holes.map (Chazelle.Core.shear ε)⟩

@[simp] theorem shear_vertices (ε : ℝ) (d : PolygonDomain) :
    (d.shear ε).vertices = d.vertices.map (shearPt ε) := by
  unfold shear vertices
  rw [List.map_append, List.flatMap_map]
  congr 1
  induction d.holes with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.flatMap_cons, List.map_append, ← ih]
    rfl

@[simp] theorem shear_indexedVertices (ε : ℝ) (d : PolygonDomain) :
    (d.shear ε).indexedVertices = Chazelle.Core.shear ε d.indexedVertices := by
  exact congrArg Chazelle.Polygon.mk (shear_vertices ε d)

theorem shear_filled (ε : ℝ) (d : PolygonDomain) :
    (d.shear ε).filled = shearPt ε '' d.filled := by
  ext p
  obtain ⟨q, rfl⟩ := shearPt_surjective ε p
  simp only [shear, filled, Chazelle.Core.shear_filled, mem_sdiff, mem_ofPred_eq,
    (shearPt_injective ε).mem_set_image]
  constructor
  · rintro ⟨outer, absent⟩
    refine ⟨outer, ?_⟩
    rintro ⟨h, hm, inside⟩
    apply absent
    exact ⟨Chazelle.Core.shear ε h, List.mem_map_of_mem hm,
      by simpa only [Chazelle.Core.shear_filled, interior_image_shearPt,
        (shearPt_injective ε).mem_set_image] using inside⟩
  · rintro ⟨outer, absent⟩
    refine ⟨outer, ?_⟩
    rintro ⟨_, hm, inside⟩
    obtain ⟨h, present, rfl⟩ := List.mem_map.mp hm
    apply absent
    exact ⟨h, present, by simpa only [Chazelle.Core.shear_filled, interior_image_shearPt,
      (shearPt_injective ε).mem_set_image] using inside⟩

theorem shear_valid_iff (ε : ℝ) (d : PolygonDomain) :
    (d.shear ε).Valid ↔ d.Valid := by
  unfold shear Valid
  simp only [Barish.shearPolygon_simple_iff, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, List.pairwise_map, Chazelle.Core.shear_filled,
    interior_image_shearPt, image_subset_image_iff (shearPt_injective ε),
    disjoint_image_iff (shearPt_injective ε)]

/-- The closed coverage and conformity guarantees transport to the original
vertex IDs, including the boundaries of all holes. -/
theorem shear_triangulates_iff (ε : ℝ) (d : PolygonDomain) (ts : List Triangle) :
    (d.shear ε).Triangulates ts ↔ d.Triangulates ts := by
  unfold Triangulates
  dsimp only
  rw [shear_indexedVertices, shear_union_triSet, shear_filled, image_shearPt_inj, shear_vertices]
  simp only [shear_validTriangle_iff, List.length_map, shear,
    shear_triSet, interior_image_shearPt, disjoint_image_iff (shearPt_injective ε),
    shear_triVertices, ← image_inter (shearPt_injective ε), convexHull_image_shearPt,
    image_shearPt_inj]

end PolygonDomain
end Seidel
