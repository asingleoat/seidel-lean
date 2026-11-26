import Seidel.IEEE.Domain
import Seidel.HoleFinalConformity

namespace Seidel.IEEE.Binary64

open Chazelle.Polygon (Triangle)
open HoleFinal.MeshCheck

/-- The accepted mesh satisfies the closed-domain specification, including
hole boundaries and the required count. Global coverage and conformity
follow from the mesh checks and the supplied ring geometry. -/
theorem triangulatePreparedDomainOrder_correct {rings : PolygonRings} {d : GuardedDomain}
    (valid : rings.model.Valid) (prepared : GuardedDomain.prepare rings = some d)
    (order : List Nat) {ts : List Triangle}
    (ran : triangulatePreparedDomainOrder rings d order = some ts) :
    rings.model.Triangulates ts := by
  obtain ⟨ready, _, _, holeCount⟩ := GuardedDomain.prepare_cycles prepared
  obtain ⟨⟨map, edges⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨table, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨out, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨es, boundary, ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · rename_i checked
    cases ran
    have checks : ts.length + 2 = d.sweep.points.size + 2 * d.holeCount ∧
        incidence es ts = true ∧ positive d.sweep.points ts = true := by
      simpa only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] using checked
    obtain ⟨sizes, pairing, turns⟩ := checks
    have coords : GuardedSweep.original d.sweep.points = rings.model.indexedVertices := by
      rw [ready.points]
      exact (congrArg Chazelle.Polygon.mk rings.model_vertices).symm
    have oriented : Positive rings.model.indexedVertices ts := coords ▸ positive_sound turns
    have wind : Represents rings.model es := by
      intro q
      exact rings.signedBoundary_wind valid boundary q
    obtain ⟨covered, disjoint⟩ := coverage_and_disjoint rings.model valid wind pairing oriented
    have subset (t : Triangle) (ht : t ∈ ts) :
        rings.model.indexedVertices.triSet t ⊆ rings.model.filled :=
      fun p h => covered ▸ ⟨t,ht,h⟩
    have allValid (t : Triangle) (ht : t ∈ ts) : rings.model.indexedVertices.validTriangle t :=
      coords ▸ positive_valid turns ht
    have strong (t : Triangle) (ht : t ∈ ts) : rings.model.indexedVertices.validTriangle t ∧
        0 < Chazelle.det (rings.model.indexedVertices.vtx t.1)
          (rings.model.indexedVertices.vtx t.2.1) (rings.model.indexedVertices.vtx t.2.2) :=
      ⟨allValid t ht, oriented t ht⟩
    have conform := conforming_of_paired valid rings.model.indexedVertices strong subset disjoint
      (fun _ hi => rings.model.vtx_mem_boundary hi)
      (rings.signedBoundary_no_foreign valid boundary) (fun _ h => incidence_edge_pair pairing h)
    have vertices : rings.model.vertices.length = rings.points.size := by
      rw [rings.model_vertices]
      exact GuardedDomain.original_n _
    have holes : rings.model.holes.length = rings.holes.length :=
      List.length_map GuardedSweep.original
    refine ⟨allValid, ?_, covered, disjoint, conform⟩
    rw [vertices, holes]
    simpa only [ready.points, holeCount] using sizes
  · contradiction

theorem triangulateDomainOrder_correct (rings : PolygonRings) (valid : rings.model.Valid)
    (order : List Nat) {ts : List Triangle} (ran : triangulateDomainOrder rings order = some ts) :
    rings.model.Triangulates ts := by
  obtain ⟨d, prepared, run⟩ := Option.bind_eq_some_iff.mp ran
  exact triangulatePreparedDomainOrder_correct valid prepared order run

/-- Every successful shuffle outcome triangulates a valid domain. Invalid
or unresolved inputs may decline under the binary64 contract. -/
theorem triangulateDomain_correct (rings : PolygonRings) (valid : rings.model.Valid)
    {ts : List Triangle}
    (ran : some ts ∈ triangulateDomain rings (fun k => List.finRange (k + 2))) :
    rings.model.Triangulates ts := by
  unfold triangulateDomain at ran
  cases ready : GuardedDomain.prepare rings with
  | none => simp [ready] at ran
  | some d =>
    simp only [ready] at ran
    change some ts ∈ (Shuffle.generate (fun k => List.finRange (k + 2))
      (List.range d.sweep.points.size).toArray).flatMap
      (fun order => [triangulatePreparedDomainOrder rings d order.toList]) at ran
    obtain ⟨order, _, result⟩ := List.mem_flatMap.mp ran
    exact triangulatePreparedDomainOrder_correct valid ready order.toList
      (List.mem_singleton.mp result).symm

end Seidel.IEEE.Binary64
