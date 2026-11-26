import Seidel.IEEE.GuardedDomainRef
import Seidel.PolygonDomainSides
import Chazelle.Ears.Exists

namespace Seidel.IEEE.Binary64.GuardedDomain

open Chazelle.Core (shearPt shear)
open private next_mod from Seidel.IEEE.GuardedDomainRef

/-- A shear preserves the winding of every simple ring. An ear's diagonal
and filled side transport under the shear and its corner determinant is unchanged. -/
theorem orient_shear (ε : ℝ) (P : Chazelle.Polygon) (ok : P.Simple) :
    Chazelle.Mountain.orient (shear ε P) = Chazelle.Mountain.orient P := by
  let Q := shear ε P
  have simple : Q.Simple := Chazelle.Core.shear_simple ok
  have signed {v : ℝ} (before : 0 < Chazelle.Mountain.orient P * v)
      (after : 0 < Chazelle.Mountain.orient Q * v) :
      Chazelle.Mountain.orient Q = Chazelle.Mountain.orient P := by
    rcases Chazelle.Mountain.orient_eq P with h | h <;>
      rcases Chazelle.Mountain.orient_eq Q with h' | h' <;> simp_all
    all_goals linarith
  by_cases three : P.n = 3
  · apply signed (Chazelle.Mountain.orient_det_pos_of_three ok three)
    simpa only [Q, Chazelle.Core.shear_vtx, Chazelle.Core.det_shearPt] using
      Chazelle.Mountain.orient_det_pos_of_three simple (by simpa [Q] using three)
  · have four : 4 ≤ P.n := by have h := ok.1; omega
    obtain ⟨i, fit, ear⟩ := Chazelle.Ears.exists_ear P ok four
    have carried : Chazelle.Ears.IsEar Q i := by
      obtain ⟨⟨h₁, h₂, away⟩, filled⟩ := ear
      simp only [Q, Chazelle.Ears.IsEar, Chazelle.Existence.IsDiagonal, Chazelle.Jordan.prevIdx,
        Chazelle.Core.shear_n, Chazelle.Core.shear_vtx, Chazelle.Core.shear_boundary,
        Chazelle.Core.shear_filled, ← Chazelle.Core.image_shearPt_segment]
      refine ⟨⟨h₁, h₂, ?_⟩, Set.image_mono filled⟩
      rintro _ ⟨p, hp, rfl⟩ a b hit
      exact away p hp (fun eq => a (congrArg (shearPt ε) eq)) (fun eq => b (congrArg (shearPt ε) eq))
        ((Chazelle.Core.shearPt_injective ε).mem_set_image.mp hit)
    apply signed (Chazelle.Mountain.orient_det_pos_of_isEar ok fit ear)
    simpa only [Q, Chazelle.Jordan.prevIdx, Chazelle.Core.shear_n, Chazelle.Core.shear_vtx,
      Chazelle.Core.det_shearPt] using Chazelle.Mountain.orient_det_pos_of_isEar simple (by simpa [Q]) carried

private theorem ring_endpoints {r : PolygonRings} {d : GuardedDomain}
    (ready : d.sweep.Valid r.points) (t : GuardedMap.SuccessorSpec ready.polygon d.successor)
    (i : ready.polygon.Index) {a b : Point Float} (source : r.points[i.val]? = some a)
    (target : r.points[(t.next i).val]? = some b) {p : Array (Point Float)} {outer left}
    (h : RingEdge p outer a b left) :
    let ε := Interval.modelValue d.sweep.shear
    ∃ k, k < (shear ε (GuardedSweep.original p)).n ∧
      (shear ε (GuardedSweep.original p)).vtx k = Barish.point (ready.polygon.vertex i) ∧
      (shear ε (GuardedSweep.original p)).vtx ((k + 1) % (shear ε (GuardedSweep.original p)).n) =
        Barish.point (ready.polygon.vertex (t.next i)) := by
  let ε := Interval.modelValue d.sweep.shear
  have vertex (v : ready.polygon.Index) {c : Point Float} (read : r.points[v.val]? = some c) :
      shearPt ε (Barish.point (Box.coords Interval.modelValue c)) = Barish.point (ready.polygon.vertex v) := by
    rw [ready.polygon_vertex, ready.coord read]
    rfl
  obtain ⟨k, lo, hi⟩ := h.edge
  have bound := (Array.getElem?_eq_some_iff.mp lo).1
  exact ⟨k, by simpa using bound, by simpa only [Chazelle.Core.shear_vtx, original_vtx lo] using vertex i source,
    by simpa only [Chazelle.Core.shear_n, original_n, ← next_mod p bound, Chazelle.Core.shear_vtx, original_vtx hi]
      using vertex (t.next i) target⟩

/-- Both sweep endpoints of a global ID are consecutive vertices of the
same boundary ring. Their direction is the direction of the input ring. -/
theorem prepare_sheared_edge {r : PolygonRings} {d : GuardedDomain}
    (run : prepare r = some d) (ready : d.sweep.Valid r.points)
    (t : GuardedMap.SuccessorSpec ready.polygon d.successor) (i : ready.polygon.Index) :
    let domain := r.model.shear (Interval.modelValue d.sweep.shear)
    ∃ (ring : Chazelle.Polygon) (k : Nat), (ring = domain.outer ∨ ring ∈ domain.holes) ∧
      k < ring.n ∧ ring.vtx k = Barish.point (ready.polygon.vertex i) ∧
        ring.vtx ((k + 1) % ring.n) = Barish.point (ready.polygon.vertex (t.next i)) := by
  obtain ⟨j, a, b, left, suc, _, source, target, member⟩ :=
    prepare_edge run (i := i.val) (by simpa using i.isLt)
  have eq := Option.some.inj (suc.symm.trans (t.read i))
  rw [eq] at target
  let ε := Interval.modelValue d.sweep.shear
  rcases member with outside | ⟨p, hp, hole⟩
  · obtain ⟨k, result⟩ := ring_endpoints ready t i source target outside
    exact ⟨_, k, Or.inl rfl, result⟩
  · obtain ⟨k, result⟩ := ring_endpoints ready t i source target hole
    exact ⟨_, k, Or.inr (List.mem_map_of_mem (f := shear ε) (List.mem_map_of_mem (f := GuardedSweep.original) hp)), result⟩

/-- The Boolean interior-side flag selects the winding of the outer ring or
the opposite winding of a hole, expressed in the sweep coordinates. -/
theorem prepare_sheared_side {r : PolygonRings} {d : GuardedDomain}
    (run : prepare r = some d) (valid : r.model.Valid) (ready : d.sweep.Valid r.points)
    (t : GuardedMap.SuccessorSpec ready.polygon d.successor) (i : ready.polygon.Index) :
    let dom := r.model.shear (Interval.modelValue d.sweep.shear)
    ∃ (left : Bool) (ring : Chazelle.Polygon) (k : Nat),
      d.interiorLeft[i.val]? = some left ∧ k < ring.n ∧
      ring.vtx k = Barish.point (ready.polygon.vertex i) ∧
      ring.vtx ((k+1) % ring.n) = Barish.point (ready.polygon.vertex (t.next i)) ∧
      ((ring = dom.outer ∧ (if left then 1 else -1 : ℝ) = Chazelle.Mountain.orient ring) ∨
        (ring ∈ dom.holes ∧ (if left then 1 else -1 : ℝ) = -Chazelle.Mountain.orient ring)) := by
  obtain ⟨j, a, b, left, suc, read, source, target, member⟩ :=
    prepare_edge run (i := i.val) (by simpa using i.isLt)
  rw [Option.some.inj (suc.symm.trans (t.read i))] at target
  let ε := Interval.modelValue d.sweep.shear
  rcases member with outside | ⟨p, hp, hole⟩
  · obtain ⟨k, fit, v, w⟩ := ring_endpoints ready t i source target outside
    obtain ⟨sign, result, eq⟩ := outside.side
    refine ⟨left, _, k, read, fit, v, w, Or.inl ⟨rfl, ?_⟩⟩
    have simple : (GuardedSweep.original r.outer).Simple := valid.1
    rw [orient_shear _ _ simple, winding_sound simple result, eq]
    cases sign <;> norm_num
  · obtain ⟨k, fit, v, w⟩ := ring_endpoints ready t i source target hole
    obtain ⟨sign, result, eq⟩ := hole.side
    have hm : GuardedSweep.original p ∈ r.model.holes := List.mem_map_of_mem hp
    have simple := (valid.2.1 _ hm).1
    refine ⟨left, _, k, read, fit, v, w, Or.inr ⟨List.mem_map_of_mem (f := shear ε) hm, ?_⟩⟩
    rw [orient_shear _ _ simple, winding_sound simple result, eq]
    cases sign <;> norm_num

theorem onSegment_ring {p : Polygon ℝ} {successor} (t : GuardedMap.SuccessorSpec p successor)
    (k : p.Index) {ring : Chazelle.Polygon} {idx : Nat}
    (v0 : ring.vtx idx = Barish.point (p.vertex k))
    (v1 : ring.vtx ((idx + 1) % ring.n) = Barish.point (p.vertex (t.next k))) {q : Point ℝ} :
    (t.segment k).OnSegment q ↔ Barish.point q ∈ ring.edge idx := by
  rw [Chazelle.Polygon.edge, v0, v1, Barish.onSegment_iff]
  simp only [GuardedMap.SuccessorSpec.segment, Segment.between]
  split
  · rfl
  · rw [Chazelle.Geometry.segment_comm]

/-- Distinct compiled supports meet only at common endpoints. This includes
pairs on different holes and pairs on an outer and an inner boundary. -/
theorem prepare_noncrossing {r : PolygonRings} {d : GuardedDomain}
    (run : prepare r = some d) (valid : r.model.Valid) (ready : d.sweep.Valid r.points)
    (t : GuardedMap.SuccessorSpec ready.polygon d.successor) :
    ∀ i j, i ≠ j → (t.segment i).NonCrossing (t.segment j) := by
  intro i j ne q onI onJ
  let dom := r.model.shear (Interval.modelValue d.sweep.shear)
  have ok : dom.Valid := (PolygonDomain.shear_valid_iff _ _).mpr valid
  obtain ⟨a, ia, ma, ha, a0, a1⟩ := prepare_sheared_edge run ready t i
  obtain ⟨b, ib, mb, hb, b0, b1⟩ := prepare_sheared_edge run ready t j
  have hitA := (onSegment_ring t i a0 a1).mp onI
  have hitB := (onSegment_ring t j b0 b1).mp onJ
  by_cases same : a = b
  · subst b
    have se : ia ≠ ib := by
      intro eq
      rw [eq, b0] at a0
      exact ne (ready.polygon.heights (congrArg Point.y (Barish.point_injective a0.symm)))
    have simple : a.Simple := ma.elim (fun eq => eq ▸ ok.1) (fun hm => (ok.2.1 _ hm).1)
    have common : Barish.point q ∈ a.commonEndpoints ia ib := by
      rw [← simple.2.2 ia ib ha hb se]
      exact ⟨hitA, hitB⟩
    rw [t.segment_endpoints, t.segment_endpoints]
    simpa only [Chazelle.Polygon.commonEndpoints, Set.mem_ofPred_eq, a0, a1, b0, b1,
      Barish.point_injective.eq_iff] using common
  · exact (PolygonDomain.separated_boundaries ok ma mb same ⟨ia, ha, hitA⟩ ⟨ib, hb, hitB⟩).elim

/-- Every local boundary edge has a global support ID, including the closing
edge of each ring. -/
theorem lookup_sheared_edge {r : PolygonRings} {d : GuardedDomain}
    (run : prepare r = some d) (valid : r.model.Valid) (ready : d.sweep.Valid r.points)
    (t : GuardedMap.SuccessorSpec ready.polygon d.successor) (ring : Chazelle.Polygon) {k : Nat}
    (fit : k < ring.n)
    (member : let dom := r.model.shear (Interval.modelValue d.sweep.shear)
      ring = dom.outer ∨ ring ∈ dom.holes) :
    ∃ i : ready.polygon.Index, ring.vtx k = Barish.point (ready.polygon.vertex i) ∧
      ring.vtx ((k + 1) % ring.n) = Barish.point (ready.polygon.vertex (t.next i)) := by
  let dom := r.model.shear (Interval.modelValue d.sweep.shear)
  have xs : dom.vertices = (Barish.polygon ready.polygon).vertices := by
    rw [ready.interpretedSweep, PolygonDomain.shear_vertices, PolygonRings.model_vertices]
    rfl
  have atK : ring.vtx k ∈ ring.vertices := by
    simp only [Chazelle.Polygon.vtx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem fit, Option.getD_some]
    exact List.getElem_mem fit
  have global : ring.vtx k ∈ dom.vertices := by
    rcases member with eq | hm
    · rw [eq] at atK ⊢
      exact List.mem_append_left _ atK
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hm, atK⟩)
  rw [xs] at global
  obtain ⟨i, first⟩ := List.mem_ofFn.mp global
  obtain ⟨other, idx, memOther, hidx, otherFirst, otherLast⟩ := prepare_sheared_edge run ready t i
  have pointEq : other.vtx idx = ring.vtx k := otherFirst.trans first
  have ok : dom.Valid := (PolygonDomain.shear_valid_iff _ _).mpr valid
  have border (a : Chazelle.Polygon) {n : Nat} (h : n < a.n) : a.vtx n ∈ a.boundary :=
    ⟨n, h, Chazelle.Geometry.left_mem_segment _ _⟩
  have same : other = ring := by
    by_contra diff
    exact PolygonDomain.separated_boundaries ok memOther member diff (q := ring.vtx k)
      (pointEq ▸ border other hidx) (border ring fit)
  subst other
  have simple : ring.Simple := member.elim (fun eq => eq ▸ ok.1) (fun hm => (ok.2.1 _ hm).1)
  have sameIdx := simple.2.1 idx k hidx fit pointEq
  exact ⟨i, first.symm, sameIdx ▸ otherLast⟩

/-- Under validity, the complete set of compiled support segments is exactly
the boundary of the sheared domain. -/
theorem on_boundary_iff {r : PolygonRings} {d : GuardedDomain}
    (run : prepare r = some d) (valid : r.model.Valid) (ready : d.sweep.Valid r.points)
    (t : GuardedMap.SuccessorSpec ready.polygon d.successor) (q : Point ℝ) :
    (∃ i, (t.segment i).OnSegment q) ↔
      Barish.point q ∈ (r.model.shear (Interval.modelValue d.sweep.shear)).boundary := by
  let dom := r.model.shear (Interval.modelValue d.sweep.shear)
  constructor
  · rintro ⟨i, on⟩
    obtain ⟨ring, k, hm, fit, a, b⟩ := prepare_sheared_edge run ready t i
    have hit : Barish.point q ∈ ring.boundary := ⟨k, fit, (onSegment_ring t i a b).mp on⟩
    rcases hm with eq | mem
    · exact Or.inl (eq ▸ hit)
    · exact Or.inr ⟨ring, mem, hit⟩
  · intro on
    have choose (ring : Chazelle.Polygon) (member : ring = dom.outer ∨ ring ∈ dom.holes)
        (hit : Barish.point q ∈ ring.boundary) : ∃ i, (t.segment i).OnSegment q := by
      obtain ⟨k, fit, h⟩ := hit
      obtain ⟨i, a, b⟩ := lookup_sheared_edge run valid ready t ring fit member
      exact ⟨i, (onSegment_ring t i a b).mpr h⟩
    rcases on with outer | ⟨hole, hm, hb⟩
    · exact choose dom.outer (Or.inl rfl) outer
    · exact choose hole (Or.inr hm) hb

/-- For valid rings, a successful map returned by the graph builder contains
the complete boundary and gives the correct trapezoidal map and bound IDs. -/
theorem buildDomainMap_correct {r : PolygonRings} {d : GuardedDomain} {m : GuardedMap} {order : List Nat}
    (valid : r.model.Valid) (prepared : prepare r = some d)
    (built : GuardedMap.buildGraph d.sweep d.successor order = some m) :
    ∃ (ready : d.sweep.Valid r.points) (t : GuardedMap.SuccessorSpec ready.polygon d.successor)
        (indexed : List ready.polygon.Index) (ref : ready.polygon.IndexedMap),
      indexed.map Fin.val = order ∧ indexed.Perm (List.finRange ready.polygon.vertices.size) ∧
      GuardedMap.Represents m ref ∧ ref.VerifiedWith t.segment ∧
        ref.map.CorrectPrefix (indexed.reverse.map t.segment) := by
  obtain ⟨ready, ⟨t⟩, _, _⟩ := prepare_cycles prepared
  exact ⟨ready, t, GuardedMap.buildGraph_complete ready t (prepare_noncrossing prepared valid ready t) built⟩

end Seidel.IEEE.Binary64.GuardedDomain
