import Seidel.PolygonDomainBounded

namespace Seidel.PolygonDomain

open Set
open private PolygonDomain.other_disjoint from Seidel.PolygonDomainSides

private theorem closed_holes (xs : List Chazelle.Polygon) :
    IsClosed {q | ∃ h ∈ xs, q ∈ h.filled} := by
  have eq : {q | ∃ h ∈ xs, q ∈ h.filled} = ⋃ h ∈ {h | h ∈ xs}, h.filled := by ext; simp
  rw [eq]
  exact xs.finite_toSet.isClosed_biUnion fun h _ => Chazelle.Jordan.isClosed_filled h

theorem isOpen_openRegion (d : PolygonDomain) : IsOpen d.openRegion :=
  isOpen_interior.sdiff (closed_holes d.holes)

theorem openRegion_subset_filled (d : PolygonDomain) : d.openRegion ⊆ d.filled :=
  fun _ h => ⟨interior_subset h.1, fun ⟨k, hk, q⟩ => h.2 ⟨k, hk, interior_subset q⟩⟩

/-- A vertex of the flattened vertex table retains its original ring and
local vertex index. -/
theorem ring_of_vertex (d : PolygonDomain) (i : Nat) (hi : i < d.indexedVertices.n) :
    ∃ (ring : Chazelle.Polygon) (k : Nat), (ring = d.outer ∨ ring ∈ d.holes) ∧ k < ring.n ∧
      ring.vtx k = d.indexedVertices.vtx i := by
  have global : d.indexedVertices.vtx i ∈ d.vertices := by
    simp only [Chazelle.Polygon.vtx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  obtain ⟨ring, hm, localMem⟩ : ∃ ring : Chazelle.Polygon,
      (ring = d.outer ∨ ring ∈ d.holes) ∧ d.indexedVertices.vtx i ∈ ring.vertices := by
    rcases List.mem_append.mp global with out | hs
    · exact ⟨d.outer, Or.inl rfl, out⟩
    · obtain ⟨h, hh, mem⟩ := List.mem_flatMap.mp hs
      exact ⟨h, Or.inr hh, mem⟩
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp localMem
  exact ⟨ring, k, hm, hk, by simpa [Chazelle.Polygon.vtx, List.getD_eq_getElem?_getD, hk] using eq⟩

theorem vtx_mem_boundary (d : PolygonDomain) {i : Nat} (hi : i < d.indexedVertices.n) :
    d.indexedVertices.vtx i ∈ d.boundary := by
  obtain ⟨ring, k, hm, hk, eq⟩ := d.ring_of_vertex i hi
  rw [← eq]
  rcases hm with rfl | h
  · exact Or.inl (Chazelle.Existence.vtx_mem_boundary _ hk)
  · exact Or.inr ⟨ring, h, Chazelle.Existence.vtx_mem_boundary _ hk⟩

theorem eq_endpoint_of_vertex_mem_edge {d : PolygonDomain} (valid : d.Valid) {i : Nat}
    (hi : i < d.indexedVertices.n) {ring : Chazelle.Polygon} (member : ring = d.outer ∨ ring ∈ d.holes)
    {k : Nat} (hk : k < ring.n) (on : d.indexedVertices.vtx i ∈ ring.edge k) :
    d.indexedVertices.vtx i = ring.vtx k ∨ d.indexedVertices.vtx i = ring.vtx ((k+1)%ring.n) := by
  obtain ⟨other, j, hm, hj, eq⟩ := d.ring_of_vertex i hi
  rw [← eq] at on ⊢
  by_cases same : other = ring
  · subst other
    have ok : ring.Simple := member.elim (fun he => he ▸ valid.1) (fun h => (valid.2.1 _ h).1)
    exact Chazelle.Existence.eq_endpoint_of_vtx_mem_edge ok hj hk on
  · exact (separated_boundaries valid hm member same (Chazelle.Existence.vtx_mem_boundary _ hj)
      (Chazelle.Existence.edge_subset_boundary _ hk on)).elim

private theorem ring_closure {P : Chazelle.Polygon} (ok : P.Simple) :
    closure (interior P.filled) = P.filled := by
  apply Subset.antisymm (closure_minimal interior_subset (Chazelle.Jordan.isClosed_filled P))
  intro p hp
  by_cases h : p ∈ P.boundary
  · rw [Chazelle.Jordan.interior_filled ok]
    exact Chazelle.Jordan.boundary_subset_closure_interior ok h
  · exact subset_closure ((Chazelle.Jordan.interior_filled ok).symm ▸ ⟨hp, h⟩)

/-- Neither an outer boundary point nor a hole boundary point lies in the
interior of the closed domain. -/
theorem boundary_not_mem_interior {d : PolygonDomain} (valid : d.Valid)
    {q : Chazelle.Point} (atBoundary : q ∈ d.boundary) : q ∉ interior d.filled := by
  intro inside
  rcases atBoundary with outer | ⟨h, hm, hit⟩
  · have mem := interior_mono (show d.filled ⊆ d.outer.filled from fun _ hp => hp.1) inside
    rw [Chazelle.Jordan.interior_filled valid.1] at mem
    exact mem.2 outer
  · have near : q ∈ closure (interior h.filled) :=
      (ring_closure (valid.2.1 h hm).1).symm ▸ Chazelle.Jordan.boundary_subset_filled h hit
    obtain ⟨x, xin, xhole⟩ := mem_closure_iff.mp near (interior d.filled) isOpen_interior inside
    exact (interior_subset xin : x ∈ d.filled).2 ⟨h, hm, xhole⟩

theorem openRegion_off_boundary {d : PolygonDomain} (valid : d.Valid)
    {q : Chazelle.Point} (inside : q ∈ d.openRegion) : q ∉ d.boundary := by
  intro hb
  exact boundary_not_mem_interior valid hb
    (interior_maximal (openRegion_subset_filled d) (isOpen_openRegion d) inside)

theorem interior_filled {d : PolygonDomain} (valid : d.Valid) : interior d.filled = d.openRegion := by
  refine Subset.antisymm (fun q inside => ?_)
    (interior_maximal (openRegion_subset_filled d) (isOpen_openRegion d))
  exact (mem_openRegion_of_offBoundary valid (fun hb => boundary_not_mem_interior valid hb inside)).mpr
    (interior_subset inside)

/-- Closing the open domain adds the outer boundary and every hole boundary. -/
theorem closure_openRegion {d : PolygonDomain} (valid : d.Valid) : closure d.openRegion = d.filled := by
  classical
  refine Subset.antisymm (closure_minimal (openRegion_subset_filled d) d.isClosed_filled) ?_
  intro q hp
  by_cases onHole : ∃ h ∈ d.holes, q ∈ h.filled
  · obtain ⟨h, hm, hit⟩ := onHole
    let others := d.holes.filter (· ≠ h)
    let U := interior d.outer.filled \ {z | ∃ k ∈ others, z ∈ k.filled}
    have op : IsOpen U := isOpen_interior.sdiff (closed_holes others)
    have inU : q ∈ U := by
      refine ⟨(valid.2.1 h hm).2 hit, ?_⟩
      rintro ⟨k, hk, qk⟩
      obtain ⟨km, different⟩ := List.mem_filter.mp hk
      exact (PolygonDomain.other_disjoint valid hm km (Ne.symm (of_decide_eq_true different))).notMem_of_mem_left hit qk
    have near : q ∈ closure h.filledᶜ := by
      rw [closure_compl]
      exact fun qh => hp.2 ⟨h, hm, qh⟩
    apply closure_mono (s := U ∩ h.filledᶜ) _ (op.inter_closure ⟨inU, near⟩)
    rintro z ⟨⟨inOuter, away⟩, clear⟩
    refine ⟨inOuter, ?_⟩
    rintro ⟨k, km, kz⟩
    by_cases eq : k = h
    · exact clear (eq ▸ kz)
    · exact away ⟨k, List.mem_filter.mpr ⟨km, decide_eq_true eq⟩, kz⟩
  · have near : q ∈ closure (interior d.outer.filled) := (ring_closure valid.1).symm ▸ hp.1
    have h := (closed_holes d.holes).isOpen_compl.inter_closure ⟨onHole, near⟩
    exact closure_mono (fun _ hz => ⟨hz.2, hz.1⟩ : {q | ∃ h ∈ d.holes, q ∈ h.filled}ᶜ ∩
      interior d.outer.filled ⊆ d.openRegion) h

private theorem dense_heights (ys : List ℝ) :
    Dense {p : Chazelle.Point | p.2 ∉ ys} := by
  have dense (xs : List ℝ) : Dense {y | y ∉ xs} := by
    induction xs with
    | nil => simp
    | cons y xs ih =>
      have both := ih.inter_of_isOpen_right (dense_compl_singleton y) isOpen_compl_singleton
      apply both.mono
      rintro a ⟨old, next⟩
      exact fun mem => (List.mem_cons.mp mem).elim next old
  exact ((dense_univ : Dense (univ : Set ℝ)).prod (dense ys)).mono (fun _ h => h.2)

/-- To cover the closed domain by a closed set, it suffices to cover each
selected open cell. The finite set of endpoint heights may be omitted. -/
theorem filled_subset_closed_of_cells {d : PolygonDomain} (valid : d.Valid)
    {m : TrapezoidMap ℝ} {edges : List (Segment ℝ)} (map : m.Realizes edges)
    (boundary : ∀ p : Point ℝ, (∃ s ∈ edges, s.OnSegment p) ↔ Barish.point p ∈ d.boundary)
    {S : Set Chazelle.Point} (closed : IsClosed S)
    (cover : ∀ id c, m.cell? id = some c → ∀ q ∈ Barish.cellSet c, q ∈ d.filled → q ∈ S) :
    d.filled ⊆ S := by
  let heights := edges.map (fun s => s.lower.y) ++ edges.map (fun s => s.upper.y)
  let generic := {q : Chazelle.Point | q.2 ∉ heights}
  have dense : Dense generic := dense_heights heights
  rw [← closure_openRegion valid]
  apply closure_minimal _ closed
  apply (dense.open_subset_closure_inter d.isOpen_openRegion).trans
  apply closure_minimal _ closed
  intro q h
  obtain ⟨within, height⟩ := h
  have off : ¬ OnMapBoundary edges (Barish.ofPoint q) := by
    rintro (on | ⟨s, hs, wall | wall⟩)
    · exact openRegion_off_boundary valid within ((boundary _).mp on)
    · exact height (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, wall.1.symm⟩))
    · exact height (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, wall.1.symm⟩))
  obtain ⟨id, c, live, cell⟩ := map.covers _ off
  exact cover id c live q cell (d.openRegion_subset_filled within)

/-- The closures of precisely the live cells meeting the domain cover its
filled region, including all ring boundaries and clipped walls. -/
theorem filled_eq_selected_closures {d : PolygonDomain} (valid : d.Valid)
    {m : TrapezoidMap ℝ} {edges : List (Segment ℝ)} (map : m.Realizes edges)
    (boundary : ∀ p : Point ℝ, (∃ s ∈ edges, s.OnSegment p) ↔ Barish.point p ∈ d.boundary) :
    d.filled = {q | ∃ id c, m.cell? id = some c ∧ (Barish.cellSet c ∩ d.filled).Nonempty ∧
      q ∈ closure (Barish.cellSet c)} := by
  classical
  let part (i : Nat) : Set Chazelle.Point := {q | ∃ c, m.cell? i = some c ∧
    (Barish.cellSet c ∩ d.filled).Nonempty ∧ q ∈ closure (Barish.cellSet c)}
  have closed (i : Nat) : IsClosed (part i) := by
    cases h : m.cell? i with
    | none => simp [part, h]
    | some c =>
      by_cases present : (Barish.cellSet c ∩ d.filled).Nonempty
      · simp [part, h, present]
      · simp [part, h, present]
  let allParts := ⋃ i < m.nodes.size, part i
  have allClosed : IsClosed allParts := (Set.finite_lt_nat _).isClosed_biUnion (fun i _ => closed i)
  have result (q : Chazelle.Point) : q ∈ allParts ↔ ∃ id c, m.cell? id = some c ∧
      (Barish.cellSet c ∩ d.filled).Nonempty ∧ q ∈ closure (Barish.cellSet c) := by
    simp only [allParts, mem_iUnion, part, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨id, _, rest⟩ => ⟨id, rest⟩, fun ⟨id, c, h, rest⟩ => ⟨id, TrapezoidMap.cell_lt_size h, c, h, rest⟩⟩
  apply Subset.antisymm
  · have covers := filled_subset_closed_of_cells valid map boundary allClosed (fun id c live q hq inside =>
      (result q).mpr ⟨id, c, live, ⟨q, hq, inside⟩, subset_closure hq⟩)
    exact fun q h => (result q).mp (covers h)
  · rintro q ⟨id, c, live, ⟨p, hp, inside⟩, near⟩
    apply closure_minimal (s := Barish.cellSet c) _ d.isClosed_filled near
    intro z hz
    have off (a : Chazelle.Point) (ha : a ∈ Barish.cellSet c) : a ∉ d.boundary :=
      fun h => map.interiorOff live ha (Or.inl ((boundary (Barish.ofPoint a)).mpr h))
    exact (same_filled valid (cell_convex c).isPreconnected off hp hz).mp inside

end Seidel.PolygonDomain
