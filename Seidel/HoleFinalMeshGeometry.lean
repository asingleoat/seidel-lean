import Seidel.HoleFinalMesh
import Seidel.HoleFinal
import Seidel.PolygonDomainCoverage

namespace Seidel.HoleFinal.MeshCheck
open Chazelle Chazelle.Jordan Chazelle.Mountain
open Chazelle.Polygon (Triangle)
open IEEE.Binary64
open private turn turn_sound vertex_of_read from Seidel.HoleFinal

def positive (points : Array (Seidel.Point Float)) (ts : List Triangle) : Bool :=
  ts.all fun t => turn points t.1 t.2.1 t.2.2 == some .gt

def Positive (P : Chazelle.Polygon) (ts : List Triangle) : Prop :=
  ∀ t ∈ ts, 0 < det (P.vtx t.1) (P.vtx t.2.1) (P.vtx t.2.2)

theorem positive_sound {points : Array (Seidel.Point Float)} {ts : List Triangle}
    (h : positive points ts = true) : Positive (GuardedSweep.original points) ts := by
  intro t ht
  have c : turn points t.1 t.2.1 t.2.2 = some .gt := eq_of_beq (List.all_eq_true.mp h t ht)
  exact turn_sound c

theorem positive_valid {points : Array (Seidel.Point Float)} {ts : List Triangle}
    (h : positive points ts = true) {t : Triangle} (ht : t ∈ ts) :
    (GuardedSweep.original points).validTriangle t := by
  have c : turn points t.1 t.2.1 t.2.2 = some .gt := eq_of_beq (List.all_eq_true.mp h t ht)
  obtain ⟨_, a, rest⟩ := Option.bind_eq_some_iff.mp c
  obtain ⟨_, b, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, c', _⟩ := Option.bind_eq_some_iff.mp rest
  have n : (GuardedSweep.original points).n = points.size := by simp [GuardedSweep.original, Chazelle.Polygon.n]
  exact ⟨n ▸ (Array.getElem?_eq_some_iff.mp a).1, n ▸ (Array.getElem?_eq_some_iff.mp b).1,
    n ▸ (Array.getElem?_eq_some_iff.mp c').1, (positive_sound h t ht).ne'⟩

private def loop (P : Chazelle.Polygon) (t : Triangle) : Chazelle.Polygon :=
  ⟨[P.vtx t.1, P.vtx t.2.1, P.vtx t.2.2]⟩

private theorem corner {a b c x : Chazelle.Point} (h : det a b c ≠ 0)
    (ab : x ∈ Chazelle.segment a b) (bc : x ∈ Chazelle.segment b c) : x = b := by
  obtain ⟨u, _, _, rfl⟩ := Geometry.mem_segment_iff_lerp.mp bc
  have zero := Geometry.det_eq_zero_of_mem_segment ab
  rw [Geometry.det_lerp, Geometry.det_self_right, mul_zero, zero_add, mul_eq_zero] at zero
  rw [zero.resolve_right h, Geometry.lerp_zero]

private theorem corner_inter (a b c : Chazelle.Point) (h : det a b c ≠ 0) :
    Chazelle.segment a b ∩ Chazelle.segment b c = {b} := by
  ext x
  exact ⟨fun ⟨ab,bc⟩ => corner h ab bc, fun (hx : x = b) =>
    hx ▸ ⟨Geometry.right_mem_segment _ _, Geometry.left_mem_segment _ _⟩⟩

private theorem loop_simple {P : Chazelle.Polygon} {t : Triangle}
    (pos : 0 < det (P.vtx t.1) (P.vtx t.2.1) (P.vtx t.2.2)) : (loop P t).Simple := by
  let a := P.vtx t.1
  let b := P.vtx t.2.1
  let c := P.vtx t.2.2
  change (⟨[a,b,c]⟩ : Chazelle.Polygon).Simple
  have h : det a b c ≠ 0 := pos.ne'
  obtain ⟨ab,bc,ac⟩ := Geometry.ne_of_det_ne_zero h
  have e₁ := corner_inter a b c h
  have e₂ := corner_inter b c a (by rwa [Geometry.det_cyclic])
  have e₃ := corner_inter c a b (by rwa [Geometry.det_cyclic_right])
  refine ⟨by rfl, ?_, ?_⟩
  · intro i j hi hj eq
    change i < 3 at hi
    change j < 3 at hj
    interval_cases i <;> interval_cases j <;> simp_all [Chazelle.Polygon.vtx, Ne.symm]
  · intro i j hi hj ne
    change i < 3 at hi
    change j < 3 at hj
    interval_cases i <;> interval_cases j <;> try contradiction
    all_goals
      simp [Chazelle.Polygon.edge, Chazelle.Polygon.commonEndpoints, Chazelle.Polygon.vtx,
        Chazelle.Polygon.n]
      first | rw [e₁] | rw [e₂] | rw [e₃] | rw [Set.inter_comm, e₁] |
        rw [Set.inter_comm, e₂] | rw [Set.inter_comm, e₃]
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      grind

private theorem loop_filled {P : Chazelle.Polygon} {t : Triangle}
    (pos : 0 < det (P.vtx t.1) (P.vtx t.2.1) (P.vtx t.2.2)) :
    (loop P t).filled = P.triSet t := Chazelle.Existence.filled_eq_triangle _ (loop_simple pos) rfl

private theorem loop_wind (P : Chazelle.Polygon) (t : Triangle) (q : Chazelle.Point) :
    windSum (loop P t) q = edgeSum P (triEdges t) q := by
  rw [loop, windSum_eq_windPath]
  simp [windPath, edgeSum, triEdges]

private theorem loop_orient {P : Chazelle.Polygon} {t : Triangle}
    (pos : 0 < det (P.vtx t.1) (P.vtx t.2.1) (P.vtx t.2.2)) : orient (loop P t) = 1 := by
  have h := orient_det_pos_of_three (loop_simple pos) (by rfl)
  change 0 < orient (loop P t) * det (P.vtx t.1) (P.vtx t.2.1) (P.vtx t.2.2) at h
  rcases orient_eq (loop P t) with eq | eq
  · exact eq
  · rw [eq] at h; linarith

private noncomputable def bit (s : Set Chazelle.Point) (q : Chazelle.Point) : ℝ := by
  classical exact if q ∈ s then 1 else 0

private theorem ring_bit {P : Chazelle.Polygon} (simple : P.Simple) {q : Chazelle.Point}
    (off : q ∉ P.boundary) : ringWinding P q = bit P.filled q := by
  classical
  rw [ringWinding, windSum_simple simple off]
  by_cases inside : q ∈ P.filled <;> simp [bit, inside, orient_mul_self]

private theorem holes_bit (hs : List Chazelle.Polygon) (q : Chazelle.Point)
    (disj : hs.Pairwise fun h k => Disjoint h.filled k.filled) :
    (hs.map fun h => bit h.filled q).sum = bit {x | ∃ h ∈ hs, x ∈ h.filled} q := by
  classical
  induction hs with
  | nil => simp [bit]
  | cons h hs ih =>
    obtain ⟨away, tail⟩ := List.pairwise_cons.mp disj
    simp only [List.map_cons, List.sum_cons, ih tail]
    by_cases inside : q ∈ h.filled
    · have absent : ¬ ∃ k ∈ hs, q ∈ k.filled := fun ⟨k,hk,hq⟩ =>
        (away k hk).notMem_of_mem_left inside hq
      simp [bit, inside, absent]
    · by_cases hits : ∃ k ∈ hs, q ∈ k.filled <;> simp [bit, inside, hits]

private theorem domain_bit (d : PolygonDomain) (ok : d.Valid) {q : Chazelle.Point}
    (off : q ∉ d.boundary) :
    ringWinding d.outer q - (d.holes.map (ringWinding · q)).sum = bit d.filled q := by
  classical
  have outer : q ∉ d.outer.boundary := fun h => off (Or.inl h)
  have hole h (hm : h ∈ d.holes) : q ∉ h.boundary := fun hq => off (Or.inr ⟨h,hm,hq⟩)
  have same : d.holes.map (ringWinding · q) = d.holes.map (fun h => bit h.filled q) :=
    List.map_congr_left fun h hm => ring_bit (ok.2.1 h hm).1 (hole h hm)
  rw [ring_bit ok.1 outer, same, holes_bit _ _ ok.2.2]
  by_cases h : ∃ k ∈ d.holes, q ∈ k.filled
  · obtain ⟨k,km,hit⟩ := h
    have whole := (ok.2.1 k km).2 hit
    have hq : q ∉ d.filled := fun inside =>
      inside.2 ⟨k,km, (interior_filled (ok.2.1 k km).1).symm ▸ ⟨hit,hole k km⟩⟩
    simp [bit, interior_subset whole, hq, show ∃ k ∈ d.holes, q ∈ k.filled from ⟨k,km,hit⟩]
  · have eq : q ∈ d.filled ↔ q ∈ d.outer.filled := by
      refine ⟨And.left, fun ho => ⟨ho, ?_⟩⟩
      rintro ⟨k,km,hit⟩
      exact h ⟨k,km,interior_subset hit⟩
    simp [bit, h, eq]

/-- The directed boundary supplied to the incidence checker represents
the positive winding of the outer ring less the positive winding of all holes. -/
def Represents (d : PolygonDomain) (es : List Edge) : Prop :=
  ∀ q, (edgeSum d.indexedVertices es q : ℝ) =
    ringWinding d.outer q - (d.holes.map (ringWinding · q)).sum

private noncomputable def hitCount (P : Chazelle.Polygon) (ts : List Triangle) (q : Chazelle.Point) : Nat := by
  classical exact (ts.filter fun t => q ∈ P.triSet t).length

private theorem count_bit (P : Chazelle.Polygon) (ts : List Triangle) (q : Chazelle.Point)
    (pos : Positive P ts) (off : ∀ t ∈ ts, q ∉ (loop P t).boundary) :
    (edgeSum P (ts.flatMap triEdges) q : ℝ) = (hitCount P ts q : ℝ) := by
  classical
  induction ts with
  | nil => simp [edgeSum, hitCount]
  | cons t ts ih =>
    have hp := pos t List.mem_cons_self
    have hw := windSum_simple (loop_simple hp) (off t List.mem_cons_self)
    rw [loop_wind, loop_filled hp, loop_orient hp] at hw
    have rest := ih (fun u h => pos u (List.mem_cons_of_mem _ h))
      (fun u h => off u (List.mem_cons_of_mem _ h))
    simp only [List.flatMap_cons, edgeSum, List.map_append, List.sum_append, Int.cast_add] at hw rest ⊢
    by_cases h : q ∈ P.triSet t <;> simp_all [hitCount, add_comm]

private def avoid (ps : List Chazelle.Polygon) : Set Chazelle.Point :=
  {q | ∀ p ∈ ps, q ∉ p.boundary}

private theorem dense_avoid (ps : List Chazelle.Polygon) (simple : ∀ p ∈ ps, p.Simple) :
    Dense (avoid ps) := by
  induction ps with
  | nil => simp [avoid]
  | cons P ps ih =>
    have frontierEq : frontier P.filled = P.boundary := by
      rw [frontier, (Chazelle.Jordan.isClosed_filled P).closure_eq,
        interior_filled (simple P List.mem_cons_self), Set.sdiff_sdiff_cancel_left (boundary_subset_filled P)]
    have dense : Dense P.boundaryᶜ := by
      rw [dense_iff_closure_eq, closure_compl, ← frontierEq, interior_frontier (Chazelle.Jordan.isClosed_filled P),
        Set.compl_empty]
    have eq : avoid (P::ps) = P.boundaryᶜ ∩ avoid ps := by ext q; simp [avoid]
    rw [eq]
    exact dense.inter_of_isOpen_left (ih fun p h => simple p (List.mem_cons_of_mem _ h))
      (isClosed_boundary P).isOpen_compl

private def good (d : PolygonDomain) (ts : List Triangle) :=
  avoid (d.outer :: (d.holes ++ ts.map (loop d.indexedVertices)))

private theorem dense_good (d : PolygonDomain) (ok : d.Valid) (ts : List Triangle)
    (pos : Positive d.indexedVertices ts) : Dense (good d ts) := by
  apply dense_avoid
  intro p hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ok.1
  rcases List.mem_append.mp hm with hole | member
  · exact (ok.2.1 p hole).1
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp member
  exact loop_simple (pos _ ht)

private theorem count_on_good (d : PolygonDomain) (ok : d.Valid) {es : List Edge}
    {ts : List Triangle} (rep : Represents d es) (inc : incidence es ts = true)
    (pos : Positive d.indexedVertices ts) {q : Chazelle.Point} (hq : q ∈ good d ts) :
    (hitCount d.indexedVertices ts q : ℝ) = bit d.filled q := by
  have off : q ∉ d.boundary := by
    rintro (h | ⟨k, km, h⟩)
    · exact hq _ List.mem_cons_self h
    · exact hq _ (List.mem_cons_of_mem _ (List.mem_append_left _ km)) h
  rw [← count_bit _ _ _ pos (fun t ht => hq _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_map_of_mem ht)))), incidence_sound inc, rep q, domain_bit d ok off]

private def unionTriangles (P : Chazelle.Polygon) (ts : List Triangle) : Set Chazelle.Point :=
  {q | ∃ t ∈ ts, q ∈ P.triSet t}

private theorem closed_triangles (P : Chazelle.Polygon) (ts : List Triangle) (pos : Positive P ts) :
    IsClosed (unionTriangles P ts) := by
  induction ts with
  | nil => simp [unionTriangles]
  | cons t ts ih =>
    have eq : unionTriangles P (t::ts) = P.triSet t ∪ unionTriangles P ts := by ext q; simp [unionTriangles]
    rw [eq, ← loop_filled (pos t List.mem_cons_self)]
    exact (Chazelle.Jordan.isClosed_filled _).union (ih fun u h => pos u (List.mem_cons_of_mem _ h))

private theorem union_iff_count {P : Chazelle.Polygon} {ts : List Triangle} {q : Chazelle.Point} :
    q ∈ unionTriangles P ts ↔ 0 < hitCount P ts q := by
  classical
  simp only [unionTriangles, Set.mem_ofPred_eq, hitCount, List.length_pos_iff_exists_mem,
    List.mem_filter, decide_eq_true_eq]

private theorem pairwise_of_bound (P : Chazelle.Polygon) (S : Set Chazelle.Point)
    (dense : Dense S) (ts : List Triangle) (bound : ∀ q ∈ S, hitCount P ts q ≤ 1) :
    ts.Pairwise (fun s t => Disjoint (interior (P.triSet s)) (interior (P.triSet t))) := by
  classical
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    have add (q : Chazelle.Point) :
        hitCount P (t::ts) q = (if q ∈ P.triSet t then 1 else 0) + hitCount P ts q := by
      by_cases inside : q ∈ P.triSet t <;> simp [hitCount, inside, add_comm]
    refine List.pairwise_cons.mpr ⟨?_, ih ?_⟩
    · intro u hu
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra ne
      obtain ⟨q, ⟨ht, hq⟩, hs⟩ := dense.inter_open_nonempty _ (isOpen_interior.inter isOpen_interior)
        (Set.nonempty_iff_ne_empty.mpr ne)
      have hit : 0 < hitCount P ts q := union_iff_count.mp ⟨u, hu, interior_subset hq⟩
      have both := bound q hs
      rw [add, ite_eq_left (interior_subset ht)] at both
      omega
    · intro q hq
      have all := bound q hq
      rw [add] at all
      omega

/-- A positive triangle mesh whose signed edge incidences match a valid
polygonal domain covers its entire closed region, including hole boundaries.
Each point off the finite union of edges has multiplicity zero or one. -/
theorem coverage_and_disjoint (d : PolygonDomain) (ok : d.Valid) {es : List Edge}
    {ts : List Triangle} (rep : Represents d es) (inc : incidence es ts = true)
    (pos : Positive d.indexedVertices ts) :
    {q | ∃ t ∈ ts, q ∈ d.indexedVertices.triSet t} = d.filled ∧
      ts.Pairwise (fun a b => Disjoint (interior (d.indexedVertices.triSet a))
        (interior (d.indexedVertices.triSet b))) := by
  classical
  have dense := dense_good d ok ts pos
  have point {q : Chazelle.Point} (hq : q ∈ good d ts) :
      (q ∈ unionTriangles d.indexedVertices ts ↔ q ∈ d.filled) ∧ hitCount d.indexedVertices ts q ≤ 1 := by
    have multiplicity := count_on_good d ok rep inc pos hq
    rw [union_iff_count]
    by_cases inside : q ∈ d.filled
    · simp only [bit, inside, ↓reduceIte, Nat.cast_eq_one] at multiplicity
      simp [multiplicity, inside]
    · simp only [bit, inside, ↓reduceIte, Nat.cast_eq_zero] at multiplicity
      simp [multiplicity, inside]
  refine ⟨Set.Subset.antisymm ?_ ?_, pairwise_of_bound _ _ dense ts fun _ h => (point h).2⟩
  · rintro q ⟨t, ht, hq⟩
    have tr := pos t ht
    have closed : closure (interior (d.indexedVertices.triSet t)) = d.indexedVertices.triSet t :=
      Geometry.closure_interior_triangle tr.ne'
    rw [← closed] at hq
    apply closure_minimal _ d.isClosed_filled hq
    apply (dense.open_subset_closure_inter isOpen_interior).trans
    apply closure_minimal _ d.isClosed_filled
    rintro x ⟨hx,hs⟩
    exact (point hs).1.mp ⟨t,ht,interior_subset hx⟩
  · rw [← PolygonDomain.closure_openRegion ok]
    apply closure_minimal _ (closed_triangles _ _ pos)
    apply (dense.open_subset_closure_inter d.isOpen_openRegion).trans
    apply closure_minimal _ (closed_triangles _ _ pos)
    rintro x ⟨hx,hs⟩
    exact (point hs).1.mpr (d.openRegion_subset_filled hx)

end Seidel.HoleFinal.MeshCheck
