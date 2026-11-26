import Seidel.PolygonParity
import Chazelle.Visibility.Ray

namespace Seidel.Barish

open Chazelle (segment)

def point (p : Seidel.Point ℝ) : Chazelle.Point := (p.x, p.y)

def ofPoint (p : Chazelle.Point) : Seidel.Point ℝ := ⟨p.1, p.2⟩

@[simp] theorem ofPoint_point (p : Seidel.Point ℝ) : ofPoint (point p) = p := rfl
@[simp] theorem point_ofPoint (p : Chazelle.Point) : point (ofPoint p) = p := rfl

theorem point_injective : Function.Injective point :=
  fun _ _ h => congrArg ofPoint h

/-- Preserve the input order when transferring the indexed boundary. -/
noncomputable def polygon (P : Seidel.Polygon ℝ) : Chazelle.Polygon :=
  ⟨List.ofFn fun i : P.Index => point (P.vertex i)⟩

@[simp] theorem n (P : Seidel.Polygon ℝ) : (polygon P).n = P.vertices.size := by
  simp [polygon, Chazelle.Polygon.n]

@[simp] theorem vtx (P : Seidel.Polygon ℝ) (i : P.Index) :
    (polygon P).vtx i.val = point (P.vertex i) := by
  simp [polygon, Chazelle.Polygon.vtx, List.getD_eq_getElem?_getD, i.isLt]

theorem next_mod (P : Seidel.Polygon ℝ) (i : P.Index) :
    (i.val + 1) % (polygon P).n = (P.next i).val := by
  rw [n]
  unfold Seidel.Polygon.next
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have hi := i.isLt
    have eq : i.val + 1 = P.vertices.size := by omega
    simp [eq]

@[simp] theorem vtx_next (P : Seidel.Polygon ℝ) (i : P.Index) :
    (polygon P).vtx ((i.val + 1) % (polygon P).n) = point (P.vertex (P.next i)) := by
  rw [next_mod, vtx]

theorem distinct_heights (P : Seidel.Polygon ℝ) {i j : ℕ} (hi : i < (polygon P).n)
    (hj : j < (polygon P).n) (same : ((polygon P).vtx i).2 = ((polygon P).vtx j).2) : i = j := by
  let a : P.Index := ⟨i, by simpa using hi⟩
  let b : P.Index := ⟨j, by simpa using hj⟩
  change ((polygon P).vtx a.val).2 = ((polygon P).vtx b.val).2 at same
  rw [vtx, vtx] at same
  exact congrArg Fin.val (P.heights (a₁ := a) (a₂ := b) same)

theorem onSegment_iff (s : Seidel.Segment ℝ) (q : Seidel.Point ℝ) :
    s.OnSegment q ↔ point q ∈ segment (point s.lower) (point s.upper) := by
  have blend (u : ℝ) :
      point (s.lower.blend s.upper u) =
        (s.lower.x + u * (s.upper.x - s.lower.x), s.lower.y + u * (s.upper.y - s.lower.y)) := by
    apply Prod.ext <;> simp only [point, Point.blend] <;> ring
  rw [s.onSegment_iff_blend]
  constructor
  · rintro ⟨u, lo, hi, rfl⟩
    exact ⟨u, lo, hi, blend u⟩
  · rintro ⟨u, lo, hi, h⟩
    exact ⟨u, lo, hi, point_injective (h.trans (blend u).symm)⟩

theorem edge_iff (P : Seidel.Polygon ℝ) (i : P.Index) (q : Seidel.Point ℝ) :
    (P.edge i).OnSegment q ↔ point q ∈ (polygon P).edge i.val := by
  rw [onSegment_iff]
  simp only [Chazelle.Polygon.edge, vtx_next, vtx, Polygon.edge, Segment.between]
  split
  · rfl
  · rw [Chazelle.Geometry.segment_comm]

theorem boundary_iff (P : Seidel.Polygon ℝ) (q : Seidel.Point ℝ) :
    P.Boundary q ↔ point q ∈ (polygon P).boundary := by
  constructor
  · rintro ⟨s, mem, hit⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨i.val, by simp, (edge_iff P i q).mp hit⟩
  · rintro ⟨i, hi, hit⟩
    let j : P.Index := ⟨i, by simpa using hi⟩
    exact ⟨P.edge j, List.mem_ofFn.mpr ⟨j, rfl⟩, (edge_iff P j q).mpr hit⟩

theorem simple (P : Seidel.Polygon ℝ) (hP : P.Simple) : (polygon P).Simple := by
  refine ⟨by simpa using P.atLeastThree, fun i j hi hj eq =>
    distinct_heights P hi hj (congrArg Prod.snd eq), ?_⟩
  intro i j hi hj ne
  let a : P.Index := ⟨i, by simpa using hi⟩
  let b : P.Index := ⟨j, by simpa using hj⟩
  ext z
  let q := ofPoint z
  change (point q ∈ (polygon P).edge a.val ∧ point q ∈ (polygon P).edge b.val) ↔
    (point q = (polygon P).vtx a.val ∨ point q = (polygon P).vtx ((a.val + 1) % (polygon P).n)) ∧
    (point q = (polygon P).vtx b.val ∨ point q = (polygon P).vtx ((b.val + 1) % (polygon P).n))
  simp only [← edge_iff, vtx_next, vtx, point_injective.eq_iff, ← P.edge_endpoints]
  exact ⟨fun h => hP a b (fun e => ne (congrArg Fin.val e)) q h.1 h.2,
    fun h => ⟨(P.edge a).onSegment_at_endpoint h.1, (P.edge b).onSegment_at_endpoint h.2⟩⟩

/-- A standard simple polygon remains simple under the sweep's edge representation. -/
theorem simple_of_polygon (P : Seidel.Polygon ℝ) (hP : (polygon P).Simple) : P.Simple := by
  intro i j ne q onI onJ
  have meet := hP.2.2 i.val j.val (by simp) (by simp) (fun eq => ne (Fin.ext eq))
  have common : point q ∈ (polygon P).commonEndpoints i.val j.val := by
    rw [← meet]
    exact ⟨(edge_iff P i q).mp onI, (edge_iff P j q).mp onJ⟩
  simpa only [Chazelle.Polygon.commonEndpoints, Set.mem_ofPred_eq, vtx_next, vtx, point_injective.eq_iff,
    ← P.edge_endpoints] using common

private theorem hitsRight_oriented (q : Seidel.Point ℝ) (s : Segment ℝ) :
    Chazelle.Programs.HitsRight (point q) (point s.lower) (point s.upper) ↔
      s.lower.y ≤ q.y ∧ q.y < s.upper.y ∧ q.x < s.xAt q.y := by
  have lt := s.lower_lt_upper
  simp only [Chazelle.Programs.HitsRight, Chazelle.Programs.StraddlesY,
    Chazelle.Programs.hitX, point, Segment.xAt, mul_comm (q.y - s.lower.y)]
  grind

theorem hitsRight_edge (P : Polygon ℝ) (i : P.Index) (q : Seidel.Point ℝ) :
    Chazelle.Programs.HitsRight (point q) ((polygon P).vtx i.val)
      ((polygon P).vtx ((i.val + 1) % (polygon P).n)) ↔
    (P.edge i).lower.y ≤ q.y ∧ q.y < (P.edge i).upper.y ∧ q.x < (P.edge i).xAt q.y := by
  rw [← hitsRight_oriented, vtx_next, vtx]
  simp only [Polygon.edge, Segment.between]
  split
  · rfl
  · rw [Chazelle.Visibility.hitsRight_iff_crosses_swap, Chazelle.Visibility.hitsRight_iff_crosses_swap,
      Chazelle.Jordan.crosses_comm]

theorem crossSum_eq_rightCount (P : Polygon ℝ) (q : Seidel.Point ℝ) :
    Chazelle.Jordan.crossSum (Chazelle.Visibility.transpose (polygon P)) (point q).swap =
      (P.rightRayIntersectionCount q : ZMod 2) := by
  rw [P.rightRayIntersectionCount_zmod, Chazelle.Jordan.crossSum]
  simp only [Chazelle.Visibility.transpose_n, Chazelle.Visibility.transpose_vtx]
  rw [n, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hit := hitsRight_edge P i q
  rw [n] at hit
  rw [Chazelle.Visibility.hitsRight_iff_crosses_swap] at hit
  unfold Chazelle.Jordan.crossInd
  simp only [hit]

theorem inside_iff (P : Polygon ℝ) (hP : P.Simple) (q : Seidel.Point ℝ) :
    P.Inside q ↔ point q ∈ (polygon P).filled \ (polygon P).boundary := by
  by_cases hb : P.Boundary q
  · have hb' := (boundary_iff P q).mp hb
    simp [Seidel.Polygon.Inside, hb, hb']
  have off : point q ∉ (polygon P).boundary := fun h => hb ((boundary_iff P q).mpr h)
  simp only [Polygon.Inside, hb, not_false_eq_true, true_and, Set.mem_sdiff, off, and_true,
    Chazelle.Visibility.mem_filled_iff_parityH (simple P hP) off, Chazelle.Visibility.parityH,
    Chazelle.Jordan.parity_eq_true_iff, crossSum_eq_rightCount, P.parity_eq_right q hb]
  exact ((ZMod.natCast_eq_natCast_iff' (P.rightRayIntersectionCount q) 1 2).symm.trans (by simp))

theorem closedRegion_iff (P : Polygon ℝ) (hP : P.Simple) (q : Seidel.Point ℝ) :
    P.ClosedRegion q ↔ point q ∈ (polygon P).filled := by
  rw [Polygon.ClosedRegion, boundary_iff, inside_iff P hP]
  exact ⟨fun h => h.elim (fun h => Chazelle.Jordan.boundary_subset_filled (polygon P) h) (·.1),
    fun h => (em (point q ∈ (polygon P).boundary)).elim Or.inl (fun hn => Or.inr ⟨h, hn⟩)⟩

end Seidel.Barish
