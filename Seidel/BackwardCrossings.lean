import Seidel.ThreadProgress
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Field.Rat

namespace Seidel

open Finset
open scoped BigOperators

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Each endpoint occurs only once, even when its two incident edges have
already been inserted. -/
noncomputable def prefixVertices (edges : Finset (Segment K)) : Finset (Point K) := by
  classical
  exact edges.image Segment.lower ∪ edges.image Segment.upper

omit [Field K] [IsStrictOrderedRing K] in
@[simp] theorem mem_prefixVertices (edges : Finset (Segment K)) (p : Point K) :
    p ∈ prefixVertices edges ↔ IsVertex edges.toList p := by
  classical
  simp only [prefixVertices, Finset.mem_union, Finset.mem_image, IsVertex, Finset.mem_toList]
  exact ⟨fun h => h.elim
      (fun ⟨s, mem, eq⟩ => ⟨s, mem, Or.inl eq.symm⟩)
      (fun ⟨s, mem, eq⟩ => ⟨s, mem, Or.inr eq.symm⟩),
    fun ⟨s, mem, h⟩ => h.elim
      (fun eq => Or.inl ⟨s, mem, eq.symm⟩)
      (fun eq => Or.inr ⟨s, mem, eq.symm⟩)⟩

/-- The old wall origins crossed if `s` was the last edge inserted into
`edges`. Removing it retains any vertex with another incident edge. -/
noncomputable def deletionCrossings [DecidableEq (Segment K)] (edges : Finset (Segment K)) (s : Segment K) :
    Finset (Point K) := by
  classical
  exact (prefixVertices (edges.erase s)).filter (CrossesExtension (edges.erase s).toList s)

omit [IsStrictOrderedRing K] in
@[simp] theorem mem_deletionCrossings [DecidableEq (Segment K)] {edges : Finset (Segment K)}
    {s : Segment K} {p : Point K} :
    p ∈ deletionCrossings edges s ↔ CrossesExtension (edges.erase s).toList s p := by
  classical
  simp [deletionCrossings, and_iff_right_of_imp (fun h :
    CrossesExtension (edges.erase s).toList s p => h.1)]

private theorem xAt_ne_origin {edges : Finset (Segment K)} (nc : NonCrossingPrefix edges.toList)
    {s : Segment K} (sMem : s ∈ edges) {p : Point K} (vertex : IsVertex edges.toList p)
    (height : s.StrictHeight p.y) : s.xAt p.y ≠ p.x := by
  intro equal
  have on : s.OnSegment p := ⟨height.1.le, height.2.le, equal.symm⟩
  rcases vertex_on_segment_is_endpoint nc (Finset.mem_toList.mpr sMem) vertex on with eq | eq
  · exact height.1.ne (congrArg Point.y eq).symm
  · exact height.2.ne (congrArg Point.y eq)

/-- Charge a deletion crossing to its origin and the direction of its ray.
The deleted edge is the unique first blocker in that direction in the full
prefix. This is the deterministic sum underlying Seidel's Lemma 2. -/
theorem sum_deletionCrossings_le_four [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) :
    ∑ s ∈ edges, (deletionCrossings edges s).card ≤ 4 * edges.card := by
  classical
  let crossed := edges.sigma (deletionCrossings edges)
  let rays := (prefixVertices edges) ×ˢ (Finset.univ : Finset Bool)
  let charge (hit : Σ _ : Segment K, Point K) : Point K × Bool :=
    (hit.2, decide (hit.2.x < hit.1.xAt hit.2.y))
  have liftVertex (s : Segment K) (p : Point K)
      (h : IsVertex (edges.erase s).toList p) : IsVertex edges.toList p := by
    obtain ⟨t, member, endpoint⟩ := h
    exact ⟨t, Finset.mem_toList.mpr (Finset.mem_erase.mp (Finset.mem_toList.mp member)).2, endpoint⟩
  have inRays : ∀ x ∈ crossed, charge x ∈ rays := by
    intro x hit
    obtain ⟨_, mem⟩ := Finset.mem_sigma.mp hit
    exact Finset.mem_product.mpr ⟨(mem_prefixVertices _ _).mpr
      (liftVertex _ _ (mem_deletionCrossings.mp mem).1), Finset.mem_univ _⟩
  have distinct : Set.InjOn charge ↑crossed := by
    intro x hx y hy eq
    obtain ⟨s, p⟩ := x
    obtain ⟨t, q⟩ := y
    have same : p = q := congrArg Prod.fst eq
    subst q
    obtain ⟨sMem, sp⟩ := Finset.mem_sigma.mp hx
    obtain ⟨tMem, tp⟩ := Finset.mem_sigma.mp hy
    have sp := mem_deletionCrossings.mp sp
    have tp := mem_deletionCrossings.mp tp
    have vertex := liftVertex s p sp.1
    have sx := xAt_ne_origin nc sMem vertex sp.2.1
    have tx := xAt_ne_origin nc tMem vertex tp.2.1
    by_contra other
    have ne : s ≠ t := fun h => other (by cases h; rfl)
    have notSBetween : ¬ StrictlyBetween p.x (t.xAt p.y) (s.xAt p.y) := by
      intro between
      exact tp.2.2.2 ⟨s, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨ne, sMem⟩),
        ⟨sp.2.1.1.le, sp.2.1.2.le⟩, between⟩
    have notTBetween : ¬ StrictlyBetween p.x (s.xAt p.y) (t.xAt p.y) := by
      intro between
      exact sp.2.2.2 ⟨t, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨ne.symm, tMem⟩),
        ⟨tp.2.1.1.le, tp.2.1.2.le⟩, between⟩
    have sameDirection : (p.x < s.xAt p.y) ↔ (p.x < t.xAt p.y) :=
      by simpa [charge] using congrArg Prod.snd eq
    have sameX : s.xAt p.y = t.xAt p.y := by
      grind [StrictlyBetween]
    let hit := s.pointAt p.y
    have onS : s.OnSegment hit := ⟨sp.2.1.1.le, sp.2.1.2.le, rfl⟩
    have onT : t.OnSegment hit := ⟨tp.2.1.1.le, tp.2.1.2.le, sameX⟩
    rcases (nc s (Finset.mem_toList.mpr sMem) t (Finset.mem_toList.mpr tMem) ne hit onS onT).1 with h | h
    · have level := congrArg (fun u : Point K => u.y) h
      exact sp.2.1.1.ne level.symm
    · have level := congrArg (fun u : Point K => u.y) h
      exact sp.2.1.2.ne level
  have chargeCount : (edges.sigma (deletionCrossings edges)).card ≤ rays.card :=
    Finset.card_le_card_of_injOn charge (fun x h => inRays x h) distinct
  have origins : (prefixVertices edges).card ≤ 2 * edges.card := by
    have l := Finset.card_image_le (s := edges) (f := Segment.lower)
    have r := Finset.card_image_le (s := edges) (f := Segment.upper)
    have total := Finset.card_union_le (edges.image Segment.lower) (edges.image Segment.upper)
    unfold prefixVertices
    omega
  rw [Finset.card_sigma] at chargeCount
  have rayCount : rays.card = (prefixVertices edges).card * 2 := by
    simp only [rays, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  omega

/-- The mean over a uniformly selected last edge of a fixed nonempty prefix. -/
noncomputable def meanDeletionCrossings [DecidableEq (Segment K)] (edges : Finset (Segment K)) : ℚ :=
  (∑ s ∈ edges, ((deletionCrossings edges s).card : ℚ)) / edges.card

theorem meanDeletionCrossings_le_four [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nonempty : edges.Nonempty) (nc : NonCrossingPrefix edges.toList) :
    meanDeletionCrossings edges ≤ 4 := by
  classical
  have pos : (0 : ℚ) < edges.card := by exact_mod_cast nonempty.card_pos
  apply (div_le_iff₀ pos).mpr
  have castBound := (Nat.cast_le (α := ℚ)).mpr (sum_deletionCrossings_le_four edges nc)
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using castBound

/-- The backwards geometric charge counts the actual rows processed by
threading, with the initial row charged once in addition to the crossings. -/
theorem LinkedMap.findThreadFrom_deletionCrossings [DecidableEq (Segment K)]
    {m : LinkedMap K} {prefixSet : Finset (Segment K)} {edges : List (Segment K)} {s : Segment K}
    (old : edges.Perm (prefixSet.erase s).toList)
    (prepared : m.PreparedGeometry edges s) (disjoint : ∀ t ∈ edges, s.NonCrossing t)
    (heights : DistinctVertexHeights (s :: edges)) {id : CellId} {c : Trapezoid K}
    (live : m.history.cell? id = some c) (bottom : c.bottom = some s.lower)
    {a : K} (ha : s.StrictHeight a) (seed : c.Interior (s.pointAt a))
    {rows} (result : m.findThreadFrom s id = some rows) :
    rows.length = (deletionCrossings prefixSet s).card + 1 := by
  classical
  obtain ⟨walls, distinct, count, member⟩ :=
    findThreadFrom_crossing_count prepared disjoint heights live bottom ha seed result
  have finite : walls.toFinset = deletionCrossings prefixSet s := by
    ext p
    rw [List.mem_toFinset, member, mem_deletionCrossings]
    simp only [CrossesExtension, IsVertex, old.mem_iff, onExtension_congr (fun _ => old.mem_iff)]
  have card := congrArg Finset.card finite
  rw [List.toFinset_card_of_nodup distinct] at card
  exact count.trans (congrArg (· + 1) card)

end Seidel
