import Seidel.Polygon
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

namespace Seidel

/-- A boundary in cyclic order before choosing sweep coordinates. Vertex
distinctness is a promise on the input, independent of vertex heights. -/
structure PolygonInput (K : Type) where
  vertices : Array (Point K)
  atLeastThree : 3 ≤ vertices.size
  distinct : Function.Injective (fun i : Fin vertices.size => vertices[i])

namespace PolygonInput

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev Index (P : PolygonInput K) := Fin P.vertices.size

def vertex (P : PolygonInput K) (i : P.Index) : Point K := P.vertices[i]

/-- Apply the same affine change of coordinates to the whole boundary. -/
def tilt (epsilon : K) (p : Point K) : Point K := ⟨p.x, p.y + epsilon * p.x⟩

/-- Compare by height first and use the abscissa to resolve ties. -/
def heightLex (p q : Point K) : Prop := p.y < q.y ∨ (p.y = q.y ∧ p.x < q.x)

/-- A lower bound on every positive input height difference. -/
def HeightGap (P : PolygonInput K) (gap : K) : Prop :=
  0 < gap ∧ ∀ i j : P.Index, (P.vertex i).y < (P.vertex j).y →
    gap ≤ (P.vertex j).y - (P.vertex i).y

private def maxAbsX (P : PolygonInput K) : K :=
  P.vertices.toList.foldl (fun b p => max b |p.x|) 0

omit [IsStrictOrderedRing K] in
private theorem max_le_foldl (points : List (Point K)) (start : K) :
    start ≤ points.foldl (fun b p => max b |p.x|) start ∧
      ∀ p ∈ points, |p.x| ≤ points.foldl (fun b p => max b |p.x|) start := by
  induction points generalizing start with
  | nil => simp
  | cons p points ih =>
    obtain ⟨fromHead, fromTail⟩ := ih (max start |p.x|)
    refine ⟨(le_max_left _ _).trans fromHead, ?_⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (le_max_right _ _).trans fromHead
    · exact fromTail q mem

omit [IsStrictOrderedRing K] in
private theorem maxAbsX_nonneg (P : PolygonInput K) : 0 ≤ P.maxAbsX :=
  (max_le_foldl P.vertices.toList 0).1

omit [IsStrictOrderedRing K] in
private theorem abs_x_le (P : PolygonInput K) (i : P.Index) : |(P.vertex i).x| ≤ P.maxAbsX := by
  apply (max_le_foldl P.vertices.toList 0).2
  exact Array.getElem_mem_toList i.isLt

/-- A concrete positive shear coefficient using a certified vertical gap. -/
def coefficient (P : PolygonInput K) (gap : K) : K := gap / (2 * P.maxAbsX + 1)

theorem coefficient_pos (P : PolygonInput K) {gap : K} (valid : P.HeightGap gap) :
    0 < P.coefficient gap := by
  apply div_pos valid.1
  have nonneg := P.maxAbsX_nonneg
  linarith

theorem tilt_lt_of_y_lt (P : PolygonInput K) {gap : K} (valid : P.HeightGap gap)
    {i j : P.Index} (ordered : (P.vertex i).y < (P.vertex j).y) :
    (tilt (P.coefficient gap) (P.vertex i)).y < (tilt (P.coefficient gap) (P.vertex j)).y := by
  have h := P.coefficient_pos valid
  have den : 0 < 2 * P.maxAbsX + 1 := by
    have nonneg := P.maxAbsX_nonneg
    linarith
  have scale : P.coefficient gap * (2 * P.maxAbsX + 1) = gap := by
    exact div_mul_cancel₀ gap den.ne'
  have displacement : (P.vertex i).x - (P.vertex j).x ≤ 2 * P.maxAbsX := by
    have a := (abs_le.mp (P.abs_x_le i)).2
    have b := (abs_le.mp (P.abs_x_le j)).1
    linarith
  have drift := mul_le_mul_of_nonneg_left displacement h.le
  have separation := valid.2 i j ordered
  simp only [tilt]
  rw [mul_add, mul_one] at scale
  rw [mul_sub] at drift
  linarith

/-- Every transformed comparison of vertex heights agrees exactly with the
lexicographic comparison on the original coordinates. -/
theorem tilt_lt_iff (P : PolygonInput K) {gap : K} (valid : P.HeightGap gap) (i j : P.Index) :
    (tilt (P.coefficient gap) (P.vertex i)).y < (tilt (P.coefficient gap) (P.vertex j)).y ↔
      heightLex (P.vertex i) (P.vertex j) := by
  unfold heightLex
  rcases lt_trichotomy (P.vertex i).y (P.vertex j).y with lower | tie | higher
  · exact iff_of_true (P.tilt_lt_of_y_lt valid lower) (Or.inl lower)
  · simp only [tilt, tie, lt_self_iff_false, true_and, false_or, add_lt_add_iff_left]
    exact mul_lt_mul_iff_of_pos_left (P.coefficient_pos valid)
  · exact iff_of_false (not_lt_of_gt (P.tilt_lt_of_y_lt valid higher)) (by
      rintro (h | ⟨eq, _⟩)
      · exact (lt_asymm higher) h
      · exact higher.ne eq.symm)

theorem tilt_heights (P : PolygonInput K) {gap : K} (valid : P.HeightGap gap) :
    Function.Injective fun i => (tilt (P.coefficient gap) (P.vertex i)).y := by
  intro i j same
  have ij := mt (P.tilt_lt_iff valid i j).mpr (not_lt_of_ge same.ge)
  have ji := mt (P.tilt_lt_iff valid j i).mpr (not_lt_of_ge same.le)
  have y : (P.vertex i).y = (P.vertex j).y :=
    le_antisymm (le_of_not_gt fun h => ji (Or.inl h)) (le_of_not_gt fun h => ij (Or.inl h))
  have x : (P.vertex i).x = (P.vertex j).x :=
    le_antisymm (le_of_not_gt fun h => ji (Or.inr ⟨y.symm, h⟩)) (le_of_not_gt fun h => ij (Or.inr ⟨y, h⟩))
  exact P.distinct (congrArg₂ Point.mk x y)

/-- Retain every input vertex ID and discharge the sweep's height promise
with the same concrete affine shear used by execution. -/
def sweepPolygon (P : PolygonInput K) {gap : K} (valid : P.HeightGap gap) : Polygon K where
  vertices := P.vertices.map (tilt (P.coefficient gap))
  atLeastThree := by simpa using P.atLeastThree
  heights := by
    intro i j same
    change ((P.vertices.map (tilt (P.coefficient gap)))[i.val]).y =
      ((P.vertices.map (tilt (P.coefficient gap)))[j.val]).y at same
    rw [Array.getElem_map, Array.getElem_map] at same
    have equal := (P.tilt_heights valid) (a₁ := i.cast (by simp)) (a₂ := j.cast (by simp)) same
    apply Fin.ext
    exact congrArg (fun k : P.Index => k.val) equal

@[simp] theorem sweepPolygon_size (P : PolygonInput K) {gap : K} (valid : P.HeightGap gap) :
    (P.sweepPolygon valid).vertices.size = P.vertices.size := Array.size_map

@[simp] theorem sweepPolygon_vertex (P : PolygonInput K) {gap : K} (valid : P.HeightGap gap)
    (i : (P.sweepPolygon valid).Index) :
    (P.sweepPolygon valid).vertex i = tilt (P.coefficient gap) (P.vertex (i.cast (P.sweepPolygon_size valid))) :=
  Array.getElem_map _ i.isLt

private def adjacentGap : List K → K
  | a :: b :: rest => if a < b then min (b - a) (adjacentGap (b :: rest)) else adjacentGap (b :: rest)
  | _ => 1

private theorem adjacentGap_pos (ys : List K) : 0 < adjacentGap ys := by
  match ys with
  | [] | [_] => exact zero_lt_one
  | a :: b :: rest =>
    have next := adjacentGap_pos (b :: rest)
    rw [adjacentGap]
    split
    · exact lt_min (sub_pos.mpr (by assumption)) next
    · exact next

private theorem adjacentGap_le (ys : List K) (sorted : ys.Pairwise (· ≤ ·))
    {a b : K} (ha : a ∈ ys) (hb : b ∈ ys) (strict : a < b) : adjacentGap ys ≤ b - a := by
  match ys with
  | [] => simp at ha
  | [u] =>
    have ea : a = u := List.mem_singleton.mp ha
    have eb : b = u := List.mem_singleton.mp hb
    exact ((ea.trans eb.symm).not_lt strict).elim
  | u :: v :: rest =>
    have head := (List.pairwise_cons.mp sorted).1
    have tail := (List.pairwise_cons.mp sorted).2
    have u_v := head v (by simp)
    rw [adjacentGap]
    have gapLeTail : (if u < v then min (v - u) (adjacentGap (v :: rest)) else adjacentGap (v :: rest)) ≤
        adjacentGap (v :: rest) := by
      split
      · exact min_le_right _ _
      · exact le_rfl
    rcases List.mem_cons.mp hb with equal | bTail
    · rw [equal] at strict
      rcases List.mem_cons.mp ha with same | aTail
      · rw [same] at strict
        exact (lt_irrefl _ strict).elim
      · exact (not_lt_of_ge (head a aTail) strict).elim
    rcases List.mem_cons.mp ha with equal | aTail
    · subst a
      by_cases h : u < v
      · rw [ite_eq_left h]
        have low : v ≤ b := by
          rcases List.mem_cons.mp bTail with same | bRest
          · exact same.ge
          · exact (List.pairwise_cons.mp tail).1 b bRest
        exact (min_le_left _ _).trans (sub_le_sub_right low u)
      · have eq : v = u := le_antisymm (le_of_not_gt h) u_v
        have smaller : adjacentGap (v :: rest) ≤ b - v :=
          adjacentGap_le (v :: rest) tail (by simp) bTail (by simpa only [eq] using strict)
        exact gapLeTail.trans (by simpa only [eq] using smaller)
    · exact gapLeTail.trans (adjacentGap_le (v :: rest) tail aTail bTail strict)
termination_by ys.length

/-- Find a valid height gap using a sorted copy of the input heights.
The vertex array stays in its original boundary order. -/
def sortedHeightGap (P : PolygonInput K) : K :=
  adjacentGap ((P.vertices.toList.map Point.y).mergeSort (fun a b => decide (a ≤ b)))

theorem sortedHeightGap_valid (P : PolygonInput K) : P.HeightGap P.sortedHeightGap := by
  let heightList := P.vertices.toList.map Point.y
  let sorted := heightList.mergeSort (fun a b => decide (a ≤ b))
  change 0 < adjacentGap sorted ∧ _
  refine ⟨adjacentGap_pos sorted, fun i j lt => ?_⟩
  have ordered : sorted.Pairwise (· ≤ ·) := by
    simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun (a b : K) => decide (a ≤ b))
      (fun a b c h h' => decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true h')))
      (fun a b => by simp [le_total a b]) heightList
  have included (k : P.Index) : (P.vertex k).y ∈ sorted := by
    apply (List.mergeSort_perm heightList _).mem_iff.mpr
    exact List.mem_map.mpr ⟨P.vertex k, Array.getElem_mem_toList k.isLt, rfl⟩
  exact adjacentGap_le sorted ordered (included i) (included j) lt

/-- A sweep input obtained by exact affine preprocessing. -/
def lexSweep (P : PolygonInput K) : Polygon K :=
  P.sweepPolygon P.sortedHeightGap_valid

end PolygonInput
end Seidel
