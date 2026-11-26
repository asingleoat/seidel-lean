import Seidel.HeightPerturbation
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Cast.Order

namespace Seidel.PolygonInput

private def maxDenominator (P : PolygonInput ℚ) : Nat :=
  P.vertices.toList.foldl (fun n p => max n p.y.den) 1

private theorem denominator_le_foldl (points : List (Point ℚ)) (start : Nat) :
    start ≤ points.foldl (fun n p => max n p.y.den) start ∧
      ∀ p ∈ points, p.y.den ≤ points.foldl (fun n p => max n p.y.den) start := by
  induction points generalizing start with
  | nil => simp
  | cons p points ih =>
    obtain ⟨head, tail⟩ := ih (max start p.y.den)
    refine ⟨(le_max_left _ _).trans head, ?_⟩
    intro q member
    rcases List.mem_cons.mp member with rfl | member
    · exact (le_max_right _ _).trans head
    · exact tail q member

private theorem one_le_maxDenominator (P : PolygonInput ℚ) : 1 ≤ P.maxDenominator :=
  (denominator_le_foldl P.vertices.toList 1).1

private theorem denominator_le (P : PolygonInput ℚ) (i : P.Index) : (P.vertex i).y.den ≤ P.maxDenominator :=
  (denominator_le_foldl P.vertices.toList 1).2 (P.vertex i) (Array.getElem_mem_toList i.isLt)

/-- With denominators bounded by `d`, any distinct rational heights are
separated by at least `1/d²`. This requires only one pass over the input. -/
def rationalHeightGap (P : PolygonInput ℚ) : ℚ := 1 / ((P.maxDenominator : ℚ) ^ 2)

private theorem rational_height_difference {a b : ℚ} {d : Nat} (pos : 0 < d)
    (ha : a.den ≤ d) (hb : b.den ≤ d) (ordered : a < b) :
    1 / (d : ℚ) ^ 2 ≤ b - a := by
  have ap : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
  have bp : (0 : ℚ) < b.den := by exact_mod_cast b.den_pos
  have big : (0 : ℚ) < d := by exact_mod_cast pos
  have num : 1 ≤ b.num * (a.den : Int) - a.num * (b.den : Int) := by
    have h := (Rat.lt_iff a b).mp ordered
    omega
  have castNum : (1 : ℚ) ≤ (b.num : ℚ) * (a.den : ℚ) - (a.num : ℚ) * (b.den : ℚ) := by
    exact_mod_cast num
  have den : ((a.den : ℚ) * (b.den : ℚ)) ≤ (d : ℚ) ^ 2 := by
    rw [pow_two]
    apply mul_le_mul (by exact_mod_cast ha) (by exact_mod_cast hb) bp.le big.le
  have difference : b - a =
      ((b.num : ℚ) * (a.den : ℚ) - (a.num : ℚ) * (b.den : ℚ)) / ((a.den : ℚ) * (b.den : ℚ)) := by
    have aValue : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have bValue : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    calc
      b - a = (b.num : ℚ) / (b.den : ℚ) - (a.num : ℚ) / (a.den : ℚ) := congrArg₂ (· - ·) bValue aValue
      _ = _ := by
        rw [div_sub_div _ _ bp.ne' ap.ne', mul_comm (b.den : ℚ) (a.num : ℚ),
          mul_comm (b.den : ℚ) (a.den : ℚ)]
  rw [difference]
  exact (one_div_le_one_div_of_le (mul_pos ap bp) den).trans
    (div_le_div_of_nonneg_right castNum (mul_nonneg ap.le bp.le))

theorem rationalHeightGap_valid (P : PolygonInput ℚ) : P.HeightGap P.rationalHeightGap := by
  have pos : 0 < P.maxDenominator := P.one_le_maxDenominator
  refine ⟨div_pos zero_lt_one (pow_pos (by exact_mod_cast pos) 2), fun i j h => ?_⟩
  exact rational_height_difference pos (P.denominator_le i) (P.denominator_le j) h

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Interpret rational input vertices as exact coordinates in an ordered field. -/
def ofRational (P : PolygonInput ℚ) : PolygonInput K where
  vertices := P.vertices.map (fun p => ⟨(p.x : K), (p.y : K)⟩)
  atLeastThree := by simpa using P.atLeastThree
  distinct := by
    intro i j order
    change (P.vertices.map (fun p => ⟨(p.x : K), (p.y : K)⟩ : Point ℚ → Point K))[i.val] =
      (P.vertices.map (fun p => ⟨(p.x : K), (p.y : K)⟩ : Point ℚ → Point K))[j.val] at order
    rw [Array.getElem_map, Array.getElem_map] at order
    apply Fin.ext
    have a := Rat.cast_inj (α := K).mp (congrArg Point.x order)
    have b := Rat.cast_inj (α := K).mp (congrArg Point.y order)
    have same := P.distinct (a₁ := ⟨i.val, by simpa using i.isLt⟩)
      (a₂ := ⟨j.val, by simpa using j.isLt⟩) (congrArg₂ Point.mk a b)
    exact congrArg (fun k : P.Index => k.val) same

@[simp] theorem ofRational_size (P : PolygonInput ℚ) :
    (P.ofRational (K := K)).vertices.size = P.vertices.size := Array.size_map

@[simp] theorem ofRational_vertex (P : PolygonInput ℚ) (i : (P.ofRational (K := K)).Index) :
    (P.ofRational (K := K)).vertex i = ⟨(P.vertex (i.cast P.ofRational_size)).x,
      (P.vertex (i.cast P.ofRational_size)).y⟩ :=
  Array.getElem_map _ i.isLt

theorem ofRational_heightGap (P : PolygonInput ℚ) :
    (P.ofRational (K := K)).HeightGap (P.rationalHeightGap : K) := by
  refine ⟨Rat.cast_pos.mpr P.rationalHeightGap_valid.1, fun i j ordered => ?_⟩
  simp only [ofRational_vertex] at ordered ⊢
  rw [← Rat.cast_sub, Rat.cast_le]
  exact P.rationalHeightGap_valid.2 (i.cast P.ofRational_size) (j.cast P.ofRational_size)
    (Rat.cast_lt.mp ordered)

/-- A linear-pass perturbation of rational input into an exact ordered field.
The denominator scan uses the input representation and needs no sort. -/
def rationalLexSweep (P : PolygonInput ℚ) : Polygon K :=
  P.ofRational.sweepPolygon P.ofRational_heightGap

end Seidel.PolygonInput
