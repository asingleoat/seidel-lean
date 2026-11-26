import Seidel.EndpointCost
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Seidel

open scoped BigOperators

/-- The finite harmonic budget used for root endpoint searches is at most
`n * (25 + 24 * log n)`. This bound is zero for the empty input. -/
theorem endpoint_harmonic_budget_le (n : Nat) :
    ((∑ i ∈ Finset.range n, (24 * harmonic i + 1) : ℚ) : ℝ) ≤
      (n : ℝ) * (25 + 24 * Real.log n) := by
  have each (i : Nat) (mem : i ∈ Finset.range n) : (harmonic i : ℝ) ≤ 1 + Real.log n := by
    by_cases zero : i = 0
    · subst i
      have pos : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp mem)
      have lg := Real.log_nonneg pos
      simp only [harmonic_zero, Rat.cast_zero]
      exact add_nonneg zero_le_one lg
    · have pos : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero zero
      have le : (i : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp mem).le
      exact (harmonic_le_one_add_log i).trans (add_le_add le_rfl (Real.log_le_log pos le))
  rw [Rat.cast_sum]
  have arithmetic : (24 : ℝ) * (1 + Real.log n) + 1 = 25 + 24 * Real.log n := by ring
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (25 + 24 * Real.log n) := Finset.sum_le_sum (fun i hi => by
      push_cast
      rw [← arithmetic]
      exact add_le_add (mul_le_mul_of_nonneg_left (each i hi) (by norm_num)) le_rfl)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

namespace LinkedMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Explicit logarithmic bound for the endpoint-search decisions of the
root-based builder, with a uniform permutation of the fixed input. -/
theorem uniform_forwardEndpointCost_log_le [DecidableEq (Segment K)] (input : Finset (Segment K))
    (nc : NonCrossingPrefix input.toList) (heights : DistinctVertexHeights input.toList)
    (annotate : List (Segment K) → List (Insertion K)) (valid : CorrectAnnotator input annotate) :
    let count (order : List (Segment K)) :=
      (((empty : LinkedMap K).insertAllWithEndpointCost (annotate order.reverse)).map Prod.snd).getD 0
    (((input.toList.permutations.map count).sum : ℚ) / input.card.factorial : ℚ) ≤
      (input.card : ℝ) * (25 + 24 * Real.log input.card) := by
  have harmonicBound := (uniform_forwardEndpointCost_le input nc heights annotate valid).2
  exact (Rat.cast_le.mpr harmonicBound).trans (endpoint_harmonic_budget_le input.card)

end LinkedMap

end Seidel
