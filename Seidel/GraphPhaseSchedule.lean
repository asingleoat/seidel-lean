import Seidel.PhaseSchedule

namespace Seidel

/-- Merge the singleton initial phase with the next chunk. Starting that
whole chunk at the root saves a complete boundary refresh after one edge. -/
def graphPhaseSizes (n : Nat) : List Nat :=
  match logarithmicPhaseSizes n with
  | a :: b :: rest => (a + b) :: rest
  | other => other

theorem graphPhaseSizes_sum (n : Nat) : (graphPhaseSizes n).sum = n := by
  have sum := logarithmicPhaseSizes_sum n
  unfold graphPhaseSizes
  split
  · rename_i parts
    rw [parts] at sum
    simpa [Nat.add_assoc] using sum
  · exact sum

theorem graphPhaseSizes_length_le (n : Nat) : (graphPhaseSizes n).length ≤ logStar2 n + 1 := by
  have length : (logarithmicPhaseSizes n).length ≤ logStar2 n + 1 := by
    by_cases zero : n = 0
    · simp [zero, logarithmicPhaseSizes]
    · exact (logarithmicPhaseSizes_length (Nat.pos_of_ne_zero zero)).le
  unfold graphPhaseSizes
  split <;> rename_i parts <;> simp [parts] at length ⊢ <;> omega

private theorem initial_budget (b : Nat) :
    phaseEndpointBudget 0 (1 + b) = phaseEndpointBudget 1 (1 + b) + 24 * (b : ℚ) + 1 := by
  unfold phaseEndpointBudget
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 1 + b)]
  have one : harmonic 1 = 1 := by norm_num [harmonic_succ, harmonic_zero, harmonic]
  have shift (i : Nat) : 24 * (harmonic i - harmonic 0) + 1 = (24 * (harmonic i - harmonic 1) + 1) + 24 := by
    rw [one, harmonic_zero]
    ring
  simp only [shift, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  simp [harmonic_zero, Nat.add_comm 1 b]
  ring

/-- Omitting the rank-one cache adds exactly 24 units to the previous
comparison allowance per remaining insertion in the first merged chunk.
Every subsequent phase keeps its original endpoint budget. -/
theorem graphPhaseSizes_budget (n : Nat) (p : Nat × Nat) (hp : p ∈ phaseIntervals 0 (graphPhaseSizes n)) :
    phaseEndpointBudget p.1 p.2 ≤ (98 * n : Nat) := by
  have original := logarithmicPhaseSizes_budget n
  unfold graphPhaseSizes at hp
  split at hp <;> rename_i form
  · rename_i a b rest
    have first : a = 1 := by
      by_cases zero : n = 0
      · simp [logarithmicPhaseSizes, zero] at form
      · exact (List.cons.inj (by simpa [logarithmicPhaseSizes, zero] using form)).1.symm
    subst a
    rw [form] at original
    simp only [phaseIntervals, Nat.zero_add, List.mem_cons] at hp original
    rcases hp with rfl | later
    · have size := logarithmicPhaseSizes_sum n
      rw [form, List.sum_cons, List.sum_cons] at size
      have small : (b : ℚ) + 1 ≤ n := by exact_mod_cast (by omega : b + 1 ≤ n)
      have cap := original (1, 1 + b) (Or.inr (Or.inl rfl))
      simp only [initial_budget, Nat.cast_mul, Nat.cast_ofNat] at cap ⊢
      linarith
    · have cap := original p (Or.inr (Or.inr later))
      exact cap.trans (by exact_mod_cast (Nat.mul_le_mul_right n (by decide : 73 ≤ 98)))
  · have cap := original p (by simpa [form] using hp)
    exact cap.trans (by exact_mod_cast (Nat.mul_le_mul_right n (by decide : 73 ≤ 98)))

end Seidel
