import Mathlib.NumberTheory.Harmonic.Bounds

namespace Seidel

open scoped BigOperators

private theorem log2_decreases {n : Nat} (h : 1 < n) : n.log2 < n :=
  Nat.lt_two_pow_self.trans_le (Nat.log2_self_le (by omega))

private theorem log2_positive {n : Nat} (h : 1 < n) : 0 < n.log2 :=
  (Nat.le_log2 (by omega)).mpr (show 2 ≤ n from h)

/-- The number of times the integer binary logarithm must be applied to
reach one or zero. -/
def logStar2 (n : Nat) : Nat :=
  if h : 1 < n then logStar2 n.log2 + 1 else 0
termination_by n
decreasing_by exact log2_decreases h

/-- Height-zero binary tower is one. This gives the usual real-log
threshold definition of iterated binary logarithm. -/
def binaryTower : Nat → Nat
  | 0 => 1
  | h + 1 => 2 ^ binaryTower h

/-- The integer iteration used by the schedule takes no more steps than
the binary tower definition of iterated logarithm. -/
theorem logStar2_le_of_le_tower {n height : Nat} (fits : n ≤ binaryTower height) : logStar2 n ≤ height := by
  induction height generalizing n with
  | zero =>
    have small : ¬ 1 < n := by simpa [binaryTower] using fits
    rw [logStar2, dite_eq_right small]
  | succ h ih =>
    by_cases more : 1 < n
    · have le : n.log2 ≤ binaryTower h := by
        apply Nat.le_of_lt_succ
        apply (Nat.log2_lt (by omega)).mpr
        exact fits.trans_lt (by simp [binaryTower, Nat.pow_succ])
      rw [logStar2, dite_eq_left more]
      exact Nat.succ_le_succ (ih le)
    · rw [logStar2, dite_eq_right more]
      omega

/- After rank `n / d`, move to `n / log2 d`. -/
private def sizesFrom (n d : Nat) : List Nat :=
  if _h : 1 < d then
    let next := d.log2
    (n / next - n / d) :: sizesFrom n next
  else []
termination_by d
decreasing_by exact log2_decreases _h

/-- Insert one edge to reach rank `n / n`, then use the integer logarithmic
denominators down to one. The sizes telescope to the input length. -/
def logarithmicPhaseSizes (n : Nat) : List Nat :=
  if n = 0 then [] else 1 :: sizesFrom n n

private theorem sizesFrom_length (n d : Nat) : (sizesFrom n d).length = logStar2 d := by
  by_cases h : 1 < d
  · rw [sizesFrom, logStar2, dite_eq_left h, dite_eq_left h]
    simp only [List.length_cons, sizesFrom_length n d.log2]
  · rw [sizesFrom, logStar2, dite_eq_right h, dite_eq_right h]
    rfl
termination_by d
decreasing_by exact log2_decreases h

private theorem nextRank_le (n d : Nat) (h : 1 < d) : n / d ≤ n / d.log2 :=
  Nat.div_le_div_left (log2_decreases h).le (log2_positive h)

private theorem sizesFrom_sum (n d : Nat) (positive : 0 < d) : (sizesFrom n d).sum = n - n / d := by
  by_cases h : 1 < d
  · rw [sizesFrom, dite_eq_left h]
    simp only [List.sum_cons, sizesFrom_sum n d.log2 (log2_positive h)]
    have between := nextRank_le n d h
    have bounded := Nat.div_le_self n d.log2
    omega
  · have one : d = 1 := by omega
    subst d
    rw [sizesFrom]
    simp
termination_by d
decreasing_by exact log2_decreases h

theorem logarithmicPhaseSizes_sum (n : Nat) : (logarithmicPhaseSizes n).sum = n := by
  by_cases h : n = 0
  · simp [logarithmicPhaseSizes, h]
  · rw [logarithmicPhaseSizes, ite_eq_right h, List.sum_cons, sizesFrom_sum n n (Nat.pos_of_ne_zero h), Nat.div_self (Nat.pos_of_ne_zero h)]
    omega

theorem logarithmicPhaseSizes_length {n : Nat} (positive : 0 < n) :
    (logarithmicPhaseSizes n).length = logStar2 n + 1 := by
  simp [logarithmicPhaseSizes, positive.ne', sizesFrom_length]

/-- The half-open intervals of predecessor counts for the successive
phases, starting at a given number of already inserted edges. -/
def phaseIntervals (start : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | size :: rest => (start, start + size) :: phaseIntervals (start + size) rest

@[simp] theorem phaseIntervals_length (start : Nat) (sizes : List Nat) :
    (phaseIntervals start sizes).length = sizes.length := by
  induction sizes generalizing start with
  | nil => rfl
  | cons size rest ih => simp [phaseIntervals, ih]

theorem phaseIntervals_between (start : Nat) (sizes : List Nat) :
    ∀ p ∈ phaseIntervals start sizes, start ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ start + sizes.sum := by
  induction sizes generalizing start with
  | nil => simp [phaseIntervals]
  | cons size sizes ih =>
    intro p member
    rw [phaseIntervals, List.mem_cons] at member
    rcases member with rfl | rest
    · simp
    · obtain ⟨lo, monotone, hi⟩ := ih (start + size) p rest
      exact ⟨by omega, monotone, by simp only [List.sum_cons]; omega⟩

/-- The comparison budget from conditioning on the set of predecessors
and the next edge at each rank in a phase. -/
def phaseEndpointBudget (start finish : Nat) : ℚ :=
  ∑ m ∈ Finset.Ico start finish, (24 * (harmonic m - harmonic start) + 1)

private theorem harmonic_monotone : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

private theorem harmonic_next_rank (n d : Nat) (more : 1 < d) (fits : d ≤ n) :
    harmonic (n / d.log2) - harmonic (n / d) ≤ (3 * d.log2 : ℕ) := by
  let a := n / d
  let b := n / d.log2
  have dp : 0 < d := by omega
  have kp := log2_positive more
  have aPos : 0 < a := Nat.div_pos fits dp
  have bPos : 0 < b := aPos.trans_le (nextRank_le n d more)
  have aUpper : n < (a + 1) * d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self a)
  have bLower : b ≤ n := Nat.div_le_self n d.log2
  have ratio : (b : ℝ) / ((a : ℝ) + 1) ≤ d := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_mul]
    exact_mod_cast (bLower.trans aUpper.le)
  have aReal : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have bReal : (0 : ℝ) < b := by exact_mod_cast bPos
  have powLt : (d : ℝ) < (2 : ℝ) ^ (d.log2 + 1) := by exact_mod_cast (Nat.lt_log2_self (n := d))
  have logBound : Real.log d ≤ (d.log2 : ℝ) + 1 := by
    have step := Real.log_le_log (by exact_mod_cast dp) powLt.le
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at step
    exact step.trans (mul_le_of_le_one_right (by positivity) (by
      have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
      linarith))
  have harmonicBound : ((harmonic b - harmonic a : ℚ) : ℝ) ≤ (3 * (d.log2 : ℝ)) := by
    rw [Rat.cast_sub]
    calc
      _ ≤ (1 + Real.log b) - Real.log ((a : ℝ) + 1) := by
        have lower := log_add_one_le_harmonic a
        push_cast at lower
        exact sub_le_sub (harmonic_le_one_add_log b) lower
      _ = 1 + Real.log ((b : ℝ) / ((a : ℝ) + 1)) := by
        rw [Real.log_div bReal.ne' aReal.ne']
        ring
      _ ≤ 1 + Real.log d := add_le_add le_rfl (Real.log_le_log (div_pos bReal aReal) ratio)
      _ ≤ _ := by
        have one : (1 : ℝ) ≤ d.log2 := by exact_mod_cast kp
        linarith
  exact_mod_cast harmonicBound

private theorem phaseBudget_next_rank (n d : Nat) (more : 1 < d) (fits : d ≤ n) :
    phaseEndpointBudget (n / d) (n / d.log2) ≤ (73 * n : ℕ) := by
  let a := n / d
  let b := n / d.log2
  let k := d.log2
  have denom := log2_positive more
  have span := harmonic_next_rank n d more fits
  have bound (m : Nat) (mem : m ∈ Finset.Ico a b) : 24 * (harmonic m - harmonic a) + 1 ≤ (73 * (k : ℚ)) := by
    have mono := harmonic_monotone (Finset.mem_Ico.mp mem).2.le
    have one : (1 : ℚ) ≤ k := by exact_mod_cast denom
    push_cast at span
    change harmonic b - harmonic a ≤ 3 * (k : ℚ) at span
    linarith
  unfold phaseEndpointBudget
  change (∑ m ∈ Finset.Ico a b, (24 * (harmonic m - harmonic a) + 1)) ≤ _
  calc
    _ ≤ ∑ _m ∈ Finset.Ico a b, (73 * (k : ℚ)) := Finset.sum_le_sum bound
    _ = ((b - a : Nat) : ℚ) * (73 * (k : ℚ)) := by simp [Nat.card_Ico, nsmul_eq_mul]
    _ ≤ _ := by
      have mult : (b - a) * k ≤ n := (Nat.mul_le_mul_right k (Nat.sub_le b a)).trans (Nat.div_mul_le_self _ _)
      have cast : ((b - a : Nat) : ℚ) * (k : ℚ) ≤ n := by exact_mod_cast mult
      push_cast
      linarith

private theorem sizesFrom_budget (n d : Nat) (fits : d ≤ n) :
    ∀ p ∈ phaseIntervals (n / d) (sizesFrom n d), phaseEndpointBudget p.1 p.2 ≤ (73 * n : ℕ) := by
  by_cases h : 1 < d
  · have reaches : n / d + (n / d.log2 - n / d) = n / d.log2 :=
      Nat.add_sub_of_le (nextRank_le n d h)
    rw [sizesFrom, dite_eq_left h, phaseIntervals, reaches]
    intro p mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact phaseBudget_next_rank n d h fits
    · exact sizesFrom_budget n d.log2 ((log2_decreases h).le.trans fits) _ tail
  · rw [sizesFrom, dite_eq_right h, phaseIntervals]
    simp
termination_by d
decreasing_by exact log2_decreases h

/-- Every phase in the executable logarithmic schedule has a linear
endpoint comparison budget, even with all integer rank rounding. -/
theorem logarithmicPhaseSizes_budget (n : Nat) :
    ∀ p ∈ phaseIntervals 0 (logarithmicPhaseSizes n), phaseEndpointBudget p.1 p.2 ≤ (73 * n : ℕ) := by
  by_cases empty : n = 0
  · simp [logarithmicPhaseSizes, empty, phaseIntervals]
  · have pos := Nat.pos_of_ne_zero empty
    rw [logarithmicPhaseSizes, ite_eq_right empty, phaseIntervals, Nat.zero_add]
    intro p mem
    rcases List.mem_cons.mp mem with rfl | tail
    · have one : (1 : ℚ) ≤ n := by exact_mod_cast pos
      have facts : Finset.Ico (0 : Nat) 1 = {0} := by decide
      simp [phaseEndpointBudget, facts]
      linarith
    · have same : n / n = 1 := Nat.div_self pos
      exact sizesFrom_budget n n le_rfl p (by simpa only [same] using tail)

/-- Comparison budgets sum to at most `73n` times the number of
logarithmic phases. -/
theorem logarithmicPhaseSizes_total_budget (n : Nat) :
    ((phaseIntervals 0 (logarithmicPhaseSizes n)).map (fun p => phaseEndpointBudget p.1 p.2)).sum ≤
      (73 * (n : ℚ)) * (logStar2 n + 1 : Nat) := by
  by_cases empty : n = 0
  · simp [logarithmicPhaseSizes, phaseIntervals, empty]
  · let phases := phaseIntervals 0 (logarithmicPhaseSizes n)
    have each (p : Nat × Nat) (mem : p ∈ phases) : phaseEndpointBudget p.1 p.2 ≤ 73 * (n : ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using logarithmicPhaseSizes_budget n p mem
    apply (List.sum_le_sum (g := Function.const _ (73 * (n : ℚ))) each).trans_eq
    rw [List.map_const, List.sum_replicate, nsmul_eq_mul]
    simp [phases, logarithmicPhaseSizes_length (Nat.pos_of_ne_zero empty), mul_comm]

end Seidel
