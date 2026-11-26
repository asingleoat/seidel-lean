import Seidel.LogBounds
import Seidel.ThreadCost

namespace Seidel.LinkedMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Sum of the charged endpoint decisions, threaded rows and per-edge setup
of a root-based run. Weights allow each group to represent a fixed number
of operations. Both counters follow the ordinary root-based updates. -/
def rootWork (decision row setup : Nat) (commands : List (Insertion K)) : Nat :=
  let endpoint := (((empty : LinkedMap K).insertAllWithEndpointCost commands).map Prod.snd).getD 0
  let rows := (((empty : LinkedMap K).insertAllWithThreadCount commands).map Prod.snd).getD 0
  decision * endpoint + row * rows + setup * commands.length

private theorem sum_weighted {α : Type} (xs : List α) (f g : α → Nat) (a b c : Nat) :
    (xs.map (fun x => a * f x + b * g x + c)).sum =
      a * (xs.map f).sum + b * (xs.map g).sum + c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_add]; omega

/-- Under a uniform permutation of a fixed admissible input, the charged
root construction work has an explicit linear-logarithmic bound for
every choice of fixed decision, row and per-edge weights. -/
theorem uniform_rootWork_log_le [DecidableEq (Segment K)] (input : Finset (Segment K))
    (nc : NonCrossingPrefix input.toList) (heights : DistinctVertexHeights input.toList)
    (annotate : List (Segment K) → List (Insertion K)) (valid : CorrectAnnotator input annotate)
    (decision row setup : Nat) :
    ((((input.toList.permutations.map (fun order => rootWork decision row setup (annotate order.reverse))).sum : ℚ) /
      input.card.factorial : ℚ) : ℝ) ≤ (input.card : ℝ) *
        (decision * (25 + 24 * Real.log input.card) + 5 * row + setup) := by
  let orders := input.toList.permutations
  let endpoint (o : List (Segment K)) :=
    (((empty : LinkedMap K).insertAllWithEndpointCost (annotate o.reverse)).map Prod.snd).getD 0
  let rows (o : List (Segment K)) :=
    (((empty : LinkedMap K).insertAllWithThreadCount (annotate o.reverse)).map Prod.snd).getD 0
  have scheduleLength (o : List (Segment K)) (mem : o ∈ orders) : (annotate o.reverse).length = input.card := by
    have p := List.mem_permutations.mp mem
    obtain ⟨matching, _⟩ := valid o.reverse (List.nodup_reverse.mpr (p.nodup_iff.mpr input.nodup_toList))
      (fun s hs => Finset.mem_toList.mp (p.mem_iff.mp (List.mem_reverse.mp hs)))
    simpa [p.length_eq] using congrArg List.length matching
  have ordersLength : orders.length = input.card.factorial := by simp [orders, List.length_permutations]
  have rewrite : orders.map (fun o => rootWork decision row setup (annotate o.reverse)) =
      orders.map (fun o => decision * endpoint o + row * rows o + setup * input.card) := by
    apply List.map_congr_left
    intro o mem
    simp only [rootWork, scheduleLength o mem, endpoint, rows]
  have endpointBound : (((((orders.map endpoint).sum : ℕ) : ℚ) / input.card.factorial : ℚ) : ℝ) ≤
      (input.card : ℝ) * (25 + 24 * Real.log input.card) :=
    uniform_forwardEndpointCost_log_le input nc heights annotate valid
  have rowsBound : (((((orders.map rows).sum : ℕ) : ℚ) / input.card.factorial : ℚ) : ℝ) ≤
      (5 : ℝ) * input.card := by
    exact_mod_cast (uniform_forwardThreadCount_le input nc heights annotate valid).2
  change (((((orders.map _).sum : ℕ) : ℚ) / input.card.factorial : ℚ) : ℝ) ≤ _
  rw [rewrite, sum_weighted, ordersLength]
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_mul, Nat.cast_add, Nat.cast_mul]
    at endpointBound rowsBound ⊢
  have nonzero : (input.card.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero input.card
  calc
    _ = (decision : ℝ) * ((orders.map endpoint).sum / (input.card.factorial : ℝ)) +
          (row : ℝ) * ((orders.map rows).sum / (input.card.factorial : ℝ)) +
          (setup : ℝ) * input.card := by field_simp
    _ ≤ (decision : ℝ) * ((input.card : ℝ) * (25 + 24 * Real.log input.card)) +
          row * (5 * (input.card : ℝ)) + setup * input.card :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left endpointBound (Nat.cast_nonneg decision))
        (mul_le_mul_of_nonneg_left rowsBound (Nat.cast_nonneg row))) le_rfl
    _ = _ := by ring

end Seidel.LinkedMap
