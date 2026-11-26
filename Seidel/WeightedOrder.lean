import Seidel.UniformOrder
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.FieldSimp

namespace Seidel

open scoped BigOperators

/-- Insertion ranks are one-based. A last-edge sum bound at rank `i`
gets divided by `i` when averaging over all ways to choose that edge. -/
def rankBudget (limit : Nat → Nat) (n : Nat) : ℚ :=
  ∑ i ∈ Finset.range n, (limit (i + 1) : ℚ) / ((i + 1 : Nat) : ℚ)

theorem rankBudget_const (limit n : Nat) :
    rankBudget (fun _ => limit) n = (limit : ℚ) * harmonic n := by
  simp [rankBudget, harmonic, div_eq_mul_inv, Finset.mul_sum]

/-- Discarding the first `start` insertion ranks leaves the difference
of the two harmonic numbers in the backward-analysis budget. -/
theorem rankBudget_after_const (bound start finish : Nat) (le : start ≤ finish) :
    rankBudget (fun rank => if start < rank then bound else 0) finish =
      (bound : ℚ) * (harmonic finish - harmonic start) := by
  have advance (limit : Nat → Nat) (n : Nat) :
      rankBudget limit (n + 1) = rankBudget limit n + (limit (n + 1) : ℚ) / ((n + 1 : Nat) : ℚ) := by
    simp [rankBudget, Finset.sum_range_succ]
  induction finish, le using Nat.le_induction with
  | base =>
    rw [sub_self, mul_zero, rankBudget]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : ¬ start < i + 1 := by have := Finset.mem_range.mp hi; omega
    simp [hi']
  | succ n hn ih =>
    rw [advance, ih, harmonic_succ, ite_eq_left (Nat.lt_succ_of_le hn)]
    ring

variable {α : Type} [DecidableEq α]

/-- A charge restricted to insertion ranks after a saved search result. -/
def chargeAfterRank (start : Nat) (charge : Finset α → α → Nat) (s : Finset α) (e : α) : Nat :=
  if start < s.card then charge s e else 0

private theorem reverseCharges_zero_afterRank (charge : Finset α → α → Nat) (start : Nat) (order : List α)
    (short : order.length ≤ start) : reverseCharges (chargeAfterRank start charge) order = 0 := by
  induction order with
  | nil => rfl
  | cons e rest ih =>
    have card := List.toFinset_card_le (e :: rest)
    have notLater : ¬ start < (e :: rest).toFinset.card := not_lt_of_ge (card.trans short)
    rw [reverseCharges, chargeAfterRank, ite_eq_right notLater, ih (Nat.le_of_succ_le short), Nat.add_zero]

/-- In reverse insertion order, split off the earlier charges exactly.
On a distinct order the size of the prefix set is its insertion rank. -/
theorem reverseCharges_afterRank_append (charge : Finset α → α → Nat) (recent old : List α)
    (distinct : (recent ++ old).Nodup) :
    reverseCharges charge (recent ++ old) =
      reverseCharges (chargeAfterRank old.length charge) (recent ++ old) + reverseCharges charge old := by
  induction recent with
  | nil => simp [reverseCharges_zero_afterRank charge old.length old le_rfl]
  | cons e rest ih =>
    have headLater : old.length < (e :: (rest ++ old)).toFinset.card := by
      rw [List.toFinset_card_of_nodup (show (e :: (rest ++ old)).Nodup from distinct)]
      simp only [List.length_cons, List.length_append]
      omega
    simp only [List.cons_append, reverseCharges, chargeAfterRank, ite_eq_left headLater,
      ih (List.nodup_cons.mp distinct).2, Nat.add_assoc]

/-- Uniform permutations convert fixed-prefix last-edge charge sums into a
rank-by-rank expected budget. The factorial is the number of equiprobable
orders, including the one empty order. -/
theorem sum_reverseCharges_le_rankBudget (edges : Finset α) (charge : Finset α → α → Nat)
    (limit : Nat → Nat) (bound : ∀ s ⊆ edges, ∑ e ∈ s, charge s e ≤ limit s.card) :
    ((edges.toList.permutations.map (reverseCharges charge)).sum : ℚ) ≤
      rankBudget limit edges.card * edges.card.factorial := by
  induction edges using Finset.strongInductionOn with
  | _ edges ih =>
    by_cases empty : edges = ∅
    · subst edges
      simp [reverseCharges, List.permutations_nil, rankBudget]
    have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    let n := edges.card
    let factor := (n - 1).factorial
    let childCost (e : α) := ((edges.erase e).toList.permutations.map (reverseCharges charge)).sum
    rw [sum_reverseCharges_by_last edges nonempty charge]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    change (factor : ℚ) * (∑ e ∈ edges, (charge edges e : ℚ)) + ∑ e ∈ edges, (childCost e : ℚ) ≤
      rankBudget limit n * n.factorial
    have topCost : (∑ e ∈ edges, (charge edges e : ℚ)) ≤ (limit n : ℚ) := by
      rw [← Nat.cast_sum, Nat.cast_le]
      exact bound edges (Finset.Subset.refl _)
    have topBound := mul_le_mul_of_nonneg_left topCost (Nat.cast_nonneg (α := ℚ) factor)
    have childBound (e : α) (mem : e ∈ edges) :
        (childCost e : ℚ) ≤ rankBudget limit (n - 1) * factor := by
      have h := ih (edges.erase e) (Finset.erase_ssubset mem)
        (fun s contained => bound s (contained.trans (Finset.erase_subset _ _)))
      simpa [childCost, n, factor, Finset.card_erase_of_mem mem] using h
    have children : (∑ e ∈ edges, (childCost e : ℚ)) ≤
        ∑ _e ∈ edges, rankBudget limit (n - 1) * factor := Finset.sum_le_sum childBound
    have constant : (∑ _e ∈ edges, rankBudget limit (n - 1) * (factor : ℚ)) =
        (n : ℚ) * (rankBudget limit (n - 1) * factor) := by
      simp only [Finset.sum_const, nsmul_eq_mul, n]
    rw [constant] at children
    apply (add_le_add topBound children).trans
    have nextCard : n - 1 + 1 = n := by have := nonempty.card_pos; change 0 < n at this; omega
    have factorial : n.factorial = n * factor := by
      unfold factor
      simpa only [nextCard] using Nat.factorial_succ (n - 1)
    have oneMore : rankBudget limit n = rankBudget limit (n - 1) + (limit n : ℚ) / n := by
      have recurrence (i : Nat) : rankBudget limit (i + 1) =
          rankBudget limit i + (limit (i + 1) : ℚ) / ((i + 1 : Nat) : ℚ) := by
        simp [rankBudget, Finset.sum_range_succ]
      simpa only [nextCard] using recurrence (n - 1)
    have ne : (n : ℚ) ≠ 0 := by exact_mod_cast nonempty.card_pos.ne'
    apply le_of_eq
    rw [oneMore, factorial]
    push_cast
    field_simp [ne]
    ring

/-- Accumulate insertion costs that may depend on the full ordering of
the already inserted edges. -/
def reverseStepCost (step : α → List α → Nat) : List α → Nat
  | [] => 0
  | e :: rest => step e rest + reverseStepCost step rest

omit [DecidableEq α] in
/-- The same ordered step charges, indexed by predecessor count in forward order. -/
theorem reverseStepCost_byRank (step : α → List α → Nat) (order : List α) :
    reverseStepCost step order.reverse = ∑ rank ∈ Finset.range order.length,
      (order[rank]?.map (fun e => step e (order.take rank).reverse)).getD 0 := by
  induction order using List.reverseRecOn with
  | nil => simp [reverseStepCost]
  | append_singleton past next ih =>
    have earlier : (∑ rank ∈ Finset.range past.length,
        ((past ++ [next])[rank]?.map (fun e => step e ((past ++ [next]).take rank).reverse)).getD 0) =
        ∑ rank ∈ Finset.range past.length,
          (past[rank]?.map (fun e => step e (past.take rank).reverse)).getD 0 := by
      apply Finset.sum_congr rfl
      intro rank mem
      have lt := Finset.mem_range.mp mem
      simp [List.getElem?_append_left lt, List.take_append_of_le_length lt.le]
    simp [List.reverse_append, reverseStepCost, Finset.sum_range_succ, earlier, ih, Nat.add_comm]

/-- Condition on each set of predecessors and the next inserted item.
An expected bound at each possible prefix length can then be summed over
the complete uniform insertion order. -/
theorem sum_reverseStepCost_le (edges : Finset α) (step : α → List α → Nat)
    (limit : Nat → ℚ)
    (conditional : ∀ s ⊆ edges, ∀ e ∈ s,
      (((s.erase e).toList.permutations.map (step e)).sum : ℚ) ≤
        limit (s.card - 1) * (s.card - 1).factorial) :
    ((edges.toList.permutations.map (reverseStepCost step)).sum : ℚ) ≤
      (∑ i ∈ Finset.range edges.card, limit i) * edges.card.factorial := by
  induction edges using Finset.strongInductionOn with
  | _ edges ih =>
    by_cases empty : edges = ∅
    · subst edges
      simp [reverseStepCost, List.permutations_nil]
    have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    let n := edges.card
    let factor := (n - 1).factorial
    let previous := ∑ i ∈ Finset.range (n - 1), limit i
    rw [sum_reverseOrders_by_last edges nonempty (reverseStepCost step), Nat.cast_sum]
    have block (e : α) (member : e ∈ edges) :
        (((edges.erase e).toList.permutations.map (fun rest => reverseStepCost step (e :: rest))).sum : ℚ) ≤
          (previous + limit (n - 1)) * factor := by
      have stepBound := conditional edges (Finset.Subset.refl _) e member
      have remaining := ih (edges.erase e) (Finset.erase_ssubset member)
        (fun s included => conditional s (included.trans (Finset.erase_subset _ _)))
      have tailBound : (((edges.erase e).toList.permutations.map (reverseStepCost step)).sum : ℚ) ≤
          previous * factor := by
        simpa [previous, factor, n, Finset.card_erase_of_mem member] using remaining
      rw [show (fun rest => reverseStepCost step (e :: rest)) =
        (fun rest => step e rest + reverseStepCost step rest) from rfl, List.sum_map_add, Nat.cast_add, add_mul]
      exact add_le_add stepBound tailBound |>.trans_eq (add_comm _ _)
    apply (Finset.sum_le_sum block).trans
    have nextCard : n - 1 + 1 = n := by have := nonempty.card_pos; change 0 < n at this; omega
    have len : (∑ i ∈ Finset.range edges.card, limit i) = previous + limit (n - 1) := by
      change (∑ i ∈ Finset.range n, limit i) = _
      conv_lhs => rw [← nextCard, Finset.sum_range_succ]
    have factorial : edges.card.factorial = n * factor := by
      unfold factor
      simpa only [nextCard] using Nat.factorial_succ (n - 1)
    rw [Finset.sum_const, nsmul_eq_mul, len, factorial, Nat.cast_mul]
    apply le_of_eq
    change (n : ℚ) * ((previous + limit (n - 1)) * factor) = _
    ring

end Seidel
