import Seidel.BackwardCrossings
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Permutation
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Seidel

open scoped BigOperators

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
/-- Reversing all orders preserves the uniform permutation ensemble. -/
theorem permutations_reversed (xs : List α) (distinct : xs.Nodup) :
    (xs.permutations.map List.reverse).Perm xs.permutations := by
  have unique := List.nodup_permutations xs distinct
  apply (List.perm_ext_iff_of_nodup (unique.map List.reverse_injective) unique).mpr
  intro order
  constructor
  · intro inMap
    obtain ⟨o, inOrders, eq⟩ := List.mem_map.mp inMap
    rw [← eq]
    exact List.mem_permutations.mpr ((List.reverse_perm o).trans (List.mem_permutations.mp inOrders))
  · intro h
    exact List.mem_map.mpr ⟨order.reverse,
      List.mem_permutations.mpr ((List.reverse_perm order).trans (List.mem_permutations.mp h)), List.reverse_reverse _⟩

theorem reverseOrder_cons_iff {prefixSet : Finset α} {last : α} {rest : List α} :
    (last :: rest).Perm prefixSet.toList ↔ last ∈ prefixSet ∧ rest.Perm (prefixSet.erase last).toList := by
  constructor
  · intro order
    have distinct := order.nodup_iff.mpr prefixSet.nodup_toList
    refine ⟨Finset.mem_toList.mp (order.mem_iff.mp (by simp)), ?_⟩
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mp distinct).2 (Finset.nodup_toList _)).mpr
    intro x
    simp only [Finset.mem_toList, Finset.mem_erase]
    constructor
    · intro mem
      exact ⟨fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ mem),
        Finset.mem_toList.mp (order.mem_iff.mp (List.mem_cons_of_mem _ mem))⟩
    · rintro ⟨ne, mem⟩
      exact (List.mem_cons.mp (order.mem_iff.mpr (Finset.mem_toList.mpr mem))).resolve_left ne
  · rintro ⟨member, tail⟩
    have untouched : last ∉ rest := fun h =>
      (Finset.mem_erase.mp (Finset.mem_toList.mp (tail.mem_iff.mp h))).1 rfl
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨untouched,
      tail.nodup_iff.mpr (Finset.nodup_toList _)⟩) prefixSet.nodup_toList).mpr
    intro x
    simp only [List.mem_cons, tail.mem_iff, Finset.mem_toList, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, mem⟩)
      · exact member
      · exact mem
    · intro mem
      by_cases same : x = last
      · exact Or.inl same
      · exact Or.inr ⟨same, mem⟩

/-- Group all reverse insertion orders of a nonempty prefix by the last
inserted edge. Each full order occurs exactly once in the resulting list. -/
theorem reverseOrders_group_last (prefixSet : Finset α) (nonempty : prefixSet.Nonempty) :
    (prefixSet.toList.permutations).Perm
      (prefixSet.toList.flatMap fun e => ((prefixSet.erase e).toList.permutations).map (e :: ·)) := by
  let block (e : α) := ((prefixSet.erase e).toList.permutations).map (e :: ·)
  have unique : (prefixSet.toList.flatMap block).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun e _ => (List.nodup_permutations _ (Finset.nodup_toList _)).map
      (fun _ _ eq => (List.cons.inj eq).2), ?_⟩
    apply prefixSet.nodup_toList.pairwise_of_forall_ne
    intro e _ f _ other
    rw [Function.onFun, List.disjoint_left]
    intro ord inE inF
    obtain ⟨xs, _, rfl⟩ := List.mem_map.mp inE
    obtain ⟨ys, _, eq⟩ := List.mem_map.mp inF
    exact other (List.cons.inj eq).1.symm
  apply (List.perm_ext_iff_of_nodup (List.nodup_permutations _ prefixSet.nodup_toList) unique).mpr
  intro order
  cases order with
  | nil =>
    have notNil : ¬ ([] : List α).Perm prefixSet.toList := by
      intro empty
      have length := empty.length_eq
      simp only [List.length_nil, Finset.length_toList] at length
      exact nonempty.card_pos.ne length
    simp [List.mem_permutations, List.mem_flatMap, block, notNil]
  | cons e rest =>
    simp only [List.mem_permutations, List.mem_flatMap, block, List.mem_map, Finset.mem_toList,
      List.cons.injEq, exists_eq_right_right]
    rw [reverseOrder_cons_iff]

/-- After conditioning on the set of inserted edges, each candidate for
last insertion has exactly the same number of full orders. -/
theorem reverseOrders_last_block_length (prefixSet : Finset α) {e : α} (mem : e ∈ prefixSet) :
    (((prefixSet.erase e).toList.permutations).map (e :: ·)).length =
      (prefixSet.card - 1).factorial := by
  simp [List.length_permutations, Finset.card_erase_of_mem mem]

omit [DecidableEq α] in
private theorem sum_flatMap_map {β : Type} (xs : List α) (blocks : α → List β) (cost : β → Nat) :
    ((xs.flatMap blocks).map cost).sum = (xs.map (fun x => ((blocks x).map cost).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

/-- Sum an order-dependent cost by grouping full orders by their last
inserted edge, then enumerating all orders of the remaining edges. -/
theorem sum_reverseOrders_by_last (edges : Finset α) (nonempty : edges.Nonempty) (cost : List α → Nat) :
    (edges.toList.permutations.map cost).sum =
      ∑ e ∈ edges, ((edges.erase e).toList.permutations.map (fun rest => cost (e :: rest))).sum := by
  rw [((reverseOrders_group_last edges nonempty).map cost).sum_eq, sum_flatMap_map]
  simp only [List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ edges.nodup_toList, Finset.toList_toFinset]

/-- Every charge depending only on the last edge contributes once for each
ordering of the other edges. -/
theorem sum_reverseOrders_last (prefixSet : Finset α) (nonempty : prefixSet.Nonempty) (cost : α → Nat) :
    (prefixSet.toList.permutations.map (fun ord => (ord.head?.map cost).getD 0)).sum =
      (prefixSet.card - 1).factorial * ∑ e ∈ prefixSet, cost e := by
  let work (ord : List α) := (ord.head?.map cost).getD 0
  let blocks (e : α) := ((prefixSet.erase e).toList.permutations).map (e :: ·)
  have same := ((reverseOrders_group_last prefixSet nonempty).map work).sum_eq
  change (prefixSet.toList.permutations.map work).sum = _
  rw [same, sum_flatMap_map]
  have sums : prefixSet.toList.map (fun e => ((blocks e).map work).sum) =
      prefixSet.toList.map (fun e => (prefixSet.card - 1).factorial * cost e) := by
    apply List.map_congr_left
    intro edge mem
    have length := reverseOrders_last_block_length prefixSet (Finset.mem_toList.mp mem)
    rw [List.length_map] at length
    simp [blocks, work, List.map_map, Function.comp_def, length]
  rw [sums, List.sum_map_mul_left]
  congr 1
  conv_rhs => rw [← prefixSet.toList_toFinset, List.sum_toFinset cost prefixSet.nodup_toList]

/-- Sum a charge at every forward insertion, reading a full order backwards.
At each step the remaining list names exactly the prefix at that insertion. -/
def reverseCharges (charge : Finset α → α → Nat) : List α → Nat
  | [] => 0
  | edge :: rest => charge (edge :: rest).toFinset edge + reverseCharges charge rest

theorem sum_reverseCharges_by_last (edges : Finset α) (nonempty : edges.Nonempty)
    (charge : Finset α → α → Nat) :
    (edges.toList.permutations.map (reverseCharges charge)).sum =
      (edges.card - 1).factorial * (∑ e ∈ edges, charge edges e) +
      ∑ e ∈ edges, (((edges.erase e).toList.permutations).map (reverseCharges charge)).sum := by
  let block (e : α) := ((edges.erase e).toList.permutations).map (e :: ·)
  let subTotal (e : α) := ((edges.erase e).toList.permutations.map (reverseCharges charge)).sum
  let n := edges.card
  let factor := (n - 1).factorial
  have group (e : α) (member : e ∈ edges) :
      ((block e).map (reverseCharges charge)).sum = factor * charge edges e + subTotal e := by
    have same : (block e).map (reverseCharges charge) =
        ((edges.erase e).toList.permutations).map (fun order => charge edges e + reverseCharges charge order) := by
      unfold block
      rw [List.map_map]
      apply List.map_congr_left
      intro order mem
      have whole := reverseOrder_cons_iff.mpr ⟨member, List.mem_permutations.mp mem⟩
      have finset : (e :: order).toFinset = edges := by
        ext a
        simp only [List.mem_toFinset, whole.mem_iff, Finset.mem_toList]
      simp only [Function.comp_apply, reverseCharges, finset]
    rw [same, List.sum_map_add]
    simp [factor, n, subTotal, List.length_permutations, Finset.card_erase_of_mem member]
  have byBlock := ((reverseOrders_group_last edges nonempty).map (reverseCharges charge)).sum_eq
  rw [byBlock, sum_flatMap_map]
  have same : edges.toList.map (fun e => ((block e).map (reverseCharges charge)).sum) =
      edges.toList.map (fun e => factor * charge edges e + subTotal e) :=
    List.map_congr_left (fun e mem => group e (Finset.mem_toList.mp mem))
  rw [same, ← List.sum_toFinset _ edges.nodup_toList, Finset.toList_toFinset]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- A uniform bound on the mean last-edge charge of every subset gives a
linear bound on the expected sum of charges in a full permutation. -/
theorem sum_reverseCharges_le (edges : Finset α) (charge : Finset α → α → Nat) (limit : Nat)
    (bound : ∀ s ⊆ edges, ∑ e ∈ s, charge s e ≤ limit * s.card) :
    (edges.toList.permutations.map (reverseCharges charge)).sum ≤
      (limit * edges.card) * edges.card.factorial := by
  induction edges using Finset.strongInductionOn with
  | _ edges ih =>
    by_cases empty : edges = ∅
    · subst edges
      simp [reverseCharges, List.permutations_nil]
    have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    let subTotal (e : α) := ((edges.erase e).toList.permutations.map (reverseCharges charge)).sum
    let n := edges.card
    let factor := (n - 1).factorial
    rw [sum_reverseCharges_by_last edges nonempty charge]
    change factor * (∑ e ∈ edges, charge edges e) + ∑ e ∈ edges, subTotal e ≤ (limit * n) * n.factorial
    have child (e : α) (mem : e ∈ edges) : subTotal e ≤ (limit * (n - 1)) * factor := by
      have h := ih (edges.erase e) (Finset.erase_ssubset mem)
        (fun s contained => bound s (contained.trans (Finset.erase_subset _ _)))
      simpa [subTotal, n, factor, Finset.card_erase_of_mem mem] using h
    have step : (∑ e ∈ edges, subTotal e) ≤ ∑ _e ∈ edges, (limit * (n - 1)) * factor :=
      Finset.sum_le_sum child
    have sumBound : factor * (∑ e ∈ edges, charge edges e) ≤ factor * (limit * n) :=
      Nat.mul_le_mul_left factor (bound edges (Finset.Subset.refl _))
    have nextCard : n - 1 + 1 = n := by have := nonempty.card_pos; change 0 < n at this; omega
    have factorial : n.factorial = n * factor := by
      unfold factor
      simpa only [nextCard] using Nat.factorial_succ (n - 1)
    have constant : (∑ _e ∈ edges, limit * (n - 1) * factor) = n * (limit * (n - 1) * factor) := by
      simp only [Finset.sum_const, nsmul_eq_mul, n]
      rfl
    rw [constant] at step
    apply (Nat.add_le_add sumBound step).trans
    rw [factorial]
    calc
      _ = (limit * n) * ((n - 1 + 1) * factor) := by ring
      _ = (limit * n) * (n * factor) := by rw [nextCard]
      _ ≤ _ := le_rfl

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Seidel's expected four-crossing bound on a fixed prefix, with expectation
over its uniformly random order. The displayed inequality clears the
positive factorial denominator. -/
theorem sum_uniform_lastCrossings_le_four [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nonempty : edges.Nonempty) (nc : NonCrossingPrefix edges.toList) :
    (edges.toList.permutations.map (fun order =>
      (order.head?.map (fun s => (deletionCrossings edges s).card)).getD 0)).sum ≤
        4 * edges.card.factorial := by
  rw [sum_reverseOrders_last edges nonempty]
  calc
    _ ≤ (edges.card - 1).factorial * (4 * edges.card) :=
      Nat.mul_le_mul_left _ (sum_deletionCrossings_le_four edges nc)
    _ = 4 * edges.card.factorial := by
      have card : (edges.card - 1) + 1 = edges.card := by have := nonempty.card_pos; omega
      have factorial := Nat.factorial_succ (edges.card - 1)
      rw [card] at factorial
      rw [factorial]
      ac_rfl

/-- For a fixed set of mutually noncrossing edges, the expected total
number of clipped extensions crossed during construction is at most four
times the number of edges. -/
theorem sum_uniform_allCrossings_le [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) :
    (edges.toList.permutations.map
      (reverseCharges (fun present added => (deletionCrossings present added).card))).sum ≤
        (4 * edges.card) * edges.card.factorial := by
  apply sum_reverseCharges_le
  intro subset covered
  exact sum_deletionCrossings_le_four subset
    (nc.mono (fun s mem => Finset.mem_toList.mpr (covered (Finset.mem_toList.mp mem))))

/-- The expected total number of thread rows is at most five per input
edge. Each insertion processes one row before any extension is crossed. -/
theorem sum_uniform_threadRows_le [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) :
    (edges.toList.permutations.map
      (reverseCharges (fun present added => (deletionCrossings present added).card + 1))).sum ≤
        (5 * edges.card) * edges.card.factorial := by
  apply sum_reverseCharges_le
  intro subset covered
  have crossings := sum_deletionCrossings_le_four subset
    (nc.mono (fun s mem => Finset.mem_toList.mpr (covered (Finset.mem_toList.mp mem))))
  have constant : (∑ _s ∈ subset, (1 : Nat)) = subset.card := by simp
  rw [Finset.sum_add_distrib, constant]
  omega

end Seidel
