import Seidel.PhaseCrossings
import Seidel.UniformOrder

namespace Seidel

open scoped BigOperators

variable {α : Type} [DecidableEq α]

private noncomputable def listOrders (s : Finset α) : Finset (List α) := s.toList.permutations.toFinset

@[simp] private theorem mem_listOrders {s : Finset α} {order : List α} :
    order ∈ listOrders s ↔ order.Perm s.toList := by simp [listOrders]

@[simp] private theorem card_listOrders (s : Finset α) : (listOrders s).card = s.card.factorial := by
  simp [listOrders, List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList), List.length_permutations]

private theorem join_orders {s chosen : Finset α} (inside : chosen ⊆ s)
    {front rest : List α} (first : front ∈ listOrders chosen) (second : rest ∈ listOrders (s \ chosen)) :
    front ++ rest ∈ listOrders s := by
  have frontPerm := mem_listOrders.mp first
  have suffix := mem_listOrders.mp second
  have disjoint : front.Disjoint rest := by
    intro e a b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp (suffix.mem_iff.mp b))).2
      (Finset.mem_toList.mp (frontPerm.mem_iff.mp a))
  have unique := (frontPerm.nodup_iff.mpr chosen.nodup_toList).append
    (suffix.nodup_iff.mpr (s \ chosen).nodup_toList) disjoint
  apply mem_listOrders.mpr ((List.perm_ext_iff_of_nodup unique s.nodup_toList).mpr ?_)
  intro e
  simp only [List.mem_append, frontPerm.mem_iff, suffix.mem_iff, Finset.mem_toList, Finset.mem_sdiff]
  exact ⟨fun h => h.elim (fun hc => inside hc) And.left, fun mem => by by_cases h : e ∈ chosen <;> simp [h, mem]⟩

private theorem split_order {s : Finset α} {order : List α} (ordered : order ∈ listOrders s)
    {r : Nat} (fits : r ≤ s.card) :
    let chosen := (order.take r).toFinset
    chosen ∈ s.powersetCard r ∧ order.take r ∈ listOrders chosen ∧ order.drop r ∈ listOrders (s \ chosen) := by
  let front := order.take r
  let rest := order.drop r
  let chosen := front.toFinset
  have perm := mem_listOrders.mp ordered
  have distinct := perm.nodup_iff.mpr s.nodup_toList
  have both : front ++ rest = order := List.take_append_drop r order
  obtain ⟨first, second, different⟩ := List.nodup_append'.mp (both.symm ▸ distinct)
  have cover (e : α) : e ∈ front ∨ e ∈ rest ↔ e ∈ s := by
    rw [← List.mem_append, both, perm.mem_iff, Finset.mem_toList]
  have splitLen : front.length = r := List.length_take_of_le (by simpa [perm.length_eq] using fits)
  refine ⟨Finset.mem_powersetCard.mpr ⟨fun e mem => (cover e).mp (Or.inl (List.mem_toFinset.mp mem)), ?_⟩,
    mem_listOrders.mpr ((List.perm_ext_iff_of_nodup first chosen.nodup_toList).mpr (by simp [chosen])), ?_⟩
  · rw [List.toFinset_card_of_nodup first, splitLen]
  · apply mem_listOrders.mpr ((List.perm_ext_iff_of_nodup second (s \ chosen).nodup_toList).mpr ?_)
    intro e
    simp only [Finset.mem_toList, Finset.mem_sdiff, chosen, List.mem_toFinset]
    exact ⟨fun mem => ⟨(cover e).mp (Or.inr mem), fun h => different h mem⟩,
      fun ⟨mem, absent⟩ => ((cover e).mpr mem).resolve_left absent⟩

/-- For a fixed input, every subset of size `r` occurs as the first `r`
items of exactly `r! * (n-r)!` full permutations. The weighted version
permits applying the identity directly to a per-phase geometric charge. -/
theorem sum_uniform_prefix_subsets (input : Finset α) {r : Nat} (fits : r ≤ input.card) (cost : Finset α → Nat) :
    (input.toList.permutations.map (fun order => cost (order.take r).toFinset)).sum =
      r.factorial * (input.card - r).factorial * ∑ s ∈ input.powersetCard r, cost s := by
  let pairs := (input.powersetCard r).sigma (fun s => listOrders s ×ˢ listOrders (input \ s))
  let combine (p : Σ _ : Finset α, List α × List α) := p.2.1 ++ p.2.2
  let split (order : List α) : Σ _ : Finset α, List α × List α := ⟨(order.take r).toFinset, order.take r, order.drop r⟩
  have equal : (∑ p ∈ pairs, cost p.1) = ∑ order ∈ listOrders input, cost (order.take r).toFinset := by
    refine Finset.sum_nbij' combine split ?_ ?_ ?_ ?_ ?_
    · rintro ⟨chosen, front, rest⟩ mem
      obtain ⟨hc, hpair⟩ := Finset.mem_sigma.mp mem
      exact join_orders (Finset.mem_powersetCard.mp hc).1 (Finset.mem_product.mp hpair).1 (Finset.mem_product.mp hpair).2
    · intro order mem
      obtain ⟨hc, hfront, hrest⟩ := split_order mem fits
      exact Finset.mem_sigma.mpr ⟨hc, Finset.mem_product.mpr ⟨hfront, hrest⟩⟩
    · rintro ⟨chosen, front, rest⟩ mem
      obtain ⟨hc, hpair⟩ := Finset.mem_sigma.mp mem
      have p := mem_listOrders.mp (Finset.mem_product.mp hpair).1
      have length : front.length = r := by simpa using p.length_eq.trans (by simp [(Finset.mem_powersetCard.mp hc).2])
      have xs : front.toFinset = chosen := by ext e; simp [p.mem_iff]
      simp [combine, split, List.take_left' length, List.drop_left' length, xs]
    · intro order _
      exact List.take_append_drop r order
    · rintro ⟨chosen, front, rest⟩ mem
      obtain ⟨hc, hpair⟩ := Finset.mem_sigma.mp mem
      have p := mem_listOrders.mp (Finset.mem_product.mp hpair).1
      have length : front.length = r := by simpa using p.length_eq.trans (by simp [(Finset.mem_powersetCard.mp hc).2])
      have xs : front.toFinset = chosen := by ext e; simp [p.mem_iff]
      simp [combine, List.take_left' length, xs]
  rw [← List.sum_toFinset _ (List.nodup_permutations _ input.nodup_toList)]
  change (∑ order ∈ listOrders input, cost (order.take r).toFinset) = _
  rw [← equal]
  simp only [pairs, Finset.sum_sigma, Finset.sum_const, Finset.card_product, card_listOrders, nsmul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro chosen mem
  obtain ⟨inc, card⟩ := Finset.mem_powersetCard.mp mem
  simp [Finset.card_sdiff_of_subset inc, card]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq (Segment K)]

/-- At rank `r` in the full uniform order, tracing all missing edges has
expected crossing count at most `4 * (n-r)`. -/
theorem sum_uniform_phase_crossings_le (input : Finset (Segment K)) (nc : NonCrossingPrefix input.toList)
    {r : Nat} (fits : r ≤ input.card) :
    (input.toList.permutations.map (fun order =>
      let chosen := (order.take r).toFinset
      ∑ s ∈ input \ chosen, (deletionCrossings (insert s chosen) s).card)).sum ≤
      (4 * (input.card - r)) * input.card.factorial := by
  rw [sum_uniform_prefix_subsets input fits (fun chosen =>
    ∑ s ∈ input \ chosen, (deletionCrossings (insert s chosen) s).card)]
  calc
    _ ≤ r.factorial * (input.card - r).factorial * (4 * (input.card - r) * (input.powersetCard r).card) :=
      Nat.mul_le_mul_left _ (sum_uniform_subset_crossings_le input nc r)
    _ = _ := by
      rw [Finset.card_powersetCard]
      calc
        _ = 4 * (input.card - r) * (input.card.choose r * r.factorial * (input.card - r).factorial) := by ring
        _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial fits]

/-- A uniform rank-`r` phase incurs at most five read-only rows per
remaining edge in the crossing-plus-one charge. -/
theorem sum_uniform_phase_row_charge_le (input : Finset (Segment K)) (nc : NonCrossingPrefix input.toList)
    {r : Nat} (fits : r ≤ input.card) :
    (input.toList.permutations.map (fun order =>
      let chosen := (order.take r).toFinset
      ∑ s ∈ input \ chosen, ((deletionCrossings (insert s chosen) s).card + 1))).sum ≤
      (5 * (input.card - r)) * input.card.factorial := by
  let cross (order : List (Segment K)) :=
    ∑ s ∈ input \ (order.take r).toFinset, (deletionCrossings (insert s (order.take r).toFinset) s).card
  have replace : (input.toList.permutations.map (fun order =>
      ∑ s ∈ input \ (order.take r).toFinset, ((deletionCrossings (insert s (order.take r).toFinset) s).card + 1))) =
      input.toList.permutations.map (fun order => cross order + (input.card - r)) := by
    apply List.map_congr_left
    intro order mem
    have chosen := (split_order (mem_listOrders.mpr (List.mem_permutations.mp mem)) fits).1
    obtain ⟨subset, card⟩ := Finset.mem_powersetCard.mp chosen
    simp [cross, Finset.sum_add_distrib, Finset.card_sdiff_of_subset subset, card]
  rw [replace, List.sum_map_add]
  have setup : (input.toList.permutations.map (fun _ => input.card - r)).sum =
      (input.card - r) * input.card.factorial := by
    change (input.toList.permutations.map (Function.const _ (input.card - r))).sum = _
    rw [List.map_const, List.sum_replicate]
    simp [List.length_permutations, Nat.mul_comm]
  rw [setup]
  have bound : (input.toList.permutations.map cross).sum ≤ (4 * (input.card - r)) * input.card.factorial :=
    sum_uniform_phase_crossings_le input nc fits
  calc
    _ ≤ (4 * (input.card - r)) * input.card.factorial + (input.card - r) * input.card.factorial :=
      Nat.add_le_add_right bound _
    _ = _ := by ring

end Seidel
