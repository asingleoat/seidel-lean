import Seidel.BackwardCrossings
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Seidel

open Finset
open scoped BigOperators

/-- Sum over a subset and a missing element by adjoining the element,
then summing over the enlarged subset and a member to delete. -/
theorem sum_subset_missing {α : Type} [DecidableEq α] (input : Finset α) (r : Nat)
    (weight : Finset α → α → Nat) :
    (∑ added ∈ input.powersetCard r, ∑ e ∈ input \ added, weight (insert e added) e) =
      ∑ larger ∈ input.powersetCard (r + 1), ∑ e ∈ larger, weight larger e := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let add (p : Σ _ : Finset α, α) : Σ _ : Finset α, α := ⟨insert p.2 p.1, p.2⟩
  let del (p : Σ _ : Finset α, α) : Σ _ : Finset α, α := ⟨p.1.erase p.2, p.2⟩
  refine Finset.sum_nbij' add del ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨chosen, e⟩ mem
    obtain ⟨subset, outside⟩ := Finset.mem_sigma.mp mem
    obtain ⟨within, card⟩ := Finset.mem_powersetCard.mp subset
    obtain ⟨member, absent⟩ := Finset.mem_sdiff.mp outside
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset member within, by rw [Finset.card_insert_of_notMem absent, card]⟩,
      Finset.mem_insert_self _ _⟩
  · rintro ⟨larger, e⟩ mem
    obtain ⟨subset, member⟩ := Finset.mem_sigma.mp mem
    obtain ⟨within, card⟩ := Finset.mem_powersetCard.mp subset
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset _ _).trans within, by rw [Finset.card_erase_of_mem member, card]; omega⟩,
      Finset.mem_sdiff.mpr ⟨within member, Finset.notMem_erase _ _⟩⟩
  · rintro ⟨chosen, e⟩ mem
    have absent := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp mem).2).2
    simp [del, add, Finset.erase_insert absent]
  · rintro ⟨larger, e⟩ mem
    have member := (Finset.mem_sigma.mp mem).2
    simp [del, add, Finset.insert_erase member]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- The backwards crossing charge on an enlarged subset counts exactly
the old extension origins crossed by its omitted edge. -/
theorem mem_deletionCrossings_insert [DecidableEq (Segment K)] {old : Finset (Segment K)} {s : Segment K}
    (new : s ∉ old) (p : Point K) :
    p ∈ deletionCrossings (insert s old) s ↔ CrossesExtension old.toList s p := by
  rw [mem_deletionCrossings, Finset.erase_insert new]

/-- Seidel's Lemma 5. For a uniform subset of size `r`, tracing all
remaining edges crosses at most `4 * (n - r)` old extensions in expectation.
The inequality is written with the subset count as a cleared denominator. -/
theorem sum_uniform_subset_crossings_le [DecidableEq (Segment K)] (input : Finset (Segment K))
    (nc : NonCrossingPrefix input.toList) (r : Nat) :
    (∑ added ∈ input.powersetCard r, ∑ e ∈ input \ added, (deletionCrossings (insert e added) e).card) ≤
      (4 * (input.card - r)) * (input.powersetCard r).card := by
  rw [sum_subset_missing input r (fun larger e => (deletionCrossings larger e).card)]
  have each (larger : Finset (Segment K)) (mem : larger ∈ input.powersetCard (r + 1)) :
      (∑ e ∈ larger, (deletionCrossings larger e).card) ≤ 4 * (r + 1) := by
    obtain ⟨within, card⟩ := Finset.mem_powersetCard.mp mem
    rw [← card]
    exact sum_deletionCrossings_le_four larger
      (nc.mono (fun s hs => Finset.mem_toList.mpr (within (Finset.mem_toList.mp hs))))
  apply (Finset.sum_le_sum each).trans
  have choose := Nat.choose_succ_right_eq input.card r
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_powersetCard]
  apply le_of_eq
  change input.card.choose (r + 1) * (4 * (r + 1)) = _
  calc
    _ = 4 * (input.card.choose (r + 1) * (r + 1)) := by ring
    _ = _ := by rw [choose]; ring

end Seidel
