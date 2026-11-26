import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise

namespace Seidel.DivisionFree

private theorem partition_perm {α : Type} (p : α → Bool) (xs : List α) :
    ((xs.partition p).1 ++ (xs.partition p).2).Perm xs := by
  simp only [List.partition_eq_filter_filter]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases bit : p x
    · simpa [bit] using (List.perm_middle.trans (ih.cons x))
    · simpa [bit] using ih.cons x

private theorem partition_nodup {α : Type} (p : α → Bool) (xs : List α) :
    (xs.partition p).1.Nodup ∧ (xs.partition p).2.Nodup ↔ xs.Nodup := by
  have separate : List.Disjoint (xs.partition p).1 (xs.partition p).2 := by
    intro x h₁ h₂
    simp only [List.partition_eq_filter_filter, List.mem_filter] at h₁ h₂
    simp [h₁.2] at h₂
  rw [← (partition_perm p xs).nodup_iff, List.nodup_append']
  exact ⟨fun h => ⟨h.1, h.2, separate⟩, fun h => ⟨h.1, h.2.1⟩⟩

/-- Split a list of fixed-width keys by descending bits. For a bucket with
two keys, one equality test finishes the check. -/
def radixNodup : Nat → List Nat → Bool
  | _, [] | _, [_] => true
  | _, [a, b] => a != b
  | 0, _ => false
  | width + 1, keys =>
    let buckets := keys.partition (·.testBit width)
    radixNodup width buckets.1 && radixNodup width buckets.2

private def AgreeAbove (width : Nat) (keys : List Nat) : Prop :=
  ∀ a ∈ keys, ∀ b ∈ keys, ∀ k, width ≤ k → a.testBit k = b.testBit k

private theorem AgreeAbove.lower {width : Nat} {keys : List Nat} (h : AgreeAbove (width+1) keys)
    (target : Bool) : AgreeAbove width (keys.filter fun k => k.testBit width == target) := by
  intro a ha b hb k hk
  simp only [List.mem_filter, beq_iff_eq] at ha hb
  by_cases same : k = width
  · rw [same, ha.2, hb.2]
  · exact h a ha.1 b hb.1 k (by omega)

private theorem radixNodup_spec {width : Nat} {keys : List Nat} (h : AgreeAbove width keys) :
    radixNodup width keys = true ↔ keys.Nodup := by
  induction width generalizing keys with
  | zero =>
    rcases keys with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [radixNodup]
    · simp [radixNodup]
    · simp [radixNodup]
    · have same : a = b := Nat.eq_of_testBit_eq fun k => h a (by simp) b (by simp) k (Nat.zero_le _)
      simp [radixNodup, same]
  | succ width ih =>
    rcases keys with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [radixNodup]
    · simp [radixNodup]
    · simp [radixNodup]
    · let keys := a :: b :: c :: rest
      have onTrue : AgreeAbove width (keys.partition (·.testBit width)).1 := by
        simpa using h.lower true
      have onFalse : AgreeAbove width (keys.partition (·.testBit width)).2 := by
        simpa [Function.comp_def] using h.lower false
      exact Bool.and_eq_true_iff.trans ((and_congr (ih onTrue) (ih onFalse)).trans (partition_nodup _ _))

theorem radixNodup_iff (width : Nat) (keys : List Nat) (fits : ∀ k ∈ keys, k < 2 ^ width) :
    radixNodup width keys = true ↔ keys.Nodup := by
  apply radixNodup_spec
  intro a ha b hb i hi
  have larger : (2 : Nat) ^ width ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  rw [Nat.testBit_lt_two_pow ((fits a ha).trans_le larger), Nat.testBit_lt_two_pow ((fits b hb).trans_le larger)]

/-- Upper charge for key classifications in the radix recursion, exploring
both buckets even when the Boolean check can stop after the first. -/
def radixClassifications : Nat → List Nat → Nat
  | _, [] | _, [_] | _, [_, _] | 0, _ => 0
  | width + 1, keys =>
    let buckets := keys.partition (·.testBit width)
    keys.length + radixClassifications width buckets.1 + radixClassifications width buckets.2

theorem radixClassifications_le (width : Nat) (keys : List Nat) :
    radixClassifications width keys ≤ width * keys.length := by
  induction width generalizing keys with
  | zero =>
    rcases keys with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [radixClassifications]
  | succ width ih =>
    rcases keys with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [radixClassifications]
    · simp [radixClassifications]
    · simp [radixClassifications]
    · let keys := a :: b :: c :: rest
      let buckets := keys.partition (·.testBit width)
      have size : buckets.1.length + buckets.2.length = keys.length := by
        simpa only [List.length_append] using (partition_perm (·.testBit width) keys).length_eq
      change keys.length + radixClassifications width buckets.1 + radixClassifications width buckets.2 ≤
        (width + 1) * keys.length
      calc
        _ ≤ keys.length + width * buckets.1.length + width * buckets.2.length :=
          Nat.add_le_add (Nat.add_le_add_left (ih buckets.1) _) (ih buckets.2)
        _ = _ := by rw [Nat.add_assoc, ← Nat.mul_add, size, Nat.add_mul, Nat.one_mul, Nat.add_comm]

end Seidel.DivisionFree
