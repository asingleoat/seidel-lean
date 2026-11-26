import Seidel.IEEE.GuardedGraphPhases
import Seidel.IEEE.GuardedGraphRef

namespace Seidel.IEEE.Binary64.GuardedMap

@[simp] theorem RingBlock.mem_indices {ring : RingBlock} {i : Nat} :
    i ∈ ring.indices ↔ ring.offset ≤ i ∧ i < ring.offset + ring.size := by
  simp [RingBlock.indices, List.mem_range'_1]

@[simp] theorem RingBlock.indices_length (ring : RingBlock) : ring.indices.length = ring.size := by
  simp [RingBlock.indices]

theorem RingBlock.indices_head {ring : RingBlock} (positive : 0 < ring.size) :
    ring.indices.head? = some ring.offset := by
  obtain ⟨size, eq⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  simp [RingBlock.indices, eq, List.range'_succ]

@[simp] theorem RingBlock.rotate_mem (ring : RingBlock) (start i : Nat) :
    i ∈ ring.rotate start ↔ i ∈ ring.indices := by
  simp only [RingBlock.rotate, List.mem_rotate]

theorem RingBlock.rotate_head {ring : RingBlock} {first : Nat} (mem : first ∈ ring.indices) :
    (ring.rotate first).head? = some first := by
  obtain ⟨low, high⟩ := RingBlock.mem_indices.mp mem
  have fit : first - ring.offset < ring.indices.length := by simp; omega
  rw [RingBlock.rotate, List.head?_rotate fit, List.getElem?_eq_getElem fit]
  simp [RingBlock.indices, Nat.add_sub_of_le low]

theorem ringBlocks_indices (offset : Nat) (sizes : List Nat) :
    (ringBlocks offset sizes).flatMap RingBlock.indices = List.range' offset sizes.sum := by
  induction sizes generalizing offset with
  | nil => rfl
  | cons length rest ih =>
    simp only [ringBlocks, List.flatMap_cons, RingBlock.indices, ih, List.sum_cons, List.range'_append_1]

/-- Every ring is a disjoint block of the global vertex IDs. The fields
expose the facts used during a component scan. -/
structure GraphLayout (p : Polygon ℝ) (successor : Array Nat) (rings : List RingBlock) : Prop where
  covers : ∀ i : p.Index, ∃ r ∈ rings, i.val ∈ r.indices
  ring : ∀ r ∈ rings, 3 ≤ r.size ∧ r.offset + r.size ≤ p.vertices.size ∧
    ∀ j < r.size, successor[r.offset+j]? = some (r.offset + nextVertex r.size j)

private theorem next_mod {n j : Nat} (within : j < n) :
    nextVertex n j = (j + 1) % n := by
  unfold nextVertex
  split
  · exact (Nat.mod_eq_of_lt ‹_›).symm
  · rw [show j + 1 = n by omega, Nat.mod_self]

private theorem RingBlock.chain_from {successor : Array Nat} {r : RingBlock}
    (read : ∀ j < r.size, successor[r.offset+j]? = some (r.offset + nextVertex r.size j))
    (start : Nat) :
    (r.indices.rotate start).IsChain (fun i j => successor[i]? = some j) := by
  apply List.isChain_iff_getElem.mpr
  intro k fit
  have hn : 0 < r.size := by simpa using Nat.zero_lt_of_lt fit
  simp only [List.getElem_rotate, RingBlock.indices, List.length_range', List.getElem_range'_1]
  rw [read _ (Nat.mod_lt _ hn), next_mod (Nat.mod_lt _ hn), Nat.mod_add_mod]
  congr 3
  omega

theorem GraphLayout.ring_chain {p successor rings} (layout : GraphLayout p successor rings)
    {r : RingBlock} (mem : r ∈ rings) :
    r.indices.IsChain (fun i j => successor[i]? = some j) := by
  simpa using RingBlock.chain_from (layout.ring r mem).2.2 0

theorem GraphLayout.rotate_chain {p successor rings} (layout : GraphLayout p successor rings)
    {r : RingBlock} (mem : r ∈ rings) (first : Nat) :
    (r.rotate first).IsChain (fun i j => successor[i]? = some j) :=
  RingBlock.chain_from (layout.ring r mem).2.2 (first - r.offset)

end Seidel.IEEE.Binary64.GuardedMap
