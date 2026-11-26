import Seidel.SegmentOrder

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K]

/-- An insertion prefix can be disconnected. Its distinct edges may meet only
at shared endpoints. -/
def NonCrossingPrefix (edges : List (Segment K)) : Prop :=
  ∀ s ∈ edges, ∀ t ∈ edges, s ≠ t → s.NonCrossing t

def activeSegments (edges : List (Segment K)) (y : K) : List (Segment K) :=
  edges.filter fun s => decide (s.lower.y < y ∧ y < s.upper.y)

/-- Independent reference order for a horizontal slice through the open parts
of edges. This sort is used as a specification for the incremental map. -/
def activeOrder (edges : List (Segment K)) (y : K) : List (Segment K) :=
  (activeSegments edges y).mergeSort fun s t => decide (s.xAt y ≤ t.xAt y)

omit [Field K] in
@[simp] theorem mem_activeSegments (edges : List (Segment K)) (y : K) (s : Segment K) :
    s ∈ activeSegments edges y ↔ s ∈ edges ∧ s.StrictHeight y := by
  simp [activeSegments, Segment.StrictHeight]

theorem activeOrder_perm_activeSegments (edges : List (Segment K)) (y : K) :
    (activeOrder edges y).Perm (activeSegments edges y) := List.mergeSort_perm _ _

@[simp] theorem mem_activeOrder (edges : List (Segment K)) (y : K) (s : Segment K) :
    s ∈ activeOrder edges y ↔ s ∈ edges ∧ s.StrictHeight y :=
  (activeOrder_perm_activeSegments edges y).mem_iff.trans (mem_activeSegments edges y s)

theorem activeOrder_sorted (edges : List (Segment K)) (y : K) :
    (activeOrder edges y).Pairwise (fun s t => s.xAt y ≤ t.xAt y) := by
  have sorted := List.pairwise_mergeSort (le := fun (s t : Segment K) => decide (s.xAt y ≤ t.xAt y))
    (fun _ _ _ hp hq => decide_eq_true ((of_decide_eq_true hp).trans (of_decide_eq_true hq)))
    (fun s t => by simp [le_total (s.xAt y) (t.xAt y)])
    (activeSegments edges y)
  exact sorted.imp (fun h => of_decide_eq_true h)

variable [IsStrictOrderedRing K]

/-- The ordered slice depends on the active edges, even at different heights
having the same active edges. In particular a permutation cannot change a slice. -/
theorem activeOrder_eq_of_active_perm {edges other : List (Segment K)} {a b : K}
    (h : NonCrossingPrefix edges) (hp : (activeSegments edges a).Perm (activeSegments other b)) :
    activeOrder edges a = activeOrder other b := by
  have sortedPerm := (activeOrder_perm_activeSegments edges a).trans
    (hp.trans (activeOrder_perm_activeSegments other b).symm)
  refine List.Perm.eq_of_pairwise (le := fun s t => s.xAt a ≤ t.xAt a) ?_
    (activeOrder_sorted edges a) ?_ sortedPerm
  · intro s t hs ht hst hts
    by_contra hne
    obtain ⟨hs, hsa⟩ := (mem_activeOrder edges a s).mp hs
    obtain ⟨ht, hta⟩ := (mem_activeOrder edges a t).mp (sortedPerm.symm.mem_iff.mp ht)
    exact Segment.xAt_ne_of_nonCrossing (h s hs t ht hne) hsa hta (le_antisymm hst hts)
  · refine (activeOrder_sorted other b).imp_of_mem ?_
    intro s t hs ht hab
    by_cases he : s = t
    · subst t
      exact le_rfl
    obtain ⟨hsm, hsa⟩ := (mem_activeOrder edges a s).mp (sortedPerm.symm.mem_iff.mp hs)
    obtain ⟨htm, hta⟩ := (mem_activeOrder edges a t).mp (sortedPerm.symm.mem_iff.mp ht)
    have hsb := ((mem_activeOrder other b s).mp hs).2
    have htb := ((mem_activeOrder other b t).mp ht).2
    have hn := h s hsm t htm he
    exact (Segment.xAt_order_on_overlap hn hsb htb hsa hta
      (lt_of_le_of_ne hab (Segment.xAt_ne_of_nonCrossing hn hsb htb))).le

theorem activeOrder_constant {edges : List (Segment K)} {a b : K}
    (h : NonCrossingPrefix edges)
    (same : ∀ s ∈ edges, s.StrictHeight a ↔ s.StrictHeight b) :
    activeOrder edges a = activeOrder edges b := by
  apply activeOrder_eq_of_active_perm h
  have eq : activeSegments edges a = activeSegments edges b := by
    apply List.filter_congr
    intro s hs
    exact Bool.eq_iff_iff.mpr (by simpa [Segment.StrictHeight] using same s hs)
  exact eq ▸ List.Perm.refl _

theorem activeOrder_perm {edges other : List (Segment K)} (h : NonCrossingPrefix edges)
    (hp : edges.Perm other) (y : K) : activeOrder edges y = activeOrder other y :=
  activeOrder_eq_of_active_perm h (hp.filter _)

end Seidel
