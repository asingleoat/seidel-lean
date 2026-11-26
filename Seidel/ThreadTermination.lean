import Seidel.Neighbors
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace Seidel.LinkedMap

variable {K : Type} [Field K] [LinearOrder K]

/-- If every eligible nonterminal cell has an eligible next cell higher in
the map, threading succeeds within its allocated node budget. -/
theorem findThreadFrom_succeeds_of_progress (m : LinkedMap K) (s : Segment K) (start : CellId)
    (eligible : CellId → Prop) (first : eligible start)
    (live : ∀ i, eligible i → ∃ c p, m.history.cell? i = some c ∧ c.top = some p ∧ p.y ≤ s.upper.y)
    (advance : ∀ i c p, eligible i → m.history.cell? i = some c → c.top = some p → p.y < s.upper.y →
      ∃ j d q, m.nextAbove i p.y (s.xAt p.y) = some j ∧ eligible j ∧
        m.history.cell? j = some d ∧ d.top = some q ∧ p.y < q.y) :
    ∃ rows, m.findThreadFrom s start = some rows := by
  let height (i : CellId) : K := ((m.history.cell? i).bind (·.top)).elim 0 Point.y
  let after (i : CellId) := (Finset.range m.history.nodes.size).filter (fun j => height i < height j)
  have value {i : CellId} {c : Trapezoid K} {p : Point K}
      (hc : m.history.cell? i = some c) (hp : c.top = some p) : height i = p.y := by
    simp [height, hc, hp, Option.bind]
  have rankDecrease {i j : CellId} (h : height i < height j) (hj : j < m.history.nodes.size) :
      (after j).card < (after i).card := by
    have subset : after j ⊆ after i := by
      intro k hk
      have data := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨data.1, h.trans data.2⟩
    apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset subset).mpr ?_)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h⟩,
      fun bad => (lt_irrefl _ (Finset.mem_filter.mp bad).2)⟩
  have initialRank : (after start).card < m.history.nodes.size := by
    obtain ⟨c, _, hc, _, _⟩ := live start first
    have subset : after start ⊆ Finset.range m.history.nodes.size := Finset.filter_subset _ _
    have proper : after start ⊂ Finset.range m.history.nodes.size :=
      (Finset.ssubset_iff_of_subset subset).mpr ⟨start,
        Finset.mem_range.mpr (TrapezoidMap.cell_lt_size hc),
        fun bad => (lt_irrefl _ (Finset.mem_filter.mp bad).2)⟩
    simpa using Finset.card_lt_card proper
  have path (rank : Nat) : ∀ i, eligible i → (after i).card ≤ rank →
      ∃ rows, m.ThreadPath s i rows ∧ rows.length ≤ rank + 1 := by
    induction rank using Nat.strong_induction_on with
    | h rank ih =>
      intro i ei hi
      obtain ⟨c, p, hc, hp, htop⟩ := live i ei
      by_cases endHeight : p.y = s.upper.y
      · exact ⟨[(i, c)], .last hc hp endHeight, by simp⟩
      have strict := lt_of_le_of_ne htop endHeight
      obtain ⟨j, d, q, hn, ej, hd, hq, grows⟩ := advance i c p ei hc hp strict
      have grows' : height i < height j := by rw [value hc hp, value hd hq]; exact grows
      have smaller := rankDecrease grows' (TrapezoidMap.cell_lt_size hd)
      obtain ⟨rest, tail, count⟩ := ih (after j).card (smaller.trans_le hi) j ej le_rfl
      exact ⟨(i, c) :: rest, .step hc hp strict hn tail, by simp; omega⟩
  obtain ⟨rows, th, count⟩ := path (after start).card start first le_rfl
  exact ⟨rows, findThreadFrom_of_path th (by omega)⟩

end Seidel.LinkedMap
