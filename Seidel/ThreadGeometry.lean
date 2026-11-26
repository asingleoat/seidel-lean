import Seidel.Neighbors
import Mathlib.Data.List.Chain

namespace Seidel.LinkedMap

variable {K : Type} [Field K] [LinearOrder K]

theorem ThreadPath.head_live {m : LinkedMap K} {s : Segment K} {id rows}
    (h : m.ThreadPath s id rows) :
    ∃ c rest, rows = (id, c) :: rest ∧ m.history.cell? id = some c := by
  cases h with
  | last hc _ _ => exact ⟨_, [], rfl, hc⟩
  | step hc _ _ _ _ => exact ⟨_, _, rfl, hc⟩

theorem ThreadPath.all_live {m : LinkedMap K} {s : Segment K} {id rows}
    (h : m.ThreadPath s id rows) :
    ∀ row ∈ rows, m.history.cell? row.1 = some row.2 := by
  induction h with
  | last hc _ _ =>
    intro row hm
    have eq := List.mem_singleton.mp hm
    subst row
    exact hc
  | step hc _ _ _ _ ih =>
    intro row hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hc
    · exact ih row hm

theorem ThreadPath.all_top {m : LinkedMap K} {s : Segment K} {id rows}
    (h : m.ThreadPath s id rows) :
    ∀ row ∈ rows, ∃ p, row.2.top = some p ∧ p.y ≤ s.upper.y := by
  induction h with
  | last _ ht he =>
    intro row hm
    have eq := List.mem_singleton.mp hm
    subst row
    exact ⟨_, ht, he.le⟩
  | step _ ht hs _ _ ih =>
    intro row hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, ht, hs.le⟩
    · exact ih row hm

/-- A row whose top precedes the upper endpoint has a consecutive upper
row with the same wall and with the cut inside its open wall slice. -/
theorem ThreadPath.next_row {m : LinkedMap K} {s : Segment K} {id rows}
    (path : m.ThreadPath s id rows) (neighbors : m.NeighborsCorrect) {i : Nat}
    {row : CellId × Trapezoid K} (atIndex : rows[i]? = some row) {p : Point K}
    (top : row.2.top = some p) (earlier : p.y < s.upper.y) :
    ∃ hi : CellId × Trapezoid K, rows[i + 1]? = some hi ∧ hi.2.bottom = some p ∧
      hi.2.OpenSlice p.y (s.xAt p.y) := by
  induction path generalizing i with
  | @last id c h hc wall endHeight =>
    cases i with
    | zero =>
      have eq : (id, c) = row := Option.some.inj atIndex
      subst row
      have eq := Option.some.inj (top.symm.trans wall)
      exact (earlier.ne (eq ▸ endHeight)).elim
    | succ j => simp at atIndex
  | @step id c h next rest hc wall _ found tail ih =>
    cases i with
    | zero =>
      have eq : (id, c) = row := Option.some.inj atIndex
      subst row
      have same := Option.some.inj (wall.symm.trans top)
      subst h
      obtain ⟨d, rem, shape, live⟩ := tail.head_live
      obtain ⟨⟨a, b, ca, cb, w, wTop, wBot, _⟩, e, ce, slice⟩ :=
        nextAbove_sound neighbors ⟨c, hc⟩ found
      have eq := Option.some.inj (ca.symm.trans hc)
      subst a
      have eq := Option.some.inj (wTop.symm.trans top)
      subst w
      have eq := Option.some.inj (cb.symm.trans live)
      subst b
      have eq := Option.some.inj (ce.symm.trans live)
      subst e
      exact ⟨(next, d), by simp [shape], wBot, slice⟩
    | succ j => exact ih atIndex

/-- A returned thread is a chain of geometrically adjacent trapezoids. -/
theorem ThreadPath.shared_walls {m : LinkedMap K} {s : Segment K} {id rows}
    (h : m.ThreadPath s id rows) (neighbors : m.NeighborsCorrect) :
    rows.IsChain (fun a b => a.2.SharesWallAbove b.2) := by
  induction h with
  | last => exact .singleton _
  | @step id cell top next rest hc _ _ hn sub ih =>
    obtain ⟨above, tail, shape, hAbove⟩ := sub.head_live
    subst rest
    have shared := (nextAbove_sound neighbors ⟨cell, hc⟩ hn).1
    obtain ⟨x, y, hx, hy, hxy⟩ := shared
    have ex := Option.some.inj (hc.symm.trans hx)
    have ey := Option.some.inj (hAbove.symm.trans hy)
    subst x
    subst y
    exact ih.cons_cons hxy

/-- The top heights of the traversed row sequence strictly increase. -/
theorem ThreadPath.top_heights_increasing {m : LinkedMap K} {s : Segment K} {id rows}
    (h : m.ThreadPath s id rows) (neighbors : m.NeighborsCorrect)
    (nonempty : ∀ i c, m.history.cell? i = some c → ∃ p, c.Interior p) :
    rows.Pairwise (fun a b => a.2.top.elim 0 Point.y < b.2.top.elim 0 Point.y) := by
  let topHeight (row : CellId × Trapezoid K) : K := row.2.top.elim 0 Point.y
  let before : (CellId × Trapezoid K) → (CellId × Trapezoid K) → Prop := fun a b =>
    topHeight a < topHeight b
  have increasing : rows.IsChain before := by
    apply (h.shared_walls neighbors).imp_of_mem_imp
    rintro a b ha hb ⟨wall, aTop, bBottom, _⟩
    obtain ⟨hi, bTop, _⟩ := h.all_top b hb
    obtain ⟨p, hIn⟩ := nonempty b.1 b.2 (h.all_live b hb)
    have lower : wall.y < p.y := by simpa [bBottom] using hIn.1
    have upper : p.y < hi.y := by simpa [bTop] using hIn.2.1
    simpa [before, topHeight, aTop, bTop] using lower.trans upper
  letI : IsTrans (CellId × Trapezoid K) before := ⟨fun _ _ _ h₁ h₂ => lt_trans h₁ h₂⟩
  exact List.isChain_iff_pairwise.mp increasing

/-- The same live sink cannot occur twice in a thread. -/
theorem ThreadPath.nodup_sources {m : LinkedMap K} {s : Segment K} {id rows}
    (h : m.ThreadPath s id rows) (neighbors : m.NeighborsCorrect)
    (nonempty : ∀ i c, m.history.cell? i = some c → ∃ p, c.Interior p) :
    (rows.map Prod.fst).Nodup := by
  have pair := h.top_heights_increasing neighbors nonempty
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine pair.imp_of_mem ?_
  intro a b ha hb hlt he
  have hAc := h.all_live a ha
  have hBc := h.all_live b hb
  rw [he] at hAc
  have same := Option.some.inj (hAc.symm.trans hBc)
  have hlt' : a.2.top.elim 0 Point.y < b.2.top.elim 0 Point.y := hlt
  rw [same] at hlt'
  exact (lt_irrefl _ hlt')

end Seidel.LinkedMap
