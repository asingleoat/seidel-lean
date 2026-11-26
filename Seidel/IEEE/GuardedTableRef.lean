import Seidel.IEEE.GuardedTopology
import Seidel.InteriorTable

namespace Seidel.IEEE.Binary64.GuardedMap

open Chazelle.Final (TrapRec TrapTable)
open private Barish.lowest_le from Seidel.InteriorTable

variable {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)

private theorem next_val (i : ready.polygon.Index) :
    (ready.polygon.next i).val = nextVertex s.points.size i.val := by
  simp only [Polygon.next, nextVertex, ready.points, ready.polygon_size]
  split <;> rfl

private theorem corner_value (i : ready.polygon.Index) {a : Point Float}
    (ha : s.points[i.val]? = some a) :
    ready.polygon.vertex i =
      GuardedNode.sweepPoint Interval.modelValue (Interval.modelValue s.shear) a := by
  rw [ready.polygon_vertex]
  exact ready.coord (ready.points ▸ ha)

private theorem lowest_val : (Barish.lowestVertex ready.polygon).val = s.lowest := by
  let k : ready.polygon.Index := ⟨s.lowest, by simpa using ready.lowest_lt⟩
  let lowest := Barish.lowestVertex ready.polygon
  have ab := Barish.lowest_le ready.polygon k
  have ba : (ready.polygon.vertex k).y ≤ (ready.polygon.vertex lowest).y := by
    rw [ready.polygon_vertex, ready.polygon_vertex]
    exact ready.lowest_le (by simpa [lowest] using lowest.isLt)
  exact congrArg Fin.val (ready.polygon.heights (a₁ := lowest) (a₂ := k) (le_antisymm ab ba))

private theorem corner_sign {ax ay bx by' cx cy e : ℝ} {w : Ordering}
    (known : (w = .lt ∧ (bx - ax) * (cy - ay) - (by' - ay) * (cx - ax) < 0) ∨
      (w = .gt ∧ 0 < (bx - ax) * (cy - ay) - (by' - ay) * (cx - ax))) :
    (if 0 < (bx - ax) * ((cy + e * cx) - (ay + e * ax)) -
      (cx - ax) * ((by' + e * bx) - (ay + e * ax)) then (1 : ℝ) else -1) =
      (if w = .gt then 1 else -1) := by
  have det : (bx - ax) * ((cy + e * cx) - (ay + e * ax)) -
      (cx - ax) * ((by' + e * bx) - (ay + e * ax)) =
      (bx - ax) * (cy - ay) - (by' - ay) * (cx - ax) := by ring
  rw [det]
  rcases known with ⟨rfl, neg⟩ | ⟨rfl, pos⟩
  · simp [neg.not_gt]
  · simp [pos]

private theorem winding_eq {a b c : Point Float} {w : Ordering}
    (ha : s.points[(s.lowest + s.points.size - 1) % s.points.size]? = some a)
    (hb : s.points[s.lowest]? = some b)
    (hc : s.points[nextVertex s.points.size s.lowest]? = some c)
    (ran : guardedOrientation a b c = some w) :
    Barish.orientationSign ready.polygon = if w = .gt then 1 else -1 := by
  let P := ready.polygon
  let k := Barish.lowestVertex P
  have hk : k.val = s.lowest := lowest_val ready
  have hp : (Barish.previousVertex P k).val = (s.lowest + s.points.size - 1) % s.points.size := by
    simp [Barish.previousVertex, hk, P, ready.points]
  have hn : (P.next k).val = nextVertex s.points.size s.lowest := (next_val ready k).trans (hk ▸ rfl)
  have h₁ := corner_value ready (Barish.previousVertex P k) (hp ▸ ha)
  have h₂ := corner_value ready k (hk ▸ hb)
  have h₃ := corner_value ready (P.next k) (hn ▸ hc)
  have ori := guardedOrientation_sound Interval.nativeContract a b c ran
  unfold Barish.orientationSign
  change (if 0 < ((P.vertex k).x - _)*(_ - _) - (_ - _)*(_ - _) then _ else _) = _
  rw [h₁,h₂,h₃]
  simp only [GuardedNode.sweepPoint]
  exact corner_sign ori

private theorem up_eq (i : ready.polygon.Index) {up : Bool}
    (ran : heightLess s.points i.val (nextVertex s.points.size i.val) = some up) :
    up = true ↔ 0 < Barish.directedHeight ready.polygon i := by
  obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp rest
  have order := (guardedHeightLess_sound Interval.nativeContract rest).trans
    (ready.height (ready.points ▸ ha) (ready.points ▸ hb)).symm
  rw [Barish.directedHeight, sub_pos, ready.polygon_vertex, ready.polygon_vertex, next_val]
  simpa only [ready.points] using order

private theorem directed_ne (i : ready.polygon.Index) : Barish.directedHeight ready.polygon i ≠ 0 := by
  intro h
  exact ready.polygon.next_ne i (ready.polygon.heights (sub_eq_zero.mp h))

-- Give the local fold step a name so its successful executions can be related
-- individually to the reference filter. The guarded executable itself is unchanged.
private abbrev recordStep (m : GuardedMap) (points : Array (Point Float)) (w : Ordering)
    (acc : TrapTable) (id : CellId) : Option TrapTable := do
  let some c := m.cell id | return acc
  let (some l, some r, some t, some b) := (c.left, c.right, c.top, c.bottom) | return acc
  let up ← heightLess points l (nextVertex points.size l)
  if up == (w == .gt) then return acc
  else return (⟨l, r, t, b⟩ : TrapRec) :: acc

private theorem recordStep_refines {m : GuardedMap} {ref : ready.polygon.IndexedMap}
    (rep : Represents m ref) {w : Ordering}
    (sign : Barish.orientationSign ready.polygon = if w = .gt then 1 else -1)
    {id : CellId} {acc out : TrapTable} (ran : recordStep m s.points w acc id = some out) :
    out = (Barish.fastRecord? (Barish.orientationSign ready.polygon) ref id).toList ++ acc := by
  unfold Barish.fastRecord? recordStep at *
  rw [cell_eq rep] at ran
  cases live : ref.map.history.cell? id with
  | none => simpa [live, Option.bind] using ran.symm
  | some c =>
    cases stored : ref.indices[id]? with
    | none => simpa [live, stored, Option.bind] using ran.symm
    | some idx =>
      simp only [live, stored, Option.map_some, bind, Option.bind] at ran ⊢
      cases hl : idx.left with
      | none => simpa [tags, hl] using ran.symm
      | some l =>
        cases hr : idx.right <;> cases ht : idx.top <;> cases hb : idx.bottom
        all_goals try
          simp [tags, hl, hr, ht, hb] at ran
          subst out
          split <;> simp [Barish.tagsRecord?, hl, hr, ht, hb]
        rename_i r t b
        simp only [tags, hl, hr, ht, hb, Option.map_some] at ran
        obtain ⟨up, hup, ran⟩ := Option.bind_eq_some_iff.mp ran
        have u := up_eq ready l hup
        have hn := directed_ne ready l
        rw [sign]
        cases up <;> cases w <;> simp_all [Barish.tagsRecord?, Option.bind, lt_of_le_of_ne]
        all_goals linarith

private theorem fold_records {α β : Type} (f : α → Option β)
    (step : List β → α → Option (List β))
    (agree : ∀ {acc i out}, step acc i = some out → out = (f i).toList ++ acc)
    {xs : List α} {acc out : List β} (ran : xs.foldlM step acc = some out) :
    out.reverse = acc.reverse ++ xs.filterMap f := by
  induction xs generalizing acc with
  | nil => cases ran; simp
  | cons i xs ih =>
    obtain ⟨next, hn, ran⟩ := Option.bind_eq_some_iff.mp ran
    rw [ih ran, agree hn]
    cases h : f i <;> simp [h]

/-- The guarded winding decision and the per-cell height branches emit
exactly the same records in the same order as the reference table reader. -/
theorem table_refines {m : GuardedMap} {ref : ready.polygon.IndexedMap}
    (rep : Represents m ref) {records : TrapTable}
    (ran : m.table s.points s.lowest = some records) : Barish.fastTrapTable ref = records := by
  obtain ⟨a, ha, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨b, hb, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨c, hc, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨w, hw, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨out, fold, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  have sign := winding_eq ready ha hb hc hw
  have result := fold_records _ (recordStep m s.points w) (recordStep_refines ready rep sign) fold
  simpa only [List.reverse_nil, List.nil_append, rep.size, Barish.fastTrapTable] using result.symm

end Seidel.IEEE.Binary64.GuardedMap
