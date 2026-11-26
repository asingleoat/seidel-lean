import Seidel.IEEE.GuardedMapRef

namespace Seidel.IEEE.Binary64.GuardedMap

open private nextCell from Seidel.IEEE.GuardedMap
open private nextCell_refines crossed_wall from Seidel.IEEE.GuardedMapRef
open private LinkedMap.SweepDir.walkTo from Seidel.ReadOnlyThread

/-- Charge each inspected row, including the last row of a trace that
declines because a height or neighbor decision is unresolved. -/
def traceRows (m : GuardedMap) (points : Array (Point Float)) (edges : Array Edge)
    (boxes : Array Box) (edge finish : Nat) (up : Bool) : Nat → CellId → Nat
  | 0, _ => 0
  | fuel + 1, id =>
    match m.cell id with
    | none => 0
    | some c =>
      let onward := do
        let wall ← if up then c.top else c.bottom
        let crosses ← if up then heightLess points wall finish else heightLess points finish wall
        if crosses then nextCell m edges boxes edge wall id up else none
      match onward with
      | none => 1
      | some next => traceRows m points edges boxes edge finish up fuel next + 1

private theorem walkTo_min {r : LinkedMap ℝ} {d : LinkedMap.SweepDir} {s : Segment ℝ}
    {fuel start count dest rows : Nat}
    (ran : LinkedMap.SweepDir.walkTo d r s fuel start count = some (dest, rows)) : count + 1 ≤ rows := by
  induction fuel generalizing start count with
  | zero => contradiction
  | succ fuel ih =>
    simp only [LinkedMap.SweepDir.walkTo] at ran
    obtain ⟨c, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    split at rest
    · cases rest
      omega
    · obtain ⟨next, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      exact Nat.le_trans (Nat.le_succ _) (ih rest)

/-- A guarded trace visits at most the exact row count. When the trace
completes, its destination and number of rows agree with exact replay. -/
theorem traceRows_refines {es : Array Edge} {boxes : Array Box} {v : Nat → Point ℝ}
    {e : Nat → Segment ℝ} (he : EdgeGeometry es v e) (hb : BoxGeometry boxes v)
    {points : Array (Point Float)} (hv : HeightGeometry points v)
    (m : GuardedMap) (r : LinkedMap ℝ) (links : m.links = r.links)
    (cells : ∀ i, (m.cell i).map (geometry v e) = r.history.cell? i)
    (edge finish : Nat) (up : Bool)
    (ending : (if up then .up else .down : LinkedMap.SweepDir).finish (e edge) = v finish)
    (fuel start count : Nat) {dest rows : Nat}
    (ref : LinkedMap.SweepDir.walkTo (if up then .up else .down) r (e edge) fuel start count =
      some (dest, rows)) :
    count + traceRows m points es boxes edge finish up fuel start ≤ rows ∧
      ∀ actual, trace m points es boxes edge finish up fuel start = some actual →
        actual = dest ∧ count + traceRows m points es boxes edge finish up fuel start = rows := by
  induction fuel generalizing start count with
  | zero => contradiction
  | succ fuel ih =>
    have lower := walkTo_min ref
    cases hc : m.cell start with
    | none => simpa [traceRows, trace, hc] using Nat.le_trans (Nat.le_succ _) lower
    | some c =>
      have hr : r.history.cell? start = some (geometry v e c) := by simp [← cells, hc]
      simp only [LinkedMap.SweepDir.walkTo, hr, bind, Option.bind,
        crossed_wall v e edge finish up ending c] at ref
      cases wall : (if up then c.top else c.bottom) with
      | none =>
        simp only [wall] at ref
        obtain ⟨rfl, rfl⟩ := ref
        cases up <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] at wall <;>
          simp [traceRows, trace, hc, wall, Option.bind]
      | some w =>
        let decision := if up then heightLess points w finish else heightLess points finish w
        cases checked : decision with
        | none =>
          cases up <;>
            simp only [decision, Bool.false_eq_true, ite_false, ite_true] at checked wall <;>
            simp [traceRows, trace, hc, wall, checked, Option.bind, lower]
        | some go =>
          have tested : go = true ↔
              (if up then (v w).y < (v finish).y else (v finish).y < (v w).y) := by
            cases up <;> exact hv checked
          cases go
          · have stop : ¬ (if up then (v w).y < (v finish).y else (v finish).y < (v w).y) :=
              fun h => Bool.false_ne_true (tested.mpr h)
            have same : dest = start ∧ rows = count+1 := by
              simpa only [wall, Option.bind, stop, ite_false, pure, Option.some.injEq, Prod.mk.injEq] using ref.symm
            obtain ⟨rfl, rfl⟩ := same
            cases up <;>
              simp only [decision, Bool.false_eq_true, ite_false, ite_true] at checked wall <;>
              simp [traceRows, trace, hc, wall, checked, Option.bind]
          · have cross := tested.mp rfl
            cases jump : nextCell m es boxes edge w start up with
            | none =>
              cases up <;>
                simp only [decision, Bool.false_eq_true, ite_false, ite_true] at checked wall <;>
                simp [traceRows, trace, hc, wall, checked, Option.bind, jump, lower]
            | some next =>
              have good := nextCell_refines he hb m r links cells edge w start up jump
              simp only [wall, cross, ite_true, good] at ref
              obtain ⟨bound, same⟩ := ih next (count+1) ref
              have rowCount : traceRows m points es boxes edge finish up (fuel+1) start =
                  traceRows m points es boxes edge finish up fuel next + 1 := by
                cases up <;>
                  simp only [decision, Bool.false_eq_true, ite_false, ite_true] at checked wall <;>
                  simp [traceRows, hc, wall, checked, Option.bind, jump]
              rw [rowCount]
              refine ⟨by omega, fun actual run => ?_⟩
              have step : trace m points es boxes edge finish up fuel next = some actual := by
                cases up <;>
                  simp only [decision, Bool.false_eq_true, ite_false, ite_true] at checked wall <;>
                  simpa [trace, hc, wall, checked, Option.bind, jump] using run
              obtain ⟨found, cost⟩ := same actual step
              exact ⟨found, by omega⟩

end Seidel.IEEE.Binary64.GuardedMap
