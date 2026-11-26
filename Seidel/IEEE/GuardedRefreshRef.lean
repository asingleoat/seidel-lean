import Seidel.IEEE.GuardedAnchorRef

namespace Seidel.IEEE.Binary64.GuardedMap

open Polygon.IndexedMap (PhaseTrace EdgeHints)
open private Hints scanBoundary anchor buckets from Seidel.IEEE.GuardedMap
open private Polygon.IndexedMap.marked Polygon.IndexedMap.markInserted Polygon.IndexedMap.scanBoundary
  Polygon.IndexedMap.emptyPhaseTrace Polygon.IndexedMap.PhaseTrace.record Polygon.IndexedMap.EdgeHints.ofTrace
  from Seidel.BoundaryTrace

/-- Original-cell IDs in the upper and lower hint slots of the reference cache. -/
def hintWords (cache : PhaseTrace) : Hints :=
  cache.hints.map (Option.map fun h => (h.upper, h.lower))

private theorem boundaryOrder_words (p : Polygon ℝ) (first : p.Index) :
    (p.boundaryOrder first).map Fin.val =
      (List.range p.vertices.size).map fun k => (first.val + k) % p.vertices.size := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Polygon.boundaryOrder, finCycle_apply, Fin.val_add, Nat.add_comm]

private theorem up_dir (p : Polygon ℝ) (i : p.Index) :
    (if (endpointWords p i).1 == i.val then .up else .down : LinkedMap.SweepDir) = p.sweepDir i := by
  have ne : (p.next i).val ≠ i.val := fun eq => p.next_ne i (Fin.ext eq)
  by_cases less : (p.vertex i).y < (p.vertex (p.next i)).y <;>
    simp [endpointWords, Polygon.endpointIds, Polygon.sweepDir, less, ne]

variable {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)
variable {es : Array Edge} {m : GuardedMap} {ref : ready.polygon.IndexedMap}

private theorem readOnly_refines (ids : EdgeIds ready.polygon es) (rep : Represents m ref)
    (verified : ref.Verified) (i : ready.polygon.Index) (start dest : CellId)
    (ran : m.trace input es s.boxes i.val (nextVertex input.size i.val)
      ((endpointWords ready.polygon i).1 == i.val) m.nodes.size start = some dest) :
    ∃ count, (ready.polygon.sweepDir i).readOnlyThread ref.map (ready.polygon.edge i) start =
      some (dest, count) := by
  let p := ready.polygon
  let up := (endpointWords p i).1 == i.val
  have ending : (if up then .up else .down : LinkedMap.SweepDir).finish (exactEdge p i.val) =
      vertex p (nextVertex input.size i.val) := by
    rw [show (if up then .up else .down : LinkedMap.SweepDir) = p.sweepDir i from up_dir p i,
      exactEdge_index, nextVertex_index ready i, vertex_index, (p.sweepDir_endpoints i).2]
  have mapped := trace_refines ids.geometry (boxes_geometry ready) (height_geometry ready) m ref.map
    rep.links (represented_cells rep verified geometry_tags) i.val _ up ending m.nodes.size start 0 ran
  rw [show (if up then .up else .down : LinkedMap.SweepDir) = p.sweepDir i from up_dir p i,
      exactEdge_index, rep.size] at mapped
  obtain ⟨⟨_, count⟩, got, rfl⟩ := Option.map_eq_some_iff.mp mapped
  exact ⟨count, got⟩

private theorem scan_refines (ids : EdgeIds ready.polygon es) (rep : Represents m ref)
    (verified : ref.Verified)
    (nonempty : ∀ {id c}, ref.map.history.cell? id = some c → ∃ p, c.Interior p)
    (flags : Array Bool) (todo : List ready.polygon.Index) (carry : Option CellId) {hints : Hints}
    (ran : scanBoundary m input es s.boxes flags (buckets m input.size) (todo.map Fin.val) carry = some hints) :
    ∃ cache, Polygon.IndexedMap.scanBoundary ref flags ref.wallBuckets todo carry = some cache ∧
      hints = hintWords cache := by
  induction todo generalizing carry hints with
  | nil =>
    cases ran
    refine ⟨_, rfl, ?_⟩
    simp [hintWords]
  | cons i rest ih =>
    by_cases marked : flags[i.val]?.getD false = true
    · simp only [List.map_cons, scanBoundary, marked, ite_true] at ran
      simpa [Polygon.IndexedMap.scanBoundary, Polygon.IndexedMap.marked, marked] using ih _ ran
    · simp only [List.map_cons, scanBoundary, marked, Bool.false_eq_true, ite_false, ids.read, bind, Option.bind_some] at ran
      obtain ⟨candidate, anchored, restRun⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨origin, pick, restRun⟩ := Option.bind_eq_some_iff.mp restRun
      obtain ⟨dest, traced, restRun⟩ := Option.bind_eq_some_iff.mp restRun
      obtain ⟨tail, tailRun, updated⟩ := Option.bind_eq_some_iff.mp restRun
      cases updated
      have found := anchor_at_edge ready ids rep verified nonempty i anchored
      obtain ⟨count, traceEq⟩ := readOnly_refines ready ids rep verified i origin dest traced
      obtain ⟨cache, tailEq, rfl⟩ := ih _ tailRun
      refine ⟨Polygon.IndexedMap.PhaseTrace.record cache i
        (Polygon.IndexedMap.EdgeHints.ofTrace (ready.polygon.sweepDir i) origin dest) count, ?_, ?_⟩
      · simp only [Polygon.IndexedMap.scanBoundary, Polygon.IndexedMap.marked, marked, Bool.false_eq_true,
          ite_false, found, pick, bind, Option.bind, traceEq, tailEq]
        rfl
      · rw [← up_dir]
        cases (endpointWords ready.polygon i).1 == i.val <;>
          simp [hintWords, Polygon.IndexedMap.PhaseTrace.record, Polygon.IndexedMap.EdgeHints.ofTrace]

/-- A completed guarded phase scan returns the same directional hints as the
reference cache for every edge of the fixed boundary. -/
theorem refresh_refines (rep : Represents m ref) (verified : ref.Verified)
    (nonempty : ∀ {id c}, ref.map.history.cell? id = some c → ∃ p, c.Interior p)
    (ids : EdgeIds ready.polygon es) (old : List ready.polygon.Index) {hints : Hints}
    (ran : m.refresh s.points es s.boxes (Polygon.IndexedMap.markInserted old)
      (old.head?.map Fin.val) = some hints) :
    ∃ cache, ref.cachePhase old = some cache ∧ hints = hintWords cache := by
  rw [ready.points] at ran
  cases old with
  | nil =>
    cases ran
    refine ⟨_, rfl, ?_⟩
    simp [hintWords, Polygon.IndexedMap.emptyPhaseTrace]
  | cons first rest =>
    change scanBoundary m input es s.boxes _ (buckets m input.size)
        ((List.range input.size).map fun k => (first.val + k) % input.size) none = some hints at ran
    have order := (boundaryOrder_words ready.polygon first).trans
      (congrArg (fun n => (List.range n).map fun k => (first.val + k) % n) ready.polygon_size)
    rw [← order] at ran
    obtain ⟨cache, scanned, same⟩ := scan_refines ready ids rep verified nonempty _ _ _ ran
    exact ⟨cache, scanned, same⟩

end Seidel.IEEE.Binary64.GuardedMap
