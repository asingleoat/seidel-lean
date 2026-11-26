import Seidel.IEEE.GuardedTopology
import Seidel.IEEE.GuardedEdgeRef
import Seidel.ThreadGeometry

namespace Seidel.IEEE.Binary64.GuardedMap

open private LinkedMap.walkThread_of_path from Seidel.Neighbors

private theorem path_suffix {m : LinkedMap ℝ} {e : Segment ℝ} {start : CellId}
    {rows : List (CellId × Trapezoid ℝ)} (h : m.ThreadPath e start rows) {id : CellId}
    (mem : id ∈ rows.map Prod.fst) :
    ∃ suffix, m.ThreadPath e id suffix ∧ suffix.length ≤ rows.length := by
  induction h with
  | last =>
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at mem
    subst id
    exact ⟨_, .last ‹_› ‹_› ‹_›, le_rfl⟩
  | step hc ht below jump path ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst id
      exact ⟨_, .step hc ht below jump path, le_rfl⟩
    · obtain ⟨suffix, near, length⟩ := ih later
      exact ⟨suffix, near, length.trans (by simp)⟩

private theorem path_nodup {m : LinkedMap ℝ} {e : Segment ℝ} {start : CellId}
    {rows : List (CellId × Trapezoid ℝ)} (h : m.ThreadPath e start rows) :
    (rows.map Prod.fst).Nodup := by
  induction h with
  | last => simp
  | @step id cell wall next rest hc ht below jump path ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    intro loop
    obtain ⟨suffix, near, length⟩ := path_suffix path loop
    have all : m.ThreadPath e id ((id, cell) :: rest) := .step hc ht below jump path
    let fuel := rest.length + 1
    have a := LinkedMap.walkThread_of_path all (fuel := fuel) (by simp [fuel])
    have b := LinkedMap.walkThread_of_path near (fuel := fuel) (by unfold fuel; omega)
    have same := Option.some.inj (a.symm.trans b)
    rw [← same] at length
    simp at length

variable {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)

private theorem locate_endpoints {m : GuardedMap} {ref : ready.polygon.IndexedMap}
    (rep : Represents m ref) {a b : ready.polygon.Index}
    {start id : Nat} (ran : GuardedNode.locateAlong s.points m.nodes a.val b.val start = some id) :
    ref.map.history.locateAlongFrom start (ready.polygon.vertex a)
      ⟨(ready.polygon.vertex b).x - (ready.polygon.vertex a).x,
        (ready.polygon.vertex b).y - (ready.polygon.vertex a).y⟩ = some id := by
  rw [ready.points] at ran
  have handles : ∀ {i : Nat} {g}, m.nodes[i]? = some g →
      ∃ n, ref.map.history.nodes[i]? = some n ∧ GuardedNode.Presents s.vertex g n := by
    intro i g h
    obtain ⟨n, hn, eq⟩ := rep.nodes h
    exact ⟨n, hn, vertex_eq_sweep ready ▸ eq⟩
  have laws := GuardedNode.locateAlong_refines Interval.nativeContract input ready.coord
    ready.height ready.distinct m.nodes ref.map.history rep.size handles ran
  simpa only [← vertex_eq_sweep ready, vertex_index] using laws

private theorem prepareUpper_refines {m n : GuardedMap} {ref : ready.polygon.IndexedMap}
    (rep : Represents m ref) (verified : ref.Verified) (aligned : ref.map.links.size = ref.map.history.nodes.size)
    (i : ready.polygon.Index) (hint : Nat) (fresh : Bool)
    (ran : m.prepareUpper s.points (endpointWords ready.polygon i) hint fresh = some n) :
    ∃ r, ref.prepareUpper i hint fresh = some r ∧ Represents n r ∧ r.Verified ∧
      r.map.links.size = r.map.history.nodes.size := by
  cases fresh
  · cases ran
    exact ⟨_, rfl, rep, verified, aligned⟩
  · have direction := ready.polygon.endpointIds_geometry i
    simp only [prepareUpper, ite_true, endpointWords] at ran
    obtain ⟨id, locate, opened⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨r, wall, rep', checked, aligned'⟩ := openWall_refines rep verified aligned opened
    have found := locate_endpoints ready rep locate
    rw [direction.1, direction.2] at found
    refine ⟨r, ?_, rep', checked, aligned'⟩
    simp only [Polygon.IndexedMap.prepareUpper, ite_true, Segment.direction, neg_sub, found,
      bind, Option.bind]
    exact wall

private theorem prepareLower_refines {m n : GuardedMap} {ref : ready.polygon.IndexedMap}
    (rep : Represents m ref) (verified : ref.Verified) (aligned : ref.map.links.size = ref.map.history.nodes.size)
    (i : ready.polygon.Index) (hint : Nat) (fresh : Bool) {entry : Nat}
    (ran : m.prepareLower s.points (endpointWords ready.polygon i) hint fresh = some (n, entry)) :
    ∃ r, ref.prepareLower i hint fresh = some (r, entry) ∧ Represents n r ∧ r.Verified ∧
      r.map.links.size = r.map.history.nodes.size := by
  have direction := ready.polygon.endpointIds_geometry i
  simp only [prepareLower, endpointWords] at ran
  obtain ⟨id, locate, rest⟩ := Option.bind_eq_some_iff.mp ran
  have found := locate_endpoints ready rep locate
  rw [direction.1, direction.2] at found
  cases fresh
  · cases rest
    exact ⟨_, by simp [Polygon.IndexedMap.prepareLower, Segment.direction, found, Option.bind],
      rep, verified, aligned⟩
  · simp only [ite_true] at rest
    obtain ⟨opened, wall, next⟩ := Option.bind_eq_some_iff.mp rest
    cases next
    obtain ⟨r, hr, rep', checked, aligned'⟩ := openWall_refines rep verified aligned wall
    exact ⟨r, by simp [Polygon.IndexedMap.prepareLower, Segment.direction, found, hr,
      ← rep.size, Option.bind], rep', checked, aligned'⟩

/-- A completed guarded insertion agrees with the exact indexed update
from the same two history hints, opening walls and repairing all links. -/
theorem insertFrom_refines {m out : GuardedMap} {ref : ready.polygon.IndexedMap}
    (rep : Represents m ref) (verified : ref.Verified) (aligned : ref.map.links.size = ref.map.history.nodes.size)
    {edges : Array Edge} (ids : EdgeIds ready.polygon edges) (i : ready.polygon.Index)
    (upHint downHint : Nat) (upperNew lowerNew : Bool)
    (ran : m.insertFrom s.points edges s.boxes i.val upHint downHint upperNew lowerNew = some out) :
    ∃ r, ref.insertFrom i upHint downHint upperNew lowerNew = some r ∧ Represents out r ∧
      r.Verified ∧ r.map.links.size = r.map.history.nodes.size := by
  simp only [insertFrom, ids.read, bind, Option.bind] at ran
  obtain ⟨up, openedUp, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨prepared, entry⟩, openedLo, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rows, threaded, cutDone⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rUp, hu, upRep, upV, upAligned⟩ :=
    prepareUpper_refines ready rep verified aligned i upHint upperNew openedUp
  obtain ⟨rPre, hp, preRep, preV, preAligned⟩ :=
    prepareLower_refines ready upRep upV upAligned i downHint lowerNew openedLo
  have ht := thread_refines ids.geometry (boxes_geometry ready) (ready.points ▸ height_geometry ready)
    prepared rPre.map preRep.links (represented_cells preRep preV geometry_tags)
    i.val (endpointWords ready.polygon i).2 (ids.geometry (ids.read i)).2
    (represented_top_id preRep preV (ready.polygon.endpointIds i).2)
    prepared.nodes.size entry threaded
  have exactRows : rPre.map.findThreadFrom (ready.polygon.edge i) entry =
      some (rows.map fun r => (r.1, geometry (vertex ready.polygon) (exactEdge ready.polygon) r.2)) := by
    simpa [LinkedMap.findThreadFrom, preRep.size] using ht
  have path := (LinkedMap.findThreadFrom_spec.mp exactRows).1
  have unique : (rows.map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using path_nodup path
  obtain ⟨newRep, newVerified, newAligned⟩ :=
    cut_refines_rows preRep preV preAligned ids.geometry (boxes_geometry ready) geometry_tags
      i rows (thread_rows_live prepared _ _ threaded) unique cutDone
  refine ⟨_, ?_, newRep, newVerified, newAligned⟩
  simp [Polygon.IndexedMap.insertFrom, hu, hp, exactRows, Option.bind]

end Seidel.IEEE.Binary64.GuardedMap
