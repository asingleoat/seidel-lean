import Seidel.CachedInsertion
import Seidel.UpdateWork
import Seidel.ThreadCost
import Seidel.ScratchSpace

namespace Seidel.Polygon.IndexedMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {P : Polygon K}

/-- Source-level observations of a single insertion. The cut allowance
counts the array and list operations and fixed-arity field predicates in
the actual cut. It is computed from the same thread as the update. -/
structure InsertionCost where
  decisions : Nat := 0
  rows : Nat := 0
  cutOps : Nat := 0
  wallOps : Nat := 0
  scratchWords : Nat := 0
  deriving Repr, DecidableEq

def InsertionCost.add (a b : InsertionCost) : InsertionCost :=
  ⟨a.decisions + b.decisions, a.rows + b.rows, a.cutOps + b.cutOps, a.wallOps + b.wallOps,
    max a.scratchWords b.scratchWords⟩

private def prepareUpperCost (m : P.IndexedMap) (i : P.Index) (start : CellId) (fresh : Bool) :
    Option (P.IndexedMap × Nat × Nat) := do
  if fresh then
    let s := P.edge i
    let (id, count) ← m.map.history.walkCount s.upper (Node.tieAlong ⟨-s.direction.x, -s.direction.y⟩)
      start m.map.history.nodes.size
    let next ← m.openWall id (P.endpointIds i).2
    return (next, count, (m.map.indexedWallCharge id).total)
  else some (m, 0, 0)

private def prepareLowerCost (m : P.IndexedMap) (i : P.Index) (start : CellId) (fresh : Bool) :
    Option ((P.IndexedMap × CellId) × Nat × Nat) := do
  let s := P.edge i
  let (id, count) ← m.map.history.walkCount s.lower (Node.tieAlong s.direction) start m.map.history.nodes.size
  if fresh then
    let next ← m.openWall id (P.endpointIds i).1
    return ((next, m.map.history.nodes.size + 1), count, (m.map.indexedWallCharge id).total)
  else return ((m, id), count, 0)

/-- Perform one indexed insertion and record the operations charged by
its directional walks and local update. -/
def insertFromCost (m : P.IndexedMap) (i : P.Index) (upperStart lowerStart : CellId) (upperNew lowerNew : Bool) :
    Option (P.IndexedMap × InsertionCost) := do
  let (upper, upperDecisions, upperWall) ← m.prepareUpperCost i upperStart upperNew
  let ((prepared, start), lowerDecisions, lowerWall) ← upper.prepareLowerCost i lowerStart lowerNew
  let rows ← prepared.map.findThreadFrom (P.edge i) start
  return (prepared.cutThread i rows,
    ⟨upperDecisions + lowerDecisions, rows.length, prepared.map.indexedCutFieldCharge (P.edge i) rows,
      upperWall + lowerWall, max 132 (prepared.map.cutScratchWords (P.edge i) rows)⟩)

omit [IsStrictOrderedRing K] in
private theorem countedLocation (m : LinkedMap K) (q d : Point K) (start : CellId)
    {out : Option (CellId × Nat)} (h : m.history.walkCount q (Node.tieAlong d) start m.history.nodes.size = out) :
    m.history.locateAlongFrom start q d = out.map Prod.fst := by
  simpa only [TrapezoidMap.locateAlongFrom, TrapezoidMap.walkCount_result] using congrArg (Option.map Prod.fst) h

omit [IsStrictOrderedRing K] in
private theorem prepareUpperCost_result (m : P.IndexedMap) (i : P.Index) (start : CellId) (fresh : Bool) :
    (m.prepareUpperCost i start fresh).map Prod.fst = m.prepareUpper i start fresh := by
  cases fresh with
  | false => rfl
  | true =>
    let s := P.edge i
    let d : Point K := ⟨-s.direction.x, -s.direction.y⟩
    cases walked : m.map.history.walkCount s.upper (Node.tieAlong d) start m.map.history.nodes.size with
    | none =>
      have located := countedLocation m.map s.upper d start walked
      dsimp only [d] at walked located
      simp [prepareUpperCost, prepareUpper, ← show s = P.edge i from rfl, walked, located, Option.bind]
    | some pair =>
      obtain ⟨id, count⟩ := pair
      have located := countedLocation m.map s.upper d start walked
      dsimp only [d] at walked located
      cases ran : m.openWall id (P.endpointIds i).2 <;>
        simp [prepareUpperCost, prepareUpper, ← show s = P.edge i from rfl,
          walked, located, ran, Option.bind]

omit [IsStrictOrderedRing K] in
private theorem prepareLowerCost_result (m : P.IndexedMap) (i : P.Index) (start : CellId) (fresh : Bool) :
    (m.prepareLowerCost i start fresh).map Prod.fst = m.prepareLower i start fresh := by
  let s := P.edge i
  cases walked : m.map.history.walkCount s.lower (Node.tieAlong s.direction) start m.map.history.nodes.size with
  | none =>
    have located := countedLocation m.map s.lower s.direction start walked
    simp [prepareLowerCost, prepareLower, ← show s = P.edge i from rfl, walked, located, Option.bind]
  | some pair =>
    obtain ⟨id, count⟩ := pair
    have located := countedLocation m.map s.lower s.direction start walked
    cases fresh with
    | false => simp [prepareLowerCost, prepareLower, ← show s = P.edge i from rfl, walked, located, Option.bind]
    | true =>
      cases ran : m.openWall id (P.endpointIds i).1 <;>
        simp [prepareLowerCost, prepareLower, ← show s = P.edge i from rfl, walked, located, ran, Option.bind]

omit [Field K] [IsStrictOrderedRing K] in
private theorem openWall_map_result {m n : P.IndexedMap} {id : CellId} {v : P.Index}
    (ran : m.openWall id v = some n) : m.map.openWall id (P.vertex v) = some n.map := by
  unfold openWall at ran
  obtain ⟨tags, _, step⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨next, opened, assembled⟩ := Option.bind_eq_some_iff.mp step
  exact opened.trans (congrArg (Option.some ∘ IndexedMap.map) (Option.some.inj assembled))

omit [IsStrictOrderedRing K] in
private theorem prepareUpperCost_spec {m n : P.IndexedMap} {i : P.Index} {start : CellId} {fresh : Bool}
    {count work : Nat} (ran : m.prepareUpperCost i start fresh = some (n, count, work))
    (neighbors : m.map.NeighborsCorrect) :
    m.map.prepareUpper (P.edge i) start fresh = some n.map ∧
      (if fresh then (m.map.history.walkCount (P.edge i).upper
        (Node.tieAlong ⟨-(P.edge i).direction.x, -(P.edge i).direction.y⟩) start m.map.history.nodes.size).map Prod.snd
        else some 0) = some count ∧ work ≤ 31 := by
  let s := P.edge i
  let d : Point K := ⟨-s.direction.x, -s.direction.y⟩
  cases fresh with
  | false =>
    obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj ran
    exact ⟨rfl, rfl, by decide⟩
  | true =>
    change (m.map.history.walkCount s.upper (Node.tieAlong d) start m.map.history.nodes.size >>= fun pair =>
      m.openWall pair.1 (P.endpointIds i).2 >>= fun next =>
        some (next, pair.2, (m.map.indexedWallCharge pair.1).total)) = some (n, count, work) at ran
    obtain ⟨⟨id, steps⟩, measured, split⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨next, wall, same⟩ := Option.bind_eq_some_iff.mp split
    obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj same
    have found : m.map.history.locateAlongFrom start s.upper d = some id := countedLocation m.map s.upper d start measured
    have raw := openWall_map_result wall
    rw [(P.endpointIds_geometry i).2] at raw
    have live := m.map.history.walk_returns_cell _ _ found
    dsimp only [d, s] at found measured
    exact ⟨by simp [LinkedMap.prepareUpper, found, raw, Option.bind],
      by simp [measured], LinkedMap.indexedWallCharge_le neighbors live⟩

omit [IsStrictOrderedRing K] in
private theorem prepareLowerCost_spec {m n : P.IndexedMap} {i : P.Index} {start id : CellId} {fresh : Bool}
    {count work : Nat} (ran : m.prepareLowerCost i start fresh = some ((n, id), count, work))
    (neighbors : m.map.NeighborsCorrect) :
    ∃ leaf, m.map.history.walkCount (P.edge i).lower (Node.tieAlong (P.edge i).direction) start m.map.history.nodes.size =
      some (leaf, count) ∧ work ≤ 31 := by
  let s := P.edge i
  change (m.map.history.walkCount s.lower (Node.tieAlong s.direction) start m.map.history.nodes.size >>= fun pair =>
    if fresh then m.openWall pair.1 (P.endpointIds i).1 >>= fun next =>
      some ((next, m.map.history.nodes.size + 1), pair.2, (m.map.indexedWallCharge pair.1).total)
    else some ((m, pair.1), pair.2, 0)) = some ((n, id), count, work) at ran
  obtain ⟨⟨leaf, steps⟩, measured, split⟩ := Option.bind_eq_some_iff.mp ran
  cases fresh with
  | false =>
    change some ((m, leaf), steps, 0) = some ((n, id), count, work) at split
    obtain ⟨_, rfl, rfl⟩ := Option.some.inj split
    exact ⟨_, measured, by decide⟩
  | true =>
    change (m.openWall leaf (P.endpointIds i).1 >>= fun next =>
      some ((next, m.map.history.nodes.size + 1), steps, (m.map.indexedWallCharge leaf).total)) =
        some ((n, id), count, work) at split
    obtain ⟨next, _, same⟩ := Option.bind_eq_some_iff.mp split
    obtain ⟨_, rfl, rfl⟩ := Option.some.inj same
    have found : m.map.history.locateAlongFrom start s.lower s.direction = some leaf :=
      countedLocation m.map s.lower s.direction start measured
    exact ⟨leaf, measured, LinkedMap.indexedWallCharge_le neighbors (m.map.history.walk_returns_cell _ _ found)⟩

/-- A charged insertion agrees with the ordinary indexed update and the
geometric observations used in the fixed-input expectation proofs. -/
structure InsertionExecution (m next : P.IndexedMap) (i : P.Index) (upperStart lowerStart : CellId)
    (upperNew lowerNew : Bool) (edges : List (Segment K)) (cost : InsertionCost) : Prop where
  executed : m.insertFromCost i upperStart lowerStart upperNew lowerNew = some (next, cost)
  ordinary : m.insertFrom i upperStart lowerStart upperNew lowerNew = some next
  root : m.insertFrom i 0 0 upperNew lowerNew = some next
  raw : m.map.insert (P.edge i) upperNew lowerNew = some next.map
  rootRows : m.map.insertWithThreadCount (P.edge i) upperNew lowerNew = some (next.map, cost.rows)
  endpoint : m.map.insertionEndpointComparisonsFrom (P.edge i) upperStart lowerStart upperNew = some cost.decisions
  cutBound : cost.cutOps ≤ 900 * cost.rows
  wallBound : cost.wallOps ≤ 62
  scratchBound : cost.scratchWords ≤ 132 + 900 * next.map.history.nodes.size
  verified : next.Verified
  correct : next.map.CorrectPrefix (P.edge i :: edges)
  keeps : ∀ {q d id}, m.DirectionalHint q d id → next.DirectionalHint q d id

theorem insertFromCost_spec {m : P.IndexedMap} {edges : List (Segment K)} (verified : m.Verified)
    (base : m.map.CorrectPrefix edges) (i : P.Index) (newEdge : P.edge i ∉ edges)
    (nc : NonCrossingPrefix (P.edge i :: edges)) (heights : DistinctVertexHeights (P.edge i :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges (P.edge i).upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges (P.edge i).lower) {upperStart lowerStart : CellId}
    (upperHint : m.DirectionalHint (P.edge i).upper
      ⟨-(P.edge i).direction.x, -(P.edge i).direction.y⟩ upperStart)
    (lowerHint : m.DirectionalHint (P.edge i).lower (P.edge i).direction lowerStart) :
    ∃ next cost, InsertionExecution m next i upperStart lowerStart upperNew lowerNew edges cost := by
  have disjoint (t : Segment K) (mem : t ∈ edges) : (P.edge i).NonCrossing t :=
    nc _ (by simp) t (by simp [mem]) (fun eq => newEdge (eq.symm ▸ mem))
  obtain ⟨sameUpper, sameLower⟩ := prepareEndpoints_eq_root verified base i newEdge nc heights upperFlag lowerFlag upperHint lowerHint
  obtain ⟨upperRaw, rawFirst, upperStage⟩ := LinkedMap.prepareUpper_spec base nc heights upperFlag
  obtain ⟨upper, rootFirst, rfl, upperIndexed⟩ := prepareUpper_verified verified base.aligned rawFirst
  obtain ⟨lowerRaw, entry, c, y, rawSecond, stage, live, bottom, strict, inside⟩ :=
    LinkedMap.prepareLower_spec upperStage nc disjoint heights lowerFlag
  obtain ⟨prepared, rootSecond, rfl, preparedIndexed⟩ := prepareLower_verified upperIndexed upperStage.aligned rawSecond
  have first := sameUpper.trans rootFirst
  have second := (sameLower _ rootFirst).trans rootSecond
  have observedFirst := (prepareUpperCost_result m i upperStart upperNew).trans first
  obtain ⟨⟨u, decisionsUp, wallUp⟩, ranFirst, eqFirst⟩ := Option.map_eq_some_iff.mp observedFirst
  change u = upper at eqFirst
  subst u
  have observedSecond := (prepareLowerCost_result upper i lowerStart lowerNew).trans second
  obtain ⟨⟨down, decisionsLo, wallLo⟩, ranSecond, eqSecond⟩ := Option.map_eq_some_iff.mp observedSecond
  change down = (prepared, entry) at eqSecond
  subst down
  obtain ⟨rawUpper, upCount, upBound⟩ := prepareUpperCost_spec ranFirst base.neighbors
  obtain ⟨_, loCount, loBound⟩ := prepareLowerCost_spec ranSecond upperStage.neighbors
  obtain ⟨rows, traced⟩ := LinkedMap.findThreadFrom_succeeds_of_geometry stage.prepared disjoint heights strict ⟨c, live, inside⟩
  have threaded : prepared.map.Threaded edges (P.edge i) rows :=
    ⟨stage.prepared, stage.locates, nc.mono (fun _ ht => List.mem_cons_of_mem _ ht), disjoint, heights,
      entry, c, y, live, bottom, strict, inside, traced⟩
  let next := prepared.cutThread i rows
  let cost : InsertionCost := ⟨decisionsUp + decisionsLo, rows.length,
    prepared.map.indexedCutFieldCharge (P.edge i) rows, wallUp + wallLo,
    max 132 (prepared.map.cutScratchWords (P.edge i) rows)⟩
  have rawIns : m.map.insert (P.edge i) upperNew lowerNew = some next.map := by
    simp [LinkedMap.insert, LinkedMap.insertFrom, rawFirst, rawSecond, traced, next, cutThread, Option.bind]
  refine ⟨next, cost, ?_⟩
  refine ⟨?_, ?_, ?_, rawIns, ?_, ?_, threaded.indexedCutFieldCharge_le stage.aligned, Nat.add_le_add upBound loBound, ?_,
    cutThread_verified preparedIndexed i rows threaded.live threaded.unique_sources, threaded.cut_correctPrefix stage, ?_⟩
  · simp [insertFromCost, ranFirst, ranSecond, traced, next, cost, Option.bind]
  · simp [insertFrom, first, second, traced, next, Option.bind]
  · simp [insertFrom, rootFirst, rootSecond, traced, next, Option.bind]
  · simp [LinkedMap.insertWithThreadCount, rawFirst, rawSecond, traced, next, cost, cutThread, Option.bind]
  · cases upperNew with
    | false =>
      have zero : 0 = decisionsUp := Option.some.inj upCount
      simp [LinkedMap.insertionEndpointComparisonsFrom, rawUpper, loCount, cost, ← zero, Option.bind]
    | true =>
      simp only [↓reduceIte] at upCount
      simp [LinkedMap.insertionEndpointComparisonsFrom, upCount, rawUpper, loCount, cost, Option.bind]
  · have rowsFit := threaded.rowCount_le_history
    have cut := threaded.cutScratchWords_le stage.aligned
    simp only [cost, next, cutThread, cutThreadWith, LinkedMap.cutThread_history, TrapezoidMap.applyThread_nodes_size]
    omega
  · exact fun h => h.extend (LinkedMap.insert_preserves_decisions base newEdge nc heights upperFlag lowerFlag rawIns)

end Seidel.Polygon.IndexedMap
