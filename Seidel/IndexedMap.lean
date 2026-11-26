import Seidel.PolygonBuild

namespace Seidel.Polygon

open TrapezoidMap

variable {K : Type} [Field K] [LinearOrder K]

/-- Original vertex IDs for the two endpoints of a sweepline edge, ordered
from lower to higher. -/
def endpointIds (P : Polygon K) (i : P.Index) : P.Index × P.Index :=
  if (P.vertex i).y < (P.vertex (P.next i)).y then (i, P.next i) else (P.next i, i)

omit [Field K] in
theorem endpointIds_geometry (P : Polygon K) (i : P.Index) :
    P.vertex (P.endpointIds i).1 = (P.edge i).lower ∧ P.vertex (P.endpointIds i).2 = (P.edge i).upper := by
  unfold endpointIds Polygon.edge Segment.between
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Original polygon IDs for the four bounds of a cell. The two walls name
vertices, and the two lateral bounds name directed polygon edges. -/
structure CellIndices (P : Polygon K) where
  bottom : Option P.Index := none
  top : Option P.Index := none
  left : Option P.Index := none
  right : Option P.Index := none

/-- An edge table over a finite, distinct-height vertex table. Each support
has a unique ID and its ordered endpoints are original vertex IDs. -/
class EdgeFamily (P : Polygon K) where
  edge : P.Index → Segment K
  endpointIds : P.Index → P.Index × P.Index
  endpointIds_geometry (i : P.Index) :
    P.vertex (endpointIds i).1 = (edge i).lower ∧ P.vertex (endpointIds i).2 = (edge i).upper
  edge_injective : Function.Injective edge

/-- The usual single boundary cycle is one choice of edge table. -/
@[instance_reducible] def boundaryFamily (P : Polygon K) : EdgeFamily P :=
  ⟨P.edge, P.endpointIds, P.endpointIds_geometry, P.edge_injective⟩

def CellIndices.geometryWith {P : Polygon K} (edge : P.Index → Segment K)
    (tags : P.CellIndices) : Trapezoid K :=
  ⟨tags.bottom.map P.vertex, tags.top.map P.vertex, tags.left.map edge, tags.right.map edge⟩

def CellIndices.geometry {P : Polygon K} (tags : P.CellIndices) : Trapezoid K :=
  ⟨tags.bottom.map P.vertex, tags.top.map P.vertex, tags.left.map P.edge, tags.right.map P.edge⟩

/-- A trapezoidation with parallel cell metadata. Keeping IDs during updates
allows retrieving original edges and vertices by array lookup. -/
structure IndexedMap (P : Polygon K) where
  map : LinkedMap K
  indices : Array P.CellIndices

namespace IndexedMap

variable {P : Polygon K}

def VerifiedWith (edge : P.Index → Segment K) (m : P.IndexedMap) : Prop :=
  m.indices.size = m.map.history.nodes.size ∧
    ∀ {id c}, m.map.history.cell? id = some c →
      ∃ tags, m.indices[id]? = some tags ∧ tags.geometryWith edge = c

def Verified (m : P.IndexedMap) : Prop :=
  m.indices.size = m.map.history.nodes.size ∧
    ∀ {id c}, m.map.history.cell? id = some c →
      ∃ tags, m.indices[id]? = some tags ∧ tags.geometry = c

def empty (P : Polygon K) : P.IndexedMap := ⟨LinkedMap.empty, #[{}]⟩

omit [Field K] in
theorem empty_verified (P : Polygon K) : (empty P).Verified := by
  refine ⟨rfl, ?_⟩
  intro id c live
  obtain ⟨rfl, rfl⟩ := TrapezoidMap.empty_cell_cases live
  exact ⟨{}, rfl, rfl⟩

/-- When opening an endpoint wall, add its vertex ID to each child. -/
def openWall (m : P.IndexedMap) (id : CellId) (v : P.Index) : Option P.IndexedMap := do
  let tags ← m.indices[id]?
  let n ← m.map.openWall id (P.vertex v)
  return ⟨n, (m.indices.push { tags with top := some v }).push { tags with bottom := some v }⟩

omit [Field K] in
theorem openWall_verifiedWith {edge : P.Index → Segment K} {m : P.IndexedMap} (verified : m.VerifiedWith edge)
    (aligned : m.map.links.size = m.map.history.nodes.size)
    {id : CellId} {c : Trapezoid K} (live : m.map.history.cell? id = some c)
    {v : P.Index} {n : LinkedMap K} (opened : m.map.openWall id (P.vertex v) = some n) :
    ∃ next, m.openWall id v = some next ∧ next.map = n ∧ next.VerifiedWith edge := by
  obtain ⟨tags, stored, geometry⟩ := verified.2 live
  let below := { tags with top := some v }
  let above := { tags with bottom := some v }
  let next : P.IndexedMap := ⟨n, (m.indices.push below).push above⟩
  refine ⟨next, by simp [openWall, stored, opened, Option.bind, next, below, above], rfl, ?_⟩
  constructor
  · obtain ⟨updated, ran, graph, _⟩ := LinkedMap.openWall_at_live live aligned (P.vertex v)
    have eq := Option.some.inj (ran.symm.trans opened)
    subst n
    simp [next, graph, TrapezoidMap.split, verified.1, Nat.add_assoc]
  · intro j d cell
    have allCells := LinkedMap.openWall_cells (j := j) aligned live opened
    change n.history.cell? j = some d at cell
    rw [allCells] at cell
    split_ifs at cell with hi lo gone
    · have e := Option.some.inj cell
      subst d
      have addr : j = m.indices.size + 1 := hi.trans (congrArg (· + 1) verified.1).symm
      exact ⟨above, by
          rw [addr]
          change ((m.indices.push below).push above)[m.indices.size + 1]? = _
          rw [Array.getElem?_push]
          simp,
        by rw [← geometry]; rfl⟩
    · have e := Option.some.inj cell
      subst d
      have addr : j = m.indices.size := lo.trans verified.1.symm
      exact ⟨below, by simp [next, addr, Array.getElem?_push],
        by rw [← geometry]; rfl⟩
    · obtain ⟨old, atOld, oldGeometry⟩ := verified.2 cell
      exact ⟨old, by simp [next, Array.getElem?_push, verified.1, atOld, hi, lo], oldGeometry⟩

omit [Field K] in
theorem openWall_verified {m : P.IndexedMap} (verified : m.Verified)
    (aligned : m.map.links.size = m.map.history.nodes.size)
    {id : CellId} {c : Trapezoid K} (live : m.map.history.cell? id = some c)
    {v : P.Index} {n : LinkedMap K} (opened : m.map.openWall id (P.vertex v) = some n) :
    ∃ next, m.openWall id v = some next ∧ next.map = n ∧ next.Verified :=
  openWall_verifiedWith (edge := P.edge) verified aligned live opened

private def runIndices (m : P.IndexedMap) (edgeId : P.Index) (side : CutSide) (run : CutRun K) : P.CellIndices :=
  let lo := (run.sourcesRev.getLast?.bind (fun i => m.indices[i]?)).getD {}
  let hi := (run.sourcesRev.head?.bind (fun i => m.indices[i]?)).getD {}
  match side with
  | .left => { lo with top := hi.top, right := some edgeId }
  | .right => { lo with top := hi.top, left := some edgeId }

/-- Cut runs inherit their lower wall from the first source and their upper
wall from the last. Each newly created lateral support is tagged by the
inserted edge's original ID. -/
def cutThreadWith (edge : P.Index → Segment K) (m : P.IndexedMap) (edgeId : P.Index)
    (rows : List (CellId × Trapezoid K)) : P.IndexedMap :=
  let s := edge edgeId
  let indices := (cutRuns s .left rows).foldl
    (fun tags run => tags.push (m.runIndices edgeId .left run)) m.indices
  let indices := (cutRuns s .right rows).foldl
    (fun tags run => tags.push (m.runIndices edgeId .right run)) indices
  ⟨m.map.cutThread s rows, indices⟩

def cutThread (m : P.IndexedMap) (edgeId : P.Index) (rows : List (CellId × Trapezoid K)) : P.IndexedMap :=
  m.cutThreadWith P.edge edgeId rows

@[simp] theorem cutThreadWith_map (edge : P.Index → Segment K) (m : P.IndexedMap)
    (i : P.Index) (rows : List (CellId × Trapezoid K)) :
    (m.cutThreadWith edge i rows).map = m.map.cutThread (edge i) rows := rfl

omit [Field K] in
private theorem trapezoid_eq {a b : Trapezoid K} (bottom : a.bottom = b.bottom) (top : a.top = b.top)
    (left : a.left = b.left) (right : a.right = b.right) : a = b := by
  cases a; cases b; simp_all

omit [Field K] in
private theorem runIndices_geometryWith {edge : P.Index → Segment K} {m : P.IndexedMap}
    (verified : m.VerifiedWith edge) (edgeId : P.Index) (side : CutSide) {rows : List (CellId × Trapezoid K)}
    (live : ∀ row ∈ rows, m.map.history.cell? row.1 = some row.2)
    {run : CutRun K} (mem : run ∈ cutRuns (edge edgeId) side rows) :
    (m.runIndices edgeId side run).geometryWith edge = run.cell := by
  obtain ⟨block, formed, contained⟩ := (cutRuns_partition (edge edgeId) side rows).member mem
  obtain ⟨lo, loMem, hi, hiMem, firstId, lastId, low, high⟩ := formed.bound_sources
  obtain ⟨first, atFirst, gFirst⟩ := verified.2 (live lo (contained loMem))
  obtain ⟨last, atLast, gLast⟩ := verified.2 (live hi (contained hiMem))
  obtain ⟨left, right⟩ := formed.supports lo loMem
  have b := low.trans (congrArg Trapezoid.bottom gFirst).symm
  have t := high.trans (congrArg Trapezoid.top gLast).symm
  have l := congrArg Trapezoid.left gFirst
  have r := congrArg Trapezoid.right gFirst
  cases side with
  | left =>
    simp only [runIndices, firstId, lastId, Option.bind, atFirst, atLast, Option.getD_some]
    exact trapezoid_eq b.symm t.symm (l.trans left.symm) right.symm
  | right =>
    simp only [runIndices, firstId, lastId, Option.bind, atFirst, atLast, Option.getD_some]
    exact trapezoid_eq b.symm t.symm left.symm (r.trans right.symm)

/-- The parallel IDs continue to encode exactly the live cells after cutting
and coalescing. -/
theorem cutThread_verifiedWith {edge : P.Index → Segment K} {m : P.IndexedMap}
    (verified : m.VerifiedWith edge) (edgeId : P.Index) (rows : List (CellId × Trapezoid K)) (live : ∀ row ∈ rows, m.map.history.cell? row.1 = some row.2)
    (distinct : (rows.map Prod.fst).Nodup) : (m.cutThreadWith edge edgeId rows).VerifiedWith edge := by
  let s := edge edgeId
  let left := cutRuns s .left rows
  let right := cutRuns s .right rows
  let loTags := (left.map (m.runIndices edgeId .left)).toArray
  let hiTags := (right.map (m.runIndices edgeId .right)).toArray
  let n := m.cutThreadWith edge edgeId rows
  have indexTable : n.indices = m.indices ++ loTags ++ hiTags := by
    simp only [n, cutThreadWith, List.foldl_push_eq_append, left, right, loTags, hiTags, s]
  have graph : n.map.history = m.map.history.applyThread s rows := rfl
  have leftSize : loTags.size = left.length := by simp [loTags]
  have rightSize : hiTags.size = right.length := by simp [hiTags]
  have inRange : ∀ i ∈ rows.map Prod.fst, i < m.map.history.nodes.size := by
    intro i hi
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp hi
    exact TrapezoidMap.cell_lt_size (live row member)
  change n.VerifiedWith edge
  refine ⟨?_, ?_⟩
  · simp [indexTable, graph, applyThread_nodes_size, verified.1, leftSize, rightSize, left, right, Nat.add_assoc]
  · intro id c cell
    rw [graph] at cell
    rcases m.map.history.applyThread_cell_cases s rows inRange distinct cell with
      ⟨old, _⟩ | ⟨j, run, index, address, rfl⟩ | ⟨j, run, index, address, rfl⟩
    · obtain ⟨tags, stored, geometry⟩ := verified.2 old
      have fits : id < m.indices.size := verified.1.symm ▸ TrapezoidMap.cell_lt_size old
      have firstFit : id < (m.indices ++ loTags).size :=
        fits.trans_le (by simp)
      exact ⟨tags, by rw [indexTable, Array.getElem?_append_left firstFit, Array.getElem?_append_left fits, stored],
        geometry⟩
    · have jFits : j < loTags.size := leftSize.symm ▸ (List.getElem?_eq_some_iff.mp index).1
      have firstFit : m.indices.size + j < (m.indices ++ loTags).size := by simpa using jFits
      refine ⟨m.runIndices edgeId .left run, ?_, runIndices_geometryWith verified edgeId .left live (List.mem_of_getElem? index)⟩
      rw [indexTable, address, ← verified.1, Array.getElem?_append_left firstFit,
        Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp [loTags, left, index]
    · refine ⟨m.runIndices edgeId .right run, ?_, runIndices_geometryWith verified edgeId .right live (List.mem_of_getElem? index)⟩
      have addr : id = (m.indices ++ loTags).size + j := by simp [address, verified.1, leftSize, left]
      rw [indexTable, addr, Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp [hiTags, right, index]

/-- The parallel IDs continue to encode exactly the live cells after cutting
and coalescing. -/
theorem cutThread_verified {m : P.IndexedMap} (verified : m.Verified) (edgeId : P.Index)
    (rows : List (CellId × Trapezoid K)) (live : ∀ row ∈ rows, m.map.history.cell? row.1 = some row.2)
    (distinct : (rows.map Prod.fst).Nodup) : (m.cutThread edgeId rows).Verified :=
  cutThread_verifiedWith (edge := P.edge) verified edgeId rows live distinct

section EndpointOperations

variable {R : Type} [Ring R] [LinearOrder R] {Q : Polygon R}

def prepareUpper (m : Q.IndexedMap) (edgeId : Q.Index) (start : CellId) (fresh : Bool) : Option Q.IndexedMap := do
  if fresh then
    let s := Q.edge edgeId
    let id ← m.map.history.locateAlongFrom start s.upper ⟨-s.direction.x, -s.direction.y⟩
    m.openWall id (Q.endpointIds edgeId).2
  else some m

def prepareLower (m : Q.IndexedMap) (edgeId : Q.Index) (start : CellId) (fresh : Bool) :
    Option (Q.IndexedMap × CellId) := do
  let s := Q.edge edgeId
  let id ← m.map.history.locateAlongFrom start s.lower s.direction
  if fresh then
    let updated ← m.openWall id (Q.endpointIds edgeId).1
    return (updated, m.map.history.nodes.size + 1)
  else return (m, id)

end EndpointOperations

/-- The index-preserving insertion uses the same search, threading, and
coalescing decisions as the geometric implementation. -/
def insertFrom (m : P.IndexedMap) (edgeId : P.Index) (upperStart lowerStart : CellId)
    (upperNew lowerNew : Bool) : Option P.IndexedMap := do
  let upper ← m.prepareUpper edgeId upperStart upperNew
  let (prepared, start) ← upper.prepareLower edgeId lowerStart lowerNew
  let thread ← prepared.map.findThreadFrom (P.edge edgeId) start
  return prepared.cutThread edgeId thread

/-- The indexed upper-wall step matches the geometric step and preserves the original IDs. -/
theorem prepareUpper_verified {m : P.IndexedMap} (verified : m.Verified)
    (aligned : m.map.links.size = m.map.history.nodes.size) {i : P.Index} {start : CellId} {fresh : Bool}
    {n : LinkedMap K} (raw : m.map.prepareUpper (P.edge i) start fresh = some n) :
    ∃ next, m.prepareUpper i start fresh = some next ∧ next.map = n ∧ next.Verified := by
  cases fresh with
  | false => exact ⟨m, rfl, Option.some.inj raw, verified⟩
  | true =>
    let s := P.edge i
    let d : Point K := ⟨-s.direction.x, -s.direction.y⟩
    change (m.map.history.locateAlongFrom start s.upper d >>= (m.map.openWall · s.upper)) = some n at raw
    obtain ⟨id, found, opened⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨c, live⟩ := m.map.history.walk_returns_cell s.upper (Node.tieAlong d) found
    have vertex := (P.endpointIds_geometry i).2
    obtain ⟨next, action, mapEq, valid⟩ :=
      openWall_verified verified aligned live (by rw [vertex]; exact opened)
    refine ⟨next, ?_, mapEq, valid⟩
    exact show (m.map.history.locateAlongFrom start s.upper d >>= (m.openWall · (P.endpointIds i).2)) = some next by
      rw [found]; exact action

/-- The indexed lower-wall step matches the geometric step, including its thread entry. -/
theorem prepareLower_verified {m : P.IndexedMap} (verified : m.Verified)
    (aligned : m.map.links.size = m.map.history.nodes.size) {i : P.Index} {start : CellId} {fresh : Bool}
    {n : LinkedMap K} {j : CellId} (raw : m.map.prepareLower (P.edge i) start fresh = some (n, j)) :
    ∃ next, m.prepareLower i start fresh = some (next, j) ∧ next.map = n ∧ next.Verified := by
  let s := P.edge i
  cases fresh with
  | false =>
    change (m.map.history.locateAlongFrom start s.lower s.direction >>= fun id => some (m.map, id)) = some (n, j) at raw
    obtain ⟨id, found, eq⟩ := Option.bind_eq_some_iff.mp raw
    have data := Option.some.inj eq
    have same : id = j := congrArg Prod.snd data
    exact ⟨m, by simp [prepareLower, ← show s = P.edge i from rfl, found, same, Option.bind],
      congrArg Prod.fst data, verified⟩
  | true =>
    change (m.map.history.locateAlongFrom start s.lower s.direction >>= fun id =>
      (m.map.openWall id s.lower >>= fun updated => some (updated, m.map.history.nodes.size + 1))) = some (n, j) at raw
    obtain ⟨id, found, h⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨updated, opened, eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, live⟩ := m.map.history.walk_returns_cell s.lower (Node.tieAlong s.direction) found
    have vertex := (P.endpointIds_geometry i).1
    obtain ⟨next, action, mapEq, valid⟩ :=
      openWall_verified verified aligned live (by rw [vertex]; exact opened)
    have data := Option.some.inj eq
    have same : m.map.history.nodes.size + 1 = j := congrArg Prod.snd data
    refine ⟨next, ?_, mapEq.trans (congrArg Prod.fst data), valid⟩
    change (m.map.history.locateAlongFrom start s.lower s.direction >>= fun id =>
      (m.openWall id (P.endpointIds i).1 >>= fun output => some (output, m.map.history.nodes.size + 1))) = some (next, j)
    rw [found]
    change (m.openWall id (P.endpointIds i).1 >>= fun output => some (output, m.map.history.nodes.size + 1)) = some (next, j)
    rw [action, same]
    rfl

variable [IsStrictOrderedRing K]

/-- Root-based insertion preserves both the geometric invariants and the
original-ID encoding of each live cell. -/
theorem insert_verified {m : P.IndexedMap} (verified : m.Verified) {edges : List (Segment K)}
    (correct : m.map.CorrectPrefix edges) (i : P.Index) (freshEdge : P.edge i ∉ edges)
    (nc : NonCrossingPrefix (P.edge i :: edges)) (heights : DistinctVertexHeights (P.edge i :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges (P.edge i).upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges (P.edge i).lower) :
    ∃ n, m.insertFrom i 0 0 upperNew lowerNew = some n ∧
      m.map.insert (P.edge i) upperNew lowerNew = some n.map ∧ n.Verified ∧
      n.map.CorrectPrefix (P.edge i :: edges) := by
  have disjoint (t : Segment K) (mem : t ∈ edges) : (P.edge i).NonCrossing t :=
    nc _ (by simp) t (by simp [mem]) (fun eq => freshEdge (eq.symm ▸ mem))
  obtain ⟨upperRaw, rawFirst, upperStage⟩ := LinkedMap.prepareUpper_spec correct nc heights upperFlag
  obtain ⟨upper, first, rfl, upperIndexed⟩ := prepareUpper_verified verified correct.aligned rawFirst
  obtain ⟨raw, start, c, y, rawSecond, stage, live, bottom, strict, inside⟩ :=
    LinkedMap.prepareLower_spec upperStage nc disjoint heights lowerFlag
  obtain ⟨prepared, second, rfl, preparedIndexed⟩ := prepareLower_verified upperIndexed upperStage.aligned rawSecond
  obtain ⟨rows, trace⟩ := LinkedMap.findThreadFrom_succeeds_of_geometry stage.prepared disjoint heights strict
    ⟨c, live, inside⟩
  have before : prepared.map.Threaded edges (P.edge i) rows :=
    ⟨stage.prepared, stage.locates, nc.mono (fun _ ht => List.mem_cons_of_mem _ ht), disjoint, heights,
      start, c, y, live, bottom, strict, inside, trace⟩
  exact ⟨prepared.cutThread i rows, by simp [insertFrom, first, second, trace, Option.bind],
    by simp [LinkedMap.insert, LinkedMap.insertFrom, rawFirst, rawSecond, trace, cutThread, Option.bind],
    cutThread_verified preparedIndexed i rows before.live before.unique_sources, before.cut_correctPrefix stage⟩

/-- Run the index-preserving update on edge IDs and their precomputed flags in lockstep. -/
def insertAll (m : P.IndexedMap) : List P.Index → List (Insertion K) → Option P.IndexedMap
  | [], [] => some m
  | i :: rest, ins :: tail => do
    let next ← m.insertFrom i 0 0 ins.upperNew ins.lowerNew
    next.insertAll rest tail
  | _, _ => none

theorem insertAll_verified {m : P.IndexedMap} (verified : m.Verified) {edges : List (Segment K)}
    (correct : m.map.CorrectPrefix edges) {order : List P.Index} {commands : List (Insertion K)}
    (commands_match : commands.map (·.edge) = order.map P.edge)
    (flags : Insertion.CorrectFlags edges commands)
    (distinct : ((order.map P.edge).reverse ++ edges).Nodup)
    (nc : NonCrossingPrefix ((order.map P.edge).reverse ++ edges))
    (heights : DistinctVertexHeights ((order.map P.edge).reverse ++ edges)) :
    ∃ n, m.insertAll order commands = some n ∧
      m.map.insertAll commands = some n.map ∧ n.Verified ∧
      n.map.CorrectPrefix ((order.map P.edge).reverse ++ edges) := by
  induction order generalizing commands edges m with
  | nil =>
    cases commands with
    | nil => exact ⟨m, rfl, rfl, verified, correct⟩
    | cons => simp at commands_match
  | cons i rest ih =>
    cases commands with
    | nil => simp at commands_match
    | cons ins tail =>
      obtain ⟨edgeEq, tailMatch⟩ := List.cons.inj commands_match
      change ins.edge = P.edge i at edgeEq
      have concat : (((i :: rest).map P.edge).reverse ++ edges) =
          (rest.map P.edge).reverse ++ P.edge i :: edges := by simp [List.reverse_cons, List.append_assoc]
      rw [concat] at distinct nc heights ⊢
      have included (t : Segment K) (mem : t ∈ P.edge i :: edges) :
          t ∈ (rest.map P.edge).reverse ++ P.edge i :: edges := List.mem_append_right _ mem
      change (_ ↔ ¬ IsVertex edges ins.edge.upper) ∧ (_ ↔ ¬ IsVertex edges ins.edge.lower) ∧
        Insertion.CorrectFlags (ins.edge :: edges) tail at flags
      rw [edgeEq] at flags
      obtain ⟨next, executed, raw, valid, nextCorrect⟩ := insert_verified verified correct i
        (List.nodup_cons.mp distinct.of_append_right).1 (nc.mono included) (heights.mono included)
        flags.1 flags.2.1
      obtain ⟨n, nextRun, nextRaw, verified, correct⟩ :=
        ih valid nextCorrect tailMatch flags.2.2 distinct nc heights
      exact ⟨n, by simp [insertAll, executed, nextRun, Option.bind],
        by simp [LinkedMap.insertAll, edgeEq, raw, nextRaw, Option.bind], verified, correct⟩

end IndexedMap

/-- Trapezoidate in the given edge order while retaining original vertex and edge IDs. -/
def trapezoidateIndexed (P : Polygon K) (order : List P.Index) : Option P.IndexedMap :=
  (IndexedMap.empty P).insertAll order (P.annotate order)

variable [IsStrictOrderedRing K]

theorem trapezoidateIndexed_prefix_correct (P : Polygon K) (simple : P.Simple)
    {order : List P.Index} (perm : (order.map P.edge).Perm P.edges) (count : Nat) :
    ∃ m, P.trapezoidateIndexed (order.take count) = some m ∧
      P.trapezoidate (order.take count) = some m.map ∧ m.Verified ∧
      m.map.CorrectPrefix (((order.take count).map P.edge).reverse) := by
  let taken := order.take count
  have front : List.Sublist (taken.map P.edge) (order.map P.edge) := (List.take_sublist count order).map _
  have included (s : Segment K) (mem : s ∈ (taken.map P.edge).reverse) : s ∈ P.edges :=
    perm.mem_iff.mp (front.subset (List.mem_reverse.mp mem))
  have distinct : (taken.map P.edge).reverse.Nodup := by
    simpa using front.nodup (perm.nodup_iff.mpr P.edges_nodup)
  have spec := P.annotate_spec taken
  obtain ⟨m, ran, raw, tags, geometry⟩ := IndexedMap.insertAll_verified (IndexedMap.empty_verified P)
    (LinkedMap.empty_endpointStage (K := K)) spec.1 spec.2 (by simpa using distinct)
    (by simpa using (P.noncrossing_edges simple).mono included)
    (by simpa using P.distinct_edge_heights.mono included)
  exact ⟨m, ran, raw, tags, by simpa [taken] using geometry⟩

end Seidel.Polygon
