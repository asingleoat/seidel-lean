import Seidel.CutLocation
import Seidel.CutNeighbors

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The executable insertion receives the new-vertex flags from the caller.
For a polygon they can be maintained by vertex ID. -/
structure Insertion (K : Type) [LT K] where
  edge : Segment K
  upperNew : Bool
  lowerNew : Bool

namespace Insertion

/-- The flags record exactly which endpoints are new at each prefix. -/
def CorrectFlags (edges : List (Segment K)) : List (Insertion K) → Prop
  | [] => True
  | ins :: rest =>
    (ins.upperNew = true ↔ ¬ IsVertex edges ins.edge.upper) ∧
    (ins.lowerNew = true ↔ ¬ IsVertex edges ins.edge.lower) ∧ CorrectFlags (ins.edge :: edges) rest

omit [Field K] [IsStrictOrderedRing K] in
theorem correctFlags_take {edges : List (Segment K)} {order : List (Insertion K)}
    (flags : CorrectFlags edges order) (count : Nat) : CorrectFlags edges (order.take count) := by
  induction order generalizing edges count with
  | nil => simp [CorrectFlags]
  | cons first tail ih =>
    cases count with
    | zero => trivial
    | succ n => exact ⟨flags.1, flags.2.1, ih flags.2.2 n⟩

omit [Field K] [IsStrictOrderedRing K] in
theorem correctFlags_drop {edges : List (Segment K)} {order : List (Insertion K)}
    (flags : CorrectFlags edges order) (count : Nat) :
    CorrectFlags (((order.take count).map (·.edge)).reverse ++ edges) (order.drop count) := by
  induction order generalizing edges count with
  | nil => simp [CorrectFlags]
  | cons first tail ih =>
    cases count with
    | zero => exact flags
    | succ n =>
      simpa [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc] using ih flags.2.2 n

omit [Field K] [IsStrictOrderedRing K] in
/-- Every edge order admits the required endpoint flags. -/
theorem exists_correctFlags (edges order : List (Segment K)) :
    ∃ commands : List (Insertion K), commands.map (·.edge) = order ∧ CorrectFlags edges commands := by
  classical
  induction order generalizing edges with
  | nil => exact ⟨[], rfl, trivial⟩
  | cons s rest ih =>
    obtain ⟨tail, eq, valid⟩ := ih (s :: edges)
    let next : Insertion K := ⟨s, decide (¬ IsVertex edges s.upper), decide (¬ IsVertex edges s.lower)⟩
    exact ⟨next :: tail, by simp [next, eq], by
      refine ⟨?_, ?_, valid⟩ <;> simp [next]⟩

end Insertion

namespace LinkedMap

/-- Execute an insertion order, performing both endpoint searches from the root. -/
def insertAll (m : LinkedMap K) : List (Insertion K) → Option (LinkedMap K)
  | [] => some m
  | ins :: rest => do
    let next ← m.insert ins.edge ins.upperNew ins.lowerNew
    next.insertAll rest

omit [IsStrictOrderedRing K] in
theorem insertAll_append (m : LinkedMap K) (front rest : List (Insertion K)) :
    m.insertAll (front ++ rest) = (m.insertAll front).bind (fun next => next.insertAll rest) := by
  induction front generalizing m with
  | nil => rfl
  | cons ins tail ih =>
    cases ran : m.insert ins.edge ins.upperNew ins.lowerNew with
    | none => simp [insertAll, ran, Option.bind]
    | some next => simpa [insertAll, ran, Option.bind] using ih next

/-- Between insertions there are no temporary endpoint walls. -/
abbrev CorrectPrefix (m : LinkedMap K) (edges : List (Segment K)) : Prop := m.EndpointStage edges []

omit [IsStrictOrderedRing K] in
theorem CorrectPrefix.realizes_map {m : LinkedMap K} {edges : List (Segment K)}
    (valid : m.CorrectPrefix edges) : m.history.Realizes edges :=
  valid.realizes.congr (fun q => by simp [EndpointBoundary])

omit [IsStrictOrderedRing K] in
/-- For a query off the live boundary, the history returns exactly its unique
open cell. The history may take the upper branch at an erased wall height. -/
theorem CorrectPrefix.locate_iff {m : LinkedMap K} {edges : List (Segment K)}
    (valid : m.CorrectPrefix edges) {q : Point K} (off : ¬ OnMapBoundary edges q) (id : CellId) :
    m.history.locateUp q = some id ↔ m.history.Contains id q := by
  constructor
  · intro found
    obtain ⟨i, cell⟩ := valid.realizes_map.covers q off
    have eq := Option.some.inj ((valid.locates cell).symm.trans found)
    exact eq ▸ cell
  · exact valid.locates

/-- Finishing a prepared insertion establishes all prefix invariants. -/
theorem Threaded.cut_correctPrefix {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    {rows : List (CellId × Trapezoid K)}
    (threaded : m.Threaded edges s rows) (stage : m.EndpointStage edges [s.lower, s.upper]) :
    (m.cutThread s rows).CorrectPrefix (s :: edges) :=
  ⟨threaded.cut_realizes.congr (fun q => by simp [EndpointBoundary]),
    fun hc => (threaded.cut_bounds hc).mono_vertices (fun _ h => Or.inl h),
    threaded.cut_neighborsCorrect stage.aligned, cutThread_aligned _ _ _ stage.aligned,
    threaded.cut_locates stage.weakLocates, threaded.cut_weakLocates stage.weakLocates,
    m.history.applyThread_forward s rows threaded.sources_in_bounds threaded.unique_sources stage.historyForward⟩

/-- One successful update preserves the geometric map, reciprocal links and
point location, and adds precisely the input edge to the geometric prefix. -/
theorem insert_correct {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (valid : m.CorrectPrefix edges) (newEdge : s ∉ edges)
    (noncrossing : NonCrossingPrefix (s :: edges)) (heights : DistinctVertexHeights (s :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges s.upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges s.lower) :
    ∃ n, m.insert s upperNew lowerNew = some n ∧ n.CorrectPrefix (s :: edges) := by
  obtain ⟨prepared, id, rows, c, y, stage, live, bottom, strict, inside, result, computed⟩ :=
    insert_succeeds_of_endpointStage valid newEdge noncrossing heights upperFlag lowerFlag
  have disjoint (t : Segment K) (mem : t ∈ edges) : s.NonCrossing t :=
    noncrossing s (by simp) t (by simp [mem]) (fun eq => newEdge (eq.symm ▸ mem))
  have oldNonCrossing : NonCrossingPrefix edges := noncrossing.mono (fun t ht => List.mem_cons_of_mem s ht)
  have threaded : prepared.Threaded edges s rows :=
    ⟨stage.prepared, stage.locates, oldNonCrossing, disjoint, heights, id, c, y, live, bottom, strict, inside, result⟩
  exact ⟨prepared.cutThread s rows, computed, threaded.cut_correctPrefix stage⟩

/-- Execute an arbitrary admissible order. The old edge list and the reversed
order in the postcondition describe exactly the inserted set. -/
theorem insertAll_correct {m : LinkedMap K} {edges : List (Segment K)} {order : List (Insertion K)}
    (valid : m.CorrectPrefix edges) (flags : Insertion.CorrectFlags edges order)
    (distinct : ((order.map (·.edge)).reverse ++ edges).Nodup)
    (noncrossing : NonCrossingPrefix ((order.map (·.edge)).reverse ++ edges))
    (heights : DistinctVertexHeights ((order.map (·.edge)).reverse ++ edges)) :
    ∃ n, m.insertAll order = some n ∧ n.CorrectPrefix ((order.map (·.edge)).reverse ++ edges) := by
  induction order generalizing m edges with
  | nil => exact ⟨m, rfl, valid⟩
  | cons head tail ih =>
    have concat : ((head :: tail).map (·.edge)).reverse ++ edges =
        (tail.map (·.edge)).reverse ++ head.edge :: edges := by simp [List.reverse_cons, List.append_assoc]
    rw [concat] at distinct noncrossing heights ⊢
    have newEdge : head.edge ∉ edges := (List.nodup_cons.mp distinct.of_append_right).1
    have subset (t : Segment K) (ht : t ∈ head.edge :: edges) :
        t ∈ (tail.map (·.edge)).reverse ++ head.edge :: edges :=
      List.mem_append_right _ ht
    obtain ⟨n, opened, correct⟩ := insert_correct valid newEdge (noncrossing.mono subset) (heights.mono subset)
      flags.1 flags.2.1
    obtain ⟨result, execution, resultValid⟩ := ih correct flags.2.2 distinct noncrossing heights
    exact ⟨result, by simp [insertAll, opened, execution, Option.bind], resultValid⟩

/-- Every initial segment of the order executes and realizes its own prefix. -/
theorem insertAll_prefix_correct {m : LinkedMap K} {edges : List (Segment K)} {order : List (Insertion K)}
    (valid : m.CorrectPrefix edges) (flags : Insertion.CorrectFlags edges order)
    (distinct : ((order.map (·.edge)).reverse ++ edges).Nodup)
    (noncrossing : NonCrossingPrefix ((order.map (·.edge)).reverse ++ edges))
    (heights : DistinctVertexHeights ((order.map (·.edge)).reverse ++ edges)) (count : Nat) :
    ∃ n, m.insertAll (order.take count) = some n ∧
      n.CorrectPrefix (((order.take count).map (·.edge)).reverse ++ edges) := by
  have append : (order.map (·.edge)).reverse ++ edges = (order.drop count |>.map (·.edge)).reverse ++
      ((order.take count).map (·.edge)).reverse ++ edges := by
    have parts := congrArg (fun xs : List (Insertion K) => (xs.map (·.edge)).reverse ++ edges)
      (List.take_append_drop count order).symm
    simpa only [List.map_append, List.reverse_append] using parts
  rw [append, List.append_assoc] at distinct noncrossing heights
  have incl (t : Segment K) (h : t ∈ ((order.take count).map (·.edge)).reverse ++ edges) :=
    List.mem_append_right (order.drop count |>.map (·.edge)).reverse h
  exact insertAll_correct valid (Insertion.correctFlags_take flags count) distinct.of_append_right
    (noncrossing.mono incl) (heights.mono incl)

/-- Starting from the empty map, all orders of distinct admissible segments
have a successful annotated execution and the geometric, link and query
invariants hold after every prefix. -/
theorem all_orders_correct (order : List (Segment K)) (distinct : order.Nodup)
    (noncrossing : NonCrossingPrefix order) (heights : DistinctVertexHeights order) :
    ∃ schedule : List (Insertion K), schedule.map (·.edge) = order ∧
      ∀ count, ∃ n, (empty : LinkedMap K).insertAll (schedule.take count) = some n ∧
        n.CorrectPrefix ((order.take count).reverse) := by
  obtain ⟨schedule, eq, flags⟩ := Insertion.exists_correctFlags [] order
  have mem (t : Segment K) (ht : t ∈ order.reverse) : t ∈ order := List.mem_reverse.mp ht
  have ds : (schedule.map (·.edge)).reverse.Nodup := by simpa [eq] using distinct
  have nc : NonCrossingPrefix (schedule.map (·.edge)).reverse := by simpa [eq] using noncrossing.mono mem
  have hs : DistinctVertexHeights (schedule.map (·.edge)).reverse := by simpa [eq] using heights.mono mem
  refine ⟨schedule, eq, fun count => ?_⟩
  have taken : (schedule.take count).map (·.edge) = order.take count := by rw [List.map_take, eq]
  simpa [taken] using insertAll_prefix_correct (empty_endpointStage (K := K)) flags
    (by simpa using ds) (by simpa using nc) (by simpa using hs) count

/-- Prefixes containing the same edges have the same open trapezoids,
independently of the insertion order or the assigned history IDs. -/
theorem CorrectPrefix.same_open_cells {m n : LinkedMap K} {edges other : List (Segment K)}
    (a : m.CorrectPrefix edges) (b : n.CorrectPrefix other) (same : ∀ t, t ∈ edges ↔ t ∈ other)
    {id : CellId} {c : Trapezoid K} (live : m.history.cell? id = some c) :
    ∃ j d, n.history.cell? j = some d ∧ ∀ q, c.Interior q ↔ d.Interior q :=
  TrapezoidMap.same_open_cells same a.realizes_map b.realizes_map live

end LinkedMap
end Seidel
