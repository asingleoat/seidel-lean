import Seidel.BoundaryTrace

namespace Seidel.Polygon.IndexedMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {P : Polygon K}

/-- Use a phase's saved hints for every insertion in its chunk. -/
def insertAllCached (m : P.IndexedMap) (cache : PhaseTrace) :
    List P.Index → List (Insertion K) → Option P.IndexedMap
  | [], [] => some m
  | i :: rest, ins :: tail => do
    let hint ← cache.at i
    let next ← m.insertFrom i hint.upper hint.lower ins.upperNew ins.lowerNew
    next.insertAllCached cache rest tail
  | _, _ => none

/-- Running a whole chunk from one set of hints preserves every prefix
invariant and yields the same indexed map as the root-based builder. -/
theorem insertAllCached_correct {m : P.IndexedMap} (verified : m.Verified) {edges : List (Segment K)}
    (good : m.map.CorrectPrefix edges) {order : List P.Index} {commands : List (Insertion K)}
    (matching : commands.map (·.edge) = order.map P.edge) (flags : Insertion.CorrectFlags edges commands)
    (distinct : ((order.map P.edge).reverse ++ edges).Nodup)
    (nc : NonCrossingPrefix ((order.map P.edge).reverse ++ edges))
    (heights : DistinctVertexHeights ((order.map P.edge).reverse ++ edges)) (cache : PhaseTrace)
    (usable : ∀ i ∈ order, ∃ h, cache.at i = some h ∧ h.Valid m i) :
    ∃ n, m.insertAllCached cache order commands = some n ∧ m.insertAll order commands = some n ∧
      n.Verified ∧ n.map.CorrectPrefix ((order.map P.edge).reverse ++ edges) := by
  induction order generalizing commands edges m with
  | nil =>
    cases commands with
    | nil => exact ⟨m, rfl, rfl, verified, good⟩
    | cons => simp at matching
  | cons i rest ih =>
    cases commands with
    | nil => simp at matching
    | cons ins tail =>
      obtain ⟨edgeEq, tailMatch⟩ := List.cons.inj matching
      change ins.edge = P.edge i at edgeEq
      have concat : (((i :: rest).map P.edge).reverse ++ edges) =
          (rest.map P.edge).reverse ++ P.edge i :: edges := by simp [List.reverse_cons, List.append_assoc]
      rw [concat] at distinct nc heights ⊢
      have included (t : Segment K) (mem : t ∈ P.edge i :: edges) :
          t ∈ (rest.map P.edge).reverse ++ P.edge i :: edges := List.mem_append_right _ mem
      simp only [Insertion.CorrectFlags, edgeEq] at flags
      obtain ⟨h, cached, valid⟩ := usable i List.mem_cons_self
      have fresh := (List.nodup_cons.mp distinct.of_append_right).1
      have agree := insertFrom_eq_root verified good i fresh (nc.mono included) (heights.mono included)
        flags.1 flags.2.1 valid.1 valid.2
      obtain ⟨next, inserted, nextVerified, nextGood, keeps⟩ := insertFrom_cached_verified verified good i fresh
        (nc.mono included) (heights.mono included) flags.1 flags.2.1 valid.1 valid.2
      have root : m.insertFrom i 0 0 ins.upperNew ins.lowerNew = some next := by rwa [agree] at inserted
      have tailUsable (j : P.Index) (mem : j ∈ rest) : ∃ h, cache.at j = some h ∧ h.Valid next j := by
        obtain ⟨pair, read, valid⟩ := usable j (List.mem_cons_of_mem _ mem)
        exact ⟨pair, read, keeps valid.1, keeps valid.2⟩
      obtain ⟨n, runs, rootTail, finalVerified, finalGood⟩ :=
        ih nextVerified nextGood tailMatch flags.2.2 distinct nc heights tailUsable
      exact ⟨n, by simp [insertAllCached, cached, inserted, runs, Option.bind],
        by simp [insertAll, root, rootTail, Option.bind], finalVerified, finalGood⟩

/-- Execute successive insertion chunks, refreshing the directional
cache from the current map at every boundary. -/
def insertPhases (m : P.IndexedMap) (old : List P.Index) :
    List Nat → List P.Index → List (Insertion K) → Option P.IndexedMap
  | [], [], [] => some m
  | [], _, _ => none
  | count :: phases, remaining, commands => do
    let cache ← m.cachePhase old
    let chunk := remaining.take count
    let next ← m.insertAllCached cache chunk (commands.take count)
    next.insertPhases (chunk.reverse ++ old) phases (remaining.drop count) (commands.drop count)

omit [IsStrictOrderedRing K] in
theorem insertAll_append (m : P.IndexedMap) (first rest : List P.Index)
    (head tail : List (Insertion K)) (length : first.length = head.length) :
    m.insertAll (first ++ rest) (head ++ tail) =
      (m.insertAll first head).bind (fun next => next.insertAll rest tail) := by
  induction first generalizing m head with
  | nil => cases head <;> simp_all [insertAll]
  | cons i front ih =>
    cases head with
    | nil => simp at length
    | cons ins lead =>
      have size : front.length = lead.length := by simpa using length
      cases h : m.insertFrom i 0 0 ins.upperNew ins.lowerNew with
      | none => simp [insertAll, h, Option.bind]
      | some next => simpa [insertAll, h, Option.bind] using ih next lead size

/-- Every schedule covering the remaining edges produces the same indexed
history as the root-based execution. The schedule can determine when hints
are refreshed without changing which geometry is inserted. -/
theorem insertPhases_correct {m : P.IndexedMap} (verified : m.Verified) (simple : P.Simple)
    {old : List P.Index} (good : m.map.CorrectPrefix (old.map P.edge)) (initial : old = [] → m = empty P)
    {order : List P.Index} {commands : List (Insertion K)}
    (matching : commands.map (·.edge) = order.map P.edge) (flags : Insertion.CorrectFlags (old.map P.edge) commands)
    (distinct : ((order.map P.edge).reverse ++ old.map P.edge).Nodup)
    (nc : NonCrossingPrefix ((order.map P.edge).reverse ++ old.map P.edge))
    (heights : DistinctVertexHeights ((order.map P.edge).reverse ++ old.map P.edge))
    (phases : List Nat) (total : phases.sum = order.length) :
    ∃ n, m.insertPhases old phases order commands = some n ∧ m.insertAll order commands = some n ∧
      n.Verified ∧ n.map.CorrectPrefix ((order.map P.edge).reverse ++ old.map P.edge) := by
  induction phases generalizing m old order commands with
  | nil =>
    have emptyOrder : order = [] := List.length_eq_zero_iff.mp (by simpa using total.symm)
    subst order
    have emptyCommands : commands = [] := List.length_eq_zero_iff.mp (by simpa using congrArg List.length matching)
    subst commands
    exact ⟨m, rfl, rfl, verified, good⟩
  | cons count rest ih =>
    let chunk := order.take count
    let suffix := order.drop count
    have whole : chunk ++ suffix = order := List.take_append_drop count order
    have size : commands.length = order.length := by simpa using congrArg List.length matching
    have chunkMatch : (commands.take count).map (·.edge) = chunk.map P.edge := by simp [List.map_take, chunk, matching]
    have suffixMatch : (commands.drop count).map (·.edge) = suffix.map P.edge := by simp [List.map_drop, suffix, matching]
    have decompose : (order.map P.edge).reverse ++ old.map P.edge =
        (suffix.map P.edge).reverse ++ ((chunk.map P.edge).reverse ++ old.map P.edge) := by
      rw [← whole, List.map_append, List.reverse_append, List.append_assoc]
    have sub (s : Segment K) (mem : s ∈ (chunk.map P.edge).reverse ++ old.map P.edge) :
        s ∈ (order.map P.edge).reverse ++ old.map P.edge := by
      rw [decompose]
      exact List.mem_append_right _ mem
    have noRepeat : ((chunk.map P.edge).reverse ++ old.map P.edge).Nodup := (decompose ▸ distinct).of_append_right
    obtain ⟨cache, cached, _, hints, _, _⟩ := cachePhase_correct verified simple good initial
    have use (i : P.Index) (mem : i ∈ chunk) : ∃ h, cache.at i = some h ∧ h.Valid m i := by
      have absent : i ∉ old := by
        intro hi
        have inChunk : P.edge i ∈ (chunk.map P.edge).reverse := List.mem_reverse.mpr (List.mem_map.mpr ⟨i, mem, rfl⟩)
        have inOld : P.edge i ∈ old.map P.edge := List.mem_map.mpr ⟨i, hi, rfl⟩
        exact (List.nodup_append.mp noRepeat).2.2 _ inChunk _ inOld rfl
      obtain ⟨h, found, located⟩ := hints i absent
      exact ⟨h, found, located.valid⟩
    obtain ⟨next, advanced, root, nextVerified, nextGood⟩ := insertAllCached_correct verified good chunkMatch
      (Insertion.correctFlags_take flags count) noRepeat (nc.mono sub) (heights.mono sub) cache use
    let done := chunk.reverse ++ old
    have doneEdges : done.map P.edge = (chunk.map P.edge).reverse ++ old.map P.edge := by simp [done]
    have nextInitial : done = [] → next = empty P := by
      intro e
      have both := List.append_eq_nil_iff.mp (show chunk.reverse ++ old = [] from e)
      have noChunk : chunk = [] := List.reverse_eq_nil_iff.mp both.1
      have noCommands : commands.take count = [] := List.length_eq_zero_iff.mp (by
        simpa [noChunk] using congrArg List.length chunkMatch)
      rw [noChunk, noCommands] at root
      exact (Option.some.inj root).symm.trans (initial both.2)
    have suffixFlags : Insertion.CorrectFlags (done.map P.edge) (commands.drop count) := by
      simpa only [doneEdges, chunkMatch] using Insertion.correctFlags_drop flags count
    have restSize : rest.sum = suffix.length := by
      have t : count + rest.sum = order.length := total
      simp only [suffix, List.length_drop]
      omega
    have expanded : (order.map P.edge).reverse ++ old.map P.edge =
        (suffix.map P.edge).reverse ++ done.map P.edge := by rw [decompose, doneEdges]
    rw [← doneEdges] at nextGood
    obtain ⟨n, finished, rootTail, finalVerified, finalGood⟩ := ih nextVerified nextGood nextInitial suffixMatch
      suffixFlags (expanded ▸ distinct) (expanded ▸ nc) (expanded ▸ heights) restSize
    refine ⟨n, ?_, ?_, finalVerified, expanded.symm ▸ finalGood⟩
    · simp [insertPhases, cached, ← show chunk = order.take count from rfl, advanced, finished, done, suffix, Option.bind]
    · rw [← whole, ← List.take_append_drop count commands, insertAll_append _ _ _ _ _ (by simp [chunk, size]), root]
      exact rootTail

end Seidel.Polygon.IndexedMap

namespace Seidel.Polygon

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Construct a polygon's indexed map using the supplied phase sizes. -/
def trapezoidatePhased (P : Polygon K) (phases : List Nat) (order : List P.Index) : Option P.IndexedMap :=
  (IndexedMap.empty P).insertPhases [] phases order (P.annotate order)

theorem trapezoidatePhased_eq_indexed (P : Polygon K) (simple : P.Simple) (phases : List Nat)
    {order : List P.Index} (perm : (order.map P.edge).Perm P.edges) (total : phases.sum = order.length) :
    P.trapezoidatePhased phases order = P.trapezoidateIndexed order := by
  obtain ⟨matching, flags⟩ := P.annotate_spec order
  have included (s : Segment K) (mem : s ∈ (order.map P.edge).reverse ++ ([] : List (Segment K))) : s ∈ P.edges :=
    perm.mem_iff.mp (by simpa using mem)
  have distinct : ((order.map P.edge).reverse ++ ([] : List (Segment K))).Nodup := by
    simpa using (perm.nodup_iff.mpr P.edges_nodup)
  obtain ⟨n, phased, root, _, _⟩ := IndexedMap.insertPhases_correct (old := []) (IndexedMap.empty_verified P) simple
    (LinkedMap.empty_endpointStage (K := K)) (fun _ => rfl) matching flags distinct
    ((P.noncrossing_edges simple).mono included) (P.distinct_edge_heights.mono included) phases total
  exact phased.trans root.symm

end Seidel.Polygon
