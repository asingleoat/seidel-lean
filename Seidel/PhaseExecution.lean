import Seidel.ExecutionCost
import Seidel.PhasedWork
import Seidel.RandomizedTriangulation

namespace Seidel.Polygon.IndexedMap

open scoped BigOperators

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {P : Polygon K}

/-- Execute one complete chunk with its cached hints and keep summed
operation counts and the maximum temporary update footprint. -/
def insertAllCachedCost (m : P.IndexedMap) (cache : PhaseTrace) :
    List P.Index → List (Insertion K) → Option (P.IndexedMap × InsertionCost)
  | [], [] => some (m, {})
  | i :: rest, cmd :: tail => do
    let hint ← cache.at i
    let (next, cost) ← m.insertFromCost i hint.upper hint.lower cmd.upperNew cmd.lowerNew
    let (done, remaining) ← next.insertAllCachedCost cache rest tail
    return (done, cost.add remaining)
  | _, _ => none

/-- Observe one endpoint search relative to the beginning of a chunk.
The preceding update sequence can be replayed from the root because valid
cached starts perform the same endpoint stages and cut. -/
def chunkEndpointAt (m : P.IndexedMap) (cache : PhaseTrace) (order : List P.Index)
    (commands : List (Insertion K)) (rank : Nat) : Option Nat := do
  let i ← order[rank]?
  let cmd ← commands[rank]?
  let hint ← cache.at i
  let before ← m.insertAll (order.take rank) (commands.take rank)
  before.map.insertionEndpointComparisonsFrom (P.edge i) hint.upper hint.lower cmd.upperNew

omit [IsStrictOrderedRing K] in
private theorem chunkEndpointAt_succ {m next : P.IndexedMap} (cache : PhaseTrace) (i : P.Index)
    (ins : Insertion K) (order : List P.Index) (commands : List (Insertion K)) (rank : Nat)
    (ran : m.insertFrom i 0 0 ins.upperNew ins.lowerNew = some next) :
    m.chunkEndpointAt cache (i :: order) (ins :: commands) (rank + 1) =
      next.chunkEndpointAt cache order commands rank := by
  simp [chunkEndpointAt, insertAll, ran, Option.bind]

/-- Retain the semantic result of a charged chunk and identify its two
principal counters with the replay measurements used in the expectation. -/
structure ChunkExecution (m next : P.IndexedMap) (cache : PhaseTrace) (order : List P.Index)
    (commands : List (Insertion K)) (edges : List (Segment K)) (cost : InsertionCost) : Prop where
  executed : m.insertAllCachedCost cache order commands = some (next, cost)
  ordinary : m.insertAllCached cache order commands = some next
  root : m.insertAll order commands = some next
  raw : m.map.insertAll commands = some next.map
  rootRows : m.map.insertAllWithThreadCount commands = some (next.map, cost.rows)
  decisions : cost.decisions = ∑ r ∈ Finset.range order.length, (m.chunkEndpointAt cache order commands r).getD 0
  cutBound : cost.cutOps ≤ 900 * cost.rows
  wallBound : cost.wallOps ≤ 62 * order.length
  scratchBound : cost.scratchWords ≤ 132 + 900 * next.map.history.nodes.size
  verified : next.Verified
  correct : next.map.CorrectPrefix ((order.map P.edge).reverse ++ edges)

theorem insertAllCachedCost_spec {m : P.IndexedMap} {edges : List (Segment K)}
    (verified : m.Verified) (good : m.map.CorrectPrefix edges) (cache : PhaseTrace)
    {order : List P.Index} {commands : List (Insertion K)}
    (matching : commands.map (·.edge) = order.map P.edge) (flags : Insertion.CorrectFlags edges commands)
    (distinct : ((order.map P.edge).reverse ++ edges).Nodup)
    (nc : NonCrossingPrefix ((order.map P.edge).reverse ++ edges))
    (heights : DistinctVertexHeights ((order.map P.edge).reverse ++ edges))
    (usable : ∀ i ∈ order, ∃ h, cache.at i = some h ∧ h.Valid m i) :
    ∃ next cost, ChunkExecution m next cache order commands edges cost := by
  induction order generalizing commands edges m with
  | nil =>
    cases commands with
    | nil => exact ⟨m, {}, ⟨rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, Nat.zero_le _, verified, good⟩⟩
    | cons => simp at matching
  | cons i rest ih =>
    cases commands with
    | nil => simp at matching
    | cons ins tail =>
      obtain ⟨sameEdge, tailMatch⟩ := List.cons.inj matching
      change ins.edge = P.edge i at sameEdge
      have concat : (((i :: rest).map P.edge).reverse ++ edges) =
          (rest.map P.edge).reverse ++ P.edge i :: edges := by simp [List.reverse_cons, List.append_assoc]
      rw [concat] at distinct nc heights
      have within (t : Segment K) (mem : t ∈ P.edge i :: edges) :
          t ∈ (rest.map P.edge).reverse ++ P.edge i :: edges := List.mem_append_right _ mem
      simp only [Insertion.CorrectFlags, sameEdge] at flags
      obtain ⟨hint, read, both⟩ := usable i List.mem_cons_self
      obtain ⟨stepMap, paid, first⟩ := insertFromCost_spec verified good i (List.nodup_cons.mp distinct.of_append_right).1
        (nc.mono within) (heights.mono within) flags.1 flags.2.1 both.1 both.2
      have restUsable (j : P.Index) (mem : j ∈ rest) : ∃ h, cache.at j = some h ∧ h.Valid stepMap j := by
        obtain ⟨cached, hit, valid⟩ := usable j (List.mem_cons_of_mem _ mem)
        exact ⟨cached, hit, first.keeps valid.1, first.keeps valid.2⟩
      obtain ⟨done, later, suffix⟩ := ih first.verified first.correct tailMatch flags.2.2 distinct nc heights restUsable
      refine ⟨done, paid.add later, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, suffix.verified, concat.symm ▸ suffix.correct⟩
      · simp [insertAllCachedCost, read, first.executed, suffix.executed, Option.bind]
      · simp [insertAllCached, read, first.ordinary, suffix.ordinary, Option.bind]
      · simp [insertAll, first.root, suffix.root, Option.bind]
      · simp [LinkedMap.insertAll, sameEdge, first.raw, suffix.raw, Option.bind]
      · simp [LinkedMap.insertAllWithThreadCount, sameEdge, first.rootRows, suffix.rootRows, InsertionCost.add, Option.bind]
      · have h0 : m.chunkEndpointAt cache (i :: rest) (ins :: tail) 0 = some paid.decisions := by
          simp [chunkEndpointAt, insertAll, read, first.endpoint, Option.bind]
        have shifted (rank : Nat) := chunkEndpointAt_succ cache i ins rest tail rank first.root
        simp only [InsertionCost.add, List.length_cons, Finset.sum_range_succ', shifted, h0, Option.getD_some]
        rw [suffix.decisions, Nat.add_comm]
      · simp only [InsertionCost.add]
        have a := first.cutBound
        have b := suffix.cutBound
        omega
      · simp only [InsertionCost.add, List.length_cons]
        have a := first.wallBound
        have b := suffix.wallBound
        omega
      · apply max_le
        · exact first.scratchBound.trans (by have sizes := LinkedMap.insertAll_nodes_mono suffix.raw; omega)
        · exact suffix.scratchBound

omit [IsStrictOrderedRing K] in
private theorem indexedPrefix_append (P : Polygon K) (all : List P.Index) (rank size : Nat) :
    P.trapezoidateIndexed (all.take (rank + size)) =
      (P.trapezoidateIndexed (all.take rank)).bind (fun fixed =>
        fixed.insertAll ((all.drop rank).take size) (((P.annotate all).drop rank).take size)) := by
  unfold Polygon.trapezoidateIndexed
  rw [← P.annotate_take all (rank + size), ← P.annotate_take all rank]
  rw [List.take_add (l := all), List.take_add (l := P.annotate all)]
  have len : all.length = (P.annotate all).length := by
    simpa using (congrArg List.length (P.annotate_spec all).1).symm
  apply insertAll_append
  simp [len]

omit [IsStrictOrderedRing K] in
private theorem chunkEndpointAt_absoluteRank {m : P.IndexedMap} {cache : PhaseTrace} (all : List P.Index)
    (rank size localRank : Nat) (within : localRank < size)
    (built : P.trapezoidateIndexed (all.take rank) = some m)
    (cached : m.cachePhase (all.take rank).reverse = some cache) :
    m.chunkEndpointAt cache ((all.drop rank).take size) (((P.annotate all).drop rank).take size) localRank =
      P.phaseEndpointAt rank (rank + localRank) all := by
  have prev := indexedPrefix_append P all rank localRank
  rw [built, Option.bind_some] at prev
  have first : ((all.drop rank).take size)[localRank]? = all[rank + localRank]? := by
    rw [List.getElem?_take_of_lt within, List.getElem?_drop]
  have second : (((P.annotate all).drop rank).take size)[localRank]? = (P.annotate all)[rank + localRank]? := by
    rw [List.getElem?_take_of_lt within, List.getElem?_drop]
  simp only [chunkEndpointAt, Polygon.phaseEndpointAt, first, second, List.take_take,
    Nat.min_eq_left within.le, prev, built, cached, bind, Option.bind]

/-- Charges accumulated by the measured phased builder. Temporary words
cover the phase refresh and the retained hint table during local updates. -/
structure PhasedCost where
  insertions : InsertionCost := {}
  traceRows : Nat := 0
  scanSlots : Nat := 0
  scratchWords : Nat := 0
  deriving Repr, DecidableEq

def PhasedCost.add (a b : PhasedCost) : PhasedCost :=
  ⟨a.insertions.add b.insertions, a.traceRows + b.traceRows, a.scanSlots + b.scanSlots,
    max a.scratchWords b.scratchWords⟩

private def refreshScratch (m : P.IndexedMap) (old : List P.Index) (cache : PhaseTrace) : Nat :=
  match old with
  | [] => 32 + 3 * cache.hints.size
  | first :: _ => m.phaseScratchWords old first cache

/-- Run the logarithmic builder's phase operations once and record the
source-level charges. The only measured data retained across phases are
the scalar charges and the current construction state. -/
def insertPhasesCost (m : P.IndexedMap) (old : List P.Index) :
    List Nat → List P.Index → List (Insertion K) → Option (P.IndexedMap × PhasedCost)
  | [], [], [] => some (m, {})
  | [], _, _ => none
  | count :: phases, remaining, commands => do
    let cache ← m.cachePhase old
    let chunk := remaining.take count
    let (next, cost) ← m.insertAllCachedCost cache chunk (commands.take count)
    let here : PhasedCost := ⟨cost, cache.rows, m.map.history.nodes.size,
      max (m.refreshScratch old cache) (3 * cache.hints.size + cost.scratchWords)⟩
    let (done, later) ← next.insertPhasesCost (chunk.reverse ++ old) phases (remaining.drop count) (commands.drop count)
    return (done, here.add later)

/-- The metered phase execution agrees with the ordinary run, its counts
of searches, tracing and scan slots are the actual indexed observations,
and the local update and temporary space envelopes hold throughout. -/
structure PhasedExecution (m done : P.IndexedMap) (all : List P.Index) (rank : Nat) (phases : List Nat)
    (cost : PhasedCost) : Prop where
  executed : m.insertPhasesCost (all.take rank).reverse phases (all.drop rank) ((P.annotate all).drop rank) = some (done, cost)
  ordinary : m.insertPhases (all.take rank).reverse phases (all.drop rank) ((P.annotate all).drop rank) = some done
  indexed : P.trapezoidateIndexed all = some done
  raw : m.map.insertAll ((P.annotate all).drop rank) = some done.map
  rows : m.map.insertAllWithThreadCount ((P.annotate all).drop rank) = some (done.map, cost.insertions.rows)
  decisions : cost.insertions.decisions = ((phaseIntervals rank phases).map (fun p => P.phaseEndpointCount p.1 p.2 all)).sum
  traceRows : cost.traceRows = ((phaseIntervals rank phases).map (fun p => (P.phaseTraceRows p.1 all).getD 0)).sum
  scanSlots : cost.scanSlots = ((phaseIntervals rank phases).map (fun p => P.constructionSlots (all.take p.1))).sum
  cutBound : cost.insertions.cutOps ≤ 900 * cost.insertions.rows
  wallBound : cost.insertions.wallOps ≤ 62 * (all.drop rank).length
  scratchBound : cost.scratchWords ≤ 132 + 23 * P.vertices.size + 900 * done.map.history.nodes.size

theorem insertPhasesCost_spec (simple : P.Simple) {all : List P.Index}
    (perm : (all.map P.edge).Perm P.edges) (phases : List Nat) {rank : Nat} (fits : rank ≤ all.length)
    {m : P.IndexedMap} (built : P.trapezoidateIndexed (all.take rank) = some m)
    (sizes : phases.sum = (all.drop rank).length) :
    ∃ n cost, PhasedExecution m n all rank phases cost := by
  induction phases generalizing rank m with
  | nil =>
    have complete : rank = all.length := by simp only [List.sum_nil, List.length_drop] at sizes; omega
    have commandsLen : (P.annotate all).length = all.length := by simpa using congrArg List.length (P.annotate_spec all).1
    have noEdges : all.drop rank = [] := List.drop_eq_nil_of_le (by omega)
    have noCommands : (P.annotate all).drop rank = [] := List.drop_eq_nil_of_le (by omega)
    have finished : P.trapezoidateIndexed all = some m := by simpa [complete] using built
    refine ⟨m, {}, ⟨?_, ?_, finished, ?_, ?_, by simp [phaseIntervals], by simp [phaseIntervals],
      by simp [phaseIntervals], by simp, by simp, Nat.zero_le _⟩⟩
    · simp [noEdges, noCommands, insertPhasesCost]
    · simp [noEdges, noCommands, insertPhases]
    · simp [noCommands, LinkedMap.insertAll]
    · simp [noCommands, LinkedMap.insertAllWithThreadCount]
  | cons count phases ih =>
    let old := (all.take rank).reverse
    let chunk := (all.drop rank).take count
    let cmds := (P.annotate all).drop rank
    let head := cmds.take count
    let nextRank := rank + count
    have nextFits : nextRank ≤ all.length := by
      have h : count + phases.sum = all.length - rank := by simpa using sizes
      dsimp only [nextRank]
      omega
    have chunkFits : count ≤ (all.drop rank).length := by
      simp only [List.length_drop]
      dsimp only [nextRank] at nextFits
      omega
    have chunkLength : chunk.length = count := List.length_take_of_le chunkFits
    have localEdges : (chunk.map P.edge).reverse ++ old.map P.edge = ((all.take nextRank).map P.edge).reverse := by
      simp [nextRank, List.take_add, old, chunk]
    have included (s : Segment K) (mem : s ∈ (chunk.map P.edge).reverse ++ old.map P.edge) : s ∈ P.edges := by
      rw [localEdges] at mem
      exact perm.mem_iff.mp (((List.take_sublist nextRank all).map P.edge).subset (List.mem_reverse.mp mem))
    have distinct : ((chunk.map P.edge).reverse ++ old.map P.edge).Nodup := by
      rw [localEdges, List.nodup_reverse]
      exact ((List.take_sublist nextRank all).map P.edge).nodup (perm.nodup_iff.mpr P.edges_nodup)
    obtain ⟨known, reached, rawPrefix, verified, previous⟩ := P.trapezoidateIndexed_prefix_correct simple perm rank
    have eq := Option.some.inj (reached.symm.trans built)
    subst known
    have good : m.map.CorrectPrefix (old.map P.edge) := by simpa [old] using previous
    have initial (nil : old = []) : m = empty P := by
      rw [List.reverse_eq_nil_iff.mp nil] at built
      exact (Option.some.inj built).symm
    obtain ⟨cache, cached, hintsSize, hints, _, _⟩ := cachePhase_correct verified simple good initial
    have usable (i : P.Index) (mem : i ∈ chunk) : ∃ h, cache.at i = some h ∧ h.Valid m i := by
      have absent : i ∉ old := by
        intro seen
        have inChunk : P.edge i ∈ (chunk.map P.edge).reverse := List.mem_reverse.mpr (List.mem_map.mpr ⟨i, mem, rfl⟩)
        have inOld : P.edge i ∈ old.map P.edge := List.mem_map.mpr ⟨i, seen, rfl⟩
        exact (List.nodup_append.mp distinct).2.2 _ inChunk _ inOld rfl
      obtain ⟨hint, hit, located⟩ := hints i absent
      exact ⟨hint, hit, located.valid⟩
    obtain ⟨allMatch, allFlags⟩ := P.annotate_spec all
    have matching : head.map (·.edge) = chunk.map P.edge := by simp [head, cmds, chunk, List.map_take, List.map_drop, allMatch]
    have flags : Insertion.CorrectFlags (old.map P.edge) head := by
      have pastFlags := Insertion.correctFlags_drop allFlags rank
      rw [P.annotate_take, (P.annotate_spec (all.take rank)).1] at pastFlags
      apply Insertion.correctFlags_take (by simpa [old, cmds] using pastFlags : Insertion.CorrectFlags (old.map P.edge) cmds)
    obtain ⟨after, paid, first⟩ := insertAllCachedCost_spec verified good cache matching flags distinct
      ((P.noncrossing_edges simple).mono included) (P.distinct_edge_heights.mono included) usable
    have nextBuilt : P.trapezoidateIndexed (all.take nextRank) = some after := by
      rw [indexedPrefix_append, built, Option.bind_some]
      exact first.root
    have nextSizes : phases.sum = (all.drop nextRank).length := by
      simp only [List.length_drop, List.sum_cons] at sizes ⊢
      dsimp only [nextRank]
      omega
    obtain ⟨n, later, suffix⟩ := ih nextFits nextBuilt nextSizes
    have oldNext : chunk.reverse ++ old = (all.take nextRank).reverse := by simp [nextRank, List.take_add, chunk, old]
    have dropEdges : (all.drop rank).drop count = all.drop nextRank := by simp [nextRank, List.drop_drop]
    have dropCommands : cmds.drop count = (P.annotate all).drop nextRank := by simp [nextRank, cmds, List.drop_drop]
    have down : m.map.history.nodes.size ≤ after.map.history.nodes.size := LinkedMap.insertAll_nodes_mono first.raw
    have final : after.map.history.nodes.size ≤ n.map.history.nodes.size := LinkedMap.insertAll_nodes_mono suffix.raw
    have peakRefresh : m.refreshScratch old cache ≤ 64 + 23 * P.vertices.size + 34 * m.map.history.nodes.size := by
      cases h : old with
      | nil => simp only [refreshScratch, hintsSize]; omega
      | cons a rest =>
        have bound := phaseScratchWords_le verified simple good initial a cached
        rw [h] at bound
        simpa only [refreshScratch] using bound
    let here : PhasedCost := ⟨paid, cache.rows, m.map.history.nodes.size,
      max (m.refreshScratch old cache) (3 * cache.hints.size + paid.scratchWords)⟩
    refine ⟨n, here.add later, ?_⟩
    refine ⟨?_, ?_, suffix.indexed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [insertPhasesCost, ← show old = (all.take rank).reverse from rfl,
        cached, first.executed, dropEdges, dropCommands, oldNext, suffix.executed, here, head, cmds, chunk, Option.bind]
    · simp [insertPhases, ← show old = (all.take rank).reverse from rfl,
        cached, first.ordinary, dropEdges, dropCommands, oldNext, suffix.ordinary, head, cmds, chunk, Option.bind]
    · change m.map.insertAll cmds = some n.map
      rw [← List.take_append_drop count cmds, LinkedMap.insertAll_append, first.raw, Option.bind_some, dropCommands]
      exact suffix.raw
    · change m.map.insertAllWithThreadCount cmds = some (n.map, paid.rows + later.insertions.rows)
      have last : after.map.insertAllWithThreadCount (cmds.drop count) = some (n.map, later.insertions.rows) := by
        rw [dropCommands]; exact suffix.rows
      simpa only [head, List.take_append_drop] using LinkedMap.insertAllWithThreadCount_append first.rootRows last
    · have exactCount : paid.decisions = P.phaseEndpointCount rank nextRank all := by
        rw [first.decisions, chunkLength, Polygon.phaseEndpointCount, Finset.sum_Ico_eq_sum_range]
        simp only [nextRank, Nat.add_sub_cancel_left]
        apply Finset.sum_congr rfl
        intro r member
        rw [chunkEndpointAt_absoluteRank all rank count r (Finset.mem_range.mp member) built cached]
      simp only [PhasedCost.add, InsertionCost.add, here, phaseIntervals, List.map_cons, List.sum_cons, exactCount,
        suffix.decisions, nextRank]
    · have traced : P.phaseTraceRows rank all = some cache.rows := by
        simp [Polygon.phaseTraceRows, ← show old = (all.take rank).reverse from rfl, built, cached, Option.bind]
      simp [PhasedCost.add, here, phaseIntervals, traced, suffix.traceRows, nextRank]
    · have slots : P.constructionSlots (all.take rank) = m.map.history.nodes.size := by
        unfold Polygon.constructionSlots LinkedMap.rootHistorySlots
        change ((P.trapezoidate (all.take rank)).map _).getD _ = _
        simp [rawPrefix]
      simp [PhasedCost.add, here, phaseIntervals, slots, suffix.scanSlots, nextRank]
    · have bound := Nat.add_le_add first.cutBound suffix.cutBound
      simpa only [PhasedCost.add, InsertionCost.add, here, Nat.mul_add] using bound
    · have bound := Nat.add_le_add first.wallBound suffix.wallBound
      have span : chunk.length + (all.drop nextRank).length = (all.drop rank).length := by
        rw [← dropEdges]
        simpa only [List.length_append] using congrArg List.length (List.take_append_drop count (all.drop rank))
      simpa only [PhasedCost.add, InsertionCost.add, here, ← Nat.mul_add, span] using bound
    · have chunkPeak := first.scratchBound
      have more := suffix.scratchBound
      simp only [PhasedCost.add, here, hintsSize]
      omega

end Seidel.Polygon.IndexedMap

namespace Seidel.Polygon

open IndexedMap (PhasedCost PhasedExecution)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The instrumented indexed construction using the verified logarithmic schedule. -/
def trapezoidateLogarithmicCost (P : Polygon K) (order : List P.Index) : Option (P.IndexedMap × PhasedCost) :=
  (IndexedMap.empty P).insertPhasesCost [] (logarithmicPhaseSizes P.vertices.size) order (P.annotate order)

theorem trapezoidateLogarithmicCost_spec (P : Polygon K) (simple : P.Simple) {order : List P.Index}
    (perm : (order.map P.edge).Perm P.edges) :
    ∃ m cost, P.trapezoidateLogarithmicCost order = some (m, cost) ∧
      PhasedExecution (IndexedMap.empty P) m order 0 (logarithmicPhaseSizes P.vertices.size) cost := by
  have length : order.length = P.vertices.size := by simpa [edges] using perm.length_eq
  obtain ⟨m, cost, exactRun⟩ := IndexedMap.insertPhasesCost_spec simple perm
    (logarithmicPhaseSizes P.vertices.size) (Nat.zero_le _) (m := IndexedMap.empty P) rfl
    (by simp [logarithmicPhaseSizes_sum, length])
  exact ⟨m, cost, exactRun.executed, exactRun⟩

/-- Word/field RAM tariff used in addition to the individually charged cut
and fresh-wall operations. Each visited decision or traversal row allows 64
fixed-arity operations. A refresh slot allows 512 for wall events and at
most two anchored candidate tests in aggregate. Setup allows 64 per vertex
per phase and 256 per vertex once, including the shuffle and terminal
reads. Extraction allows 128 per final history slot. The final-stage bound
is 10000 per vertex plus a one-vertex allowance. -/
def IndexedMap.PhasedCost.wordTime (cost : PhasedCost) (vertices phases slots : Nat) : Nat :=
  64 * cost.insertions.decisions + 64 * cost.insertions.rows + cost.insertions.cutOps + cost.insertions.wallOps +
    64 * cost.traceRows + 512 * cost.scanSlots + 64 * (vertices * phases) + 10256 * (vertices + 1) + 128 * slots

/-- Space reservation in words. Includes the charged temporary buffers, a
fixed-width reserve for the indexed map and final table, and a linear
reserve for the input, permutation, pending commands and final workspace. -/
def IndexedMap.PhasedCost.wordSpace (cost : PhasedCost) (vertices slots : Nat) : Nat :=
  cost.scratchWords + 1024 * slots + 512 * (vertices + 1)

private def wordCoefficients : WorkCoefficients :=
  ⟨64, 964, 64, 512, 64, 10318, 128⟩

def meteredTime (P : Polygon K) (order : List P.Index) : Nat :=
  ((P.trapezoidateLogarithmicCost order).map (fun (m, cost) =>
    cost.wordTime P.vertices.size (logarithmicPhaseSizes P.vertices.size).length m.map.history.nodes.size)).getD 0

def meteredSpace (P : Polygon K) (order : List P.Index) : Nat :=
  ((P.trapezoidateLogarithmicCost order).map (fun (m, cost) =>
    cost.wordSpace P.vertices.size m.map.history.nodes.size)).getD 0

private theorem metered_bounds (P : Polygon K) (simple : P.Simple) {order : List P.Index}
    (perm : (order.map P.edge).Perm P.edges) :
    P.meteredTime order ≤ P.logarithmicWork wordCoefficients order ∧
      P.meteredSpace order ≤ 2048 * P.constructionSlots order + 768 * (P.vertices.size + 1) := by
  obtain ⟨m, cost, ran, run⟩ := P.trapezoidateLogarithmicCost_spec simple perm
  have rows : P.constructionRows order = cost.insertions.rows := by
    have exact := run.rows
    simp only [IndexedMap.empty, List.drop_zero] at exact
    simp [constructionRows, exact]
  have slots : P.constructionSlots order = m.map.history.nodes.size := by
    have exact := run.raw
    simp only [IndexedMap.empty, List.drop_zero] at exact
    simp [constructionSlots, LinkedMap.rootHistorySlots, exact]
  have length : order.length = P.vertices.size := by simpa [edges] using perm.length_eq
  have walls := run.wallBound
  simp only [List.drop_zero, length] at walls
  have cuts := run.cutBound
  have scratch := run.scratchBound
  constructor
  · simp only [meteredTime, ran, Option.map_some, Option.getD_some, IndexedMap.PhasedCost.wordTime, logarithmicWork,
      wordCoefficients, phasedEndpointCount, phasedTraceRows, phasedScanSlots, rows, slots,
      ← run.decisions, ← run.traceRows, ← run.scanSlots]
    omega
  · simp only [meteredSpace, ran, Option.map_some, Option.getD_some, IndexedMap.PhasedCost.wordSpace, slots]
    omega

/-- The bounded-draw mean of the metered logarithmic program is at most
an explicit constant times `(n+1)(1+log₂* n)` in the stated RAM tariff. -/
theorem randomized_meteredTime_le (P : Polygon K) (simple : P.Simple) :
    (((P.drawEdgeOrder (fun k => List.finRange (k + 2))).map P.meteredTime).sum : ℚ) / P.vertices.size.factorial ≤
      29154 * (P.vertices.size + 1 : Nat) * (logStar2 P.vertices.size + 1 : Nat) := by
  rw [P.drawEdgeOrder_mean]
  have bound := P.randomized_logarithmicWork_le simple wordCoefficients
  rw [P.drawEdgeOrder_mean] at bound
  have tariff : wordCoefficients.linearConstant = 29154 := by decide
  rw [tariff] at bound
  apply le_trans _ bound
  apply P.uniformMean_le_of_le
  intro order mem
  have perm : (order.map P.edge).Perm P.edges := by
    simpa only [edges, List.ofFn_eq_map] using (List.mem_permutations.mp mem).map P.edge
  exact (P.metered_bounds simple perm).1

/-- Peak resident and temporary RAM space is linear in expectation over
the same bounded-draw shuffle, for every fixed simple input polygon. -/
theorem randomized_meteredSpace_le (P : Polygon K) (simple : P.Simple) :
    (((P.drawEdgeOrder (fun k => List.finRange (k + 2))).map P.meteredSpace).sum : ℚ) / P.vertices.size.factorial ≤
      2048 * (1 + 14 * (P.vertices.size : ℚ)) + 768 * ((P.vertices.size : ℚ) + 1) := by
  rw [P.drawEdgeOrder_mean]
  have path : P.uniformMean P.meteredSpace ≤ P.uniformMean
      (fun order => 2048 * P.constructionSlots order + 768 * (P.vertices.size + 1)) := by
    apply P.uniformMean_le_of_le
    intro order mem
    have perm : (order.map P.edge).Perm P.edges := by
      simpa only [edges, List.ofFn_eq_map] using (List.mem_permutations.mp mem).map P.edge
    exact (P.metered_bounds simple perm).2
  apply path.trans
  simp only [uniformMean_add, uniformMean_scale, uniformMean_constant, Nat.cast_ofNat, Nat.cast_one]
  gcongr
  exact P.uniform_constructionSlots_le simple

end Seidel.Polygon

namespace Seidel.Barish

open Chazelle.Polygon (Triangle)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Execute the phased construction and the triangulation stage for one
order, returning the triangles, charged time, and reserved peak space. -/
def triangulateMeteredOrder (P : Polygon K) (order : List P.Index) : Option (List Triangle × Nat × Nat) :=
  (P.trapezoidateLogarithmicCost order).bind fun built =>
    let slots := built.1.map.history.nodes.size
    (runFinal P (fastTrapTable built.1)).map fun triangles =>
      (triangles, built.2.wordTime P.vertices.size (logarithmicPhaseSizes P.vertices.size).length slots,
        built.2.wordSpace P.vertices.size slots)

/-- The bounded-draw program with the same triangulation and source charges
attached to each outcome. -/
def triangulateSeidelMetered {M : Type → Type} [Monad M] (P : Polygon K)
    (draw : (n : Nat) → M (Fin (n + 2))) : M (Option (List Triangle × Nat × Nat)) :=
  triangulateMeteredOrder P <$> P.drawEdgeOrder draw

omit [IsStrictOrderedRing K] in
private theorem triangulateMeteredOrder_result {P : Polygon K} {order : List P.Index} {map : P.IndexedMap}
    {cost : Polygon.IndexedMap.PhasedCost} {triangles : List Triangle}
    (charged : P.trapezoidateLogarithmicCost order = some (map, cost))
    (final : runFinal P (fastTrapTable map) = some triangles) :
    triangulateMeteredOrder P order = some (triangles, P.meteredTime order, P.meteredSpace order) := by
  unfold triangulateMeteredOrder Polygon.meteredTime Polygon.meteredSpace
  rewrite [charged, Option.bind_some]
  exact congrArg (Option.map fun ts =>
    (ts, cost.wordTime P.vertices.size (logarithmicPhaseSizes P.vertices.size).length map.map.history.nodes.size,
      cost.wordSpace P.vertices.size map.map.history.nodes.size)) final

theorem triangulateMeteredOrder_correct (P : Polygon ℝ) (simple : P.Simple)
    {order : List P.Index} (perm : (order.map P.edge).Perm P.edges) :
    ∃ triangles, triangulateMeteredOrder P order = some (triangles, P.meteredTime order, P.meteredSpace order) ∧
      triangulatePhased P (logarithmicPhaseSizes P.vertices.size) order = some triangles ∧
      (polygon P).Triangulates triangles := by
  obtain ⟨map, cost, charged, run⟩ := P.trapezoidateLogarithmicCost_spec simple perm
  obtain ⟨triangles, result, geometry⟩ := triangulate_correct P simple perm
  have length : order.length = P.vertices.size := by simpa [Polygon.edges] using perm.length_eq
  have ordinary : triangulatePhased P (logarithmicPhaseSizes P.vertices.size) order = some triangles := by
    rw [triangulatePhased, P.trapezoidatePhased_eq_indexed simple _ perm (by rw [logarithmicPhaseSizes_sum, length])]
    exact result
  unfold triangulate at result
  rw [run.indexed, Option.bind_some] at result
  exact ⟨triangles, triangulateMeteredOrder_result charged result, ordinary, geometry⟩

omit [Field K] [IsStrictOrderedRing K] in
private theorem drawnOrder_perm (P : Polygon K) {order : List P.Index}
    (mem : order ∈ P.drawEdgeOrder (fun k => List.finRange (k + 2))) :
    (order.map P.edge).Perm P.edges := by
  have perm := List.mem_permutations.mp (P.drawEdgeOrder_uniform.mem_iff.mp mem)
  simpa only [Polygon.edges, List.ofFn_eq_map] using perm.map P.edge

/-- Attaching charges preserves the ordinary solver's output for every draw sequence. -/
theorem triangulateSeidelMetered_outputs (P : Polygon ℝ) (simple : P.Simple) :
    (triangulateSeidelMetered P (fun k => List.finRange (k + 2))).map (Option.map Prod.fst) =
      triangulateSeidel P (fun k => List.finRange (k + 2)) := by
  let orders := P.drawEdgeOrder (fun k => List.finRange (k + 2))
  change (orders.map (triangulateMeteredOrder P)).map (Option.map Prod.fst) =
    orders.flatMap (fun order => [triangulatePhased P (logarithmicPhaseSizes P.vertices.size) order])
  rw [List.map_map, ← List.map_eq_flatMap]
  apply List.map_congr_left
  intro order mem
  obtain ⟨triangles, charged, ordinary, _⟩ := triangulateMeteredOrder_correct P simple (drawnOrder_perm P mem)
  simp only [Function.comp_apply, charged, ordinary, Option.map_some]

/-- Each outcome of the charged randomized program succeeds and is a conforming
triangulation of the fixed simple input. -/
theorem triangulateSeidelMetered_correct (P : Polygon ℝ) (simple : P.Simple)
    {result : Option (List Triangle × Nat × Nat)}
    (mem : result ∈ triangulateSeidelMetered P (fun k => List.finRange (k + 2))) :
    ∃ triangles time space, result = some (triangles, time, space) ∧ (polygon P).Triangulates triangles := by
  change result ∈ (P.drawEdgeOrder (fun k => List.finRange (k + 2))).map (triangulateMeteredOrder P) at mem
  obtain ⟨order, drawn, rfl⟩ := List.mem_map.mp mem
  obtain ⟨triangles, ran, _, geometry⟩ := triangulateMeteredOrder_correct P simple (drawnOrder_perm P drawn)
  exact ⟨triangles, _, _, ran, geometry⟩

/-- The time and peak-space charges are averaged over the outputs of the
same solver, once per independent sequence of uniform bounded draws. -/
theorem triangulateSeidelMetered_expectations_le (P : Polygon ℝ) (simple : P.Simple) :
    let outcomes := triangulateSeidelMetered P (fun k => List.finRange (k + 2))
    let n := P.vertices.size
    (((outcomes.map (fun out => (out.map (fun x => x.2.1)).getD 0)).sum : Nat) : ℚ) / n.factorial ≤
      29154 * (n + 1 : Nat) * (logStar2 n + 1 : Nat) ∧
    (((outcomes.map (fun out => (out.map (fun x => x.2.2)).getD 0)).sum : Nat) : ℚ) / n.factorial ≤
      2048 * (1 + 14 * (n : ℚ)) + 768 * ((n : ℚ) + 1) := by
  let orders := P.drawEdgeOrder (fun k => List.finRange (k + 2))
  dsimp only
  have project (f : Nat → Nat → Nat) :
      (orders.map (triangulateMeteredOrder P)).map (fun out => (out.map (fun x => f x.2.1 x.2.2)).getD 0) =
        orders.map (fun order => f (P.meteredTime order) (P.meteredSpace order)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro order mem
    obtain ⟨triangles, ran, _, _⟩ := triangulateMeteredOrder_correct P simple (drawnOrder_perm P mem)
    simp [Function.comp, ran]
  constructor
  · change (((orders.map (triangulateMeteredOrder P)).map
      (fun out => (out.map (fun x => x.2.1)).getD 0)).sum : Nat) / (P.vertices.size.factorial : ℚ) ≤ _
    rw [project (fun time _ => time)]
    exact P.randomized_meteredTime_le simple
  · change (((orders.map (triangulateMeteredOrder P)).map
      (fun out => (out.map (fun x => x.2.2)).getD 0)).sum : Nat) / (P.vertices.size.factorial : ℚ) ≤ _
    rw [project (fun _ space => space)]
    exact P.randomized_meteredSpace_le simple

end Seidel.Barish
