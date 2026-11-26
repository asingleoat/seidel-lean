import Seidel.IEEE.GuardedInsertRef
import Seidel.IEEE.GuardedRefreshRef
import Seidel.PhasedBuild

namespace Seidel.IEEE.Binary64.GuardedMap

open private GuardedMap.insert GuardedMap.phases from Seidel.IEEE.GuardedMap
open private Polygon.insertion Polygon.markEdge Polygon.seenAt Polygon.annotateFrom from Seidel.PolygonBuild
open private Polygon.IndexedMap.markInserted Polygon.IndexedMap.markInserted_spec
  Polygon.IndexedMap.marked from Seidel.BoundaryTrace
open Polygon.IndexedMap (PhaseTrace)

def cacheWords (cache : PhaseTrace) : Array (Option (CellId × CellId)) :=
  cache.hints.map (Option.map fun h => (h.upper, h.lower))

private theorem read_cacheWords {p : Polygon ℝ} (cache : PhaseTrace) (i : p.Index) :
    ((cacheWords cache)[i.val]?).join = (cache.at i).map (fun h => (h.upper, h.lower)) := by
  unfold cacheWords PhaseTrace.at
  rw [Array.getElem?_map]
  cases cache.hints[i.val]? <;> rfl

private theorem flags_size {p : Polygon ℝ} (old : List p.Index) :
    (Polygon.IndexedMap.markInserted old).size = p.vertices.size := by
  have loop (xs : List p.Index) (a : Array Bool) :
      (xs.foldl (fun flags i => flags.setIfInBounds i.val true) a).size = a.size := by
    induction xs generalizing a with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simp [Polygon.IndexedMap.markInserted, loop]

private theorem set_markInserted {p : Polygon ℝ} (i : p.Index) (old : List p.Index) :
    (Polygon.IndexedMap.markInserted old).setIfInBounds i.val true = Polygon.IndexedMap.markInserted (i :: old) := by
  apply Array.ext
  · simp [flags_size]
  · intro j hj hk
    have inside : j < p.vertices.size := by simpa [flags_size] using hk
    let k : p.Index := ⟨j, inside⟩
    change ((Polygon.IndexedMap.markInserted old).setIfInBounds i.val true)[k.val] =
      (Polygon.IndexedMap.markInserted (i :: old))[k.val]
    have fitsOld : k.val < (Polygon.IndexedMap.markInserted old).size := by simp [flags_size]
    have marked_iff (xs : List p.Index) :
        (Polygon.IndexedMap.markInserted xs)[k.val]'(by simp [flags_size]) = true ↔ k ∈ xs := by
      have fits : k.val < (Polygon.IndexedMap.markInserted xs).size := by simp [flags_size]
      simpa [Polygon.IndexedMap.marked, Array.getElem?_eq_getElem fits] using Polygon.IndexedMap.markInserted_spec xs k
    apply Bool.eq_iff_iff.mpr
    rw [marked_iff (i :: old)]
    rw [Array.getElem_setIfInBounds fitsOld]
    split
    · rename_i same
      have eq : k = i := Fin.ext (by omega)
      simp [eq]
    · rename_i diff
      have ne : k ≠ i := fun eq => diff (by rw [eq])
      simp [marked_iff old, ne]

private theorem insertion_flags {p : Polygon ℝ} (seen : Array Bool) (i : p.Index) :
    (Polygon.insertion p seen i).upperNew = (!seen[(endpointWords p i).2]?.getD false) ∧
    (Polygon.insertion p seen i).lowerNew = (!seen[(endpointWords p i).1]?.getD false) := by
  unfold Polygon.insertion endpointWords Polygon.endpointIds
  split_ifs <;> exact ⟨rfl, rfl⟩

variable {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)

private theorem insert_step {before after : State} {ref : ready.polygon.IndexedMap}
    (rep : Represents before.map ref) (valid : ref.Verified)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    {edges : Array Edge} (known : EdgeIds ready.polygon edges)
    (cache : PhaseTrace) (i : ready.polygon.Index) (old : List ready.polygon.Index)
    (marked : before.inserted = Polygon.IndexedMap.markInserted old)
    (ran : GuardedMap.insert before s.points edges s.boxes (cacheWords cache) i.val = some after) :
    ∃ h r, cache.at i = some h ∧
      ref.insertFrom i h.upper h.lower (Polygon.insertion ready.polygon before.seen i).upperNew
        (Polygon.insertion ready.polygon before.seen i).lowerNew = some r ∧
      Represents after.map r ∧ r.Verified ∧
      r.map.links.size = r.map.history.nodes.size ∧
      after.seen = (Polygon.markEdge ready.polygon) before.seen i ∧
      after.inserted = Polygon.IndexedMap.markInserted (i :: old) := by
  unfold GuardedMap.insert at ran
  split at ran
  · contradiction
  · simp only [known.read, bind, Option.bind, read_cacheWords] at ran
    cases cached : cache.at i with
    | none => simp [cached] at ran
    | some h =>
      simp only [cached, Option.map_some] at ran
      obtain ⟨map, went, eq⟩ := Option.bind_eq_some_iff.mp ran
      cases eq
      have upAndDown := insertion_flags before.seen i
      obtain ⟨r, added, nextRep, nextGood, nextSize⟩ := insertFrom_refines ready rep valid aligned
        known i h.upper h.lower _ _ went
      rw [ready.points, nextVertex_index ready]
      exact ⟨h, r, rfl, by rw [upAndDown.1, upAndDown.2]; exact added,
        nextRep, nextGood, nextSize, rfl, by rw [marked, set_markInserted]⟩

private theorem annotate_take {p : Polygon ℝ} (seen : Array Bool) (order : List p.Index) (n : Nat) :
    (Polygon.annotateFrom p seen order).take n = Polygon.annotateFrom p seen (order.take n) := by
  induction n generalizing seen order with
  | zero => rfl
  | succ n ih => cases order <;> simp [Polygon.annotateFrom, ih]

private theorem annotate_drop {p : Polygon ℝ} (seen : Array Bool) (order : List p.Index) (n : Nat) :
    (Polygon.annotateFrom p seen order).drop n =
      Polygon.annotateFrom p ((order.take n).foldl (Polygon.markEdge p) seen) (order.drop n) := by
  induction n generalizing seen order with
  | zero => rfl
  | succ n ih => cases order <;> simp [Polygon.annotateFrom, ih]

private theorem insert_chunk {before after : State} {ref : ready.polygon.IndexedMap}
    (rep : Represents before.map ref) (valid : ref.Verified)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    {edges : Array Edge} (known : EdgeIds ready.polygon edges)
    (cache : PhaseTrace) (order old : List ready.polygon.Index)
    (marked : before.inserted = Polygon.IndexedMap.markInserted old)
    (ran : (order.map Fin.val).foldlM
      (fun st edge => GuardedMap.insert st s.points edges s.boxes (cacheWords cache) edge) before = some after) :
    ∃ next, ref.insertAllCached cache order (Polygon.annotateFrom ready.polygon before.seen order) = some next ∧
      Represents after.map next ∧ next.Verified ∧
      next.map.links.size = next.map.history.nodes.size ∧
      after.seen = order.foldl (Polygon.markEdge ready.polygon) before.seen ∧
      after.inserted = Polygon.IndexedMap.markInserted (order.reverse ++ old) := by
  induction order generalizing before ref old with
  | nil =>
    cases ran
    exact ⟨_, rfl, rep, valid, aligned, rfl, marked⟩
  | cons i tail ih =>
    simp only [List.map_cons, List.foldlM_cons] at ran
    obtain ⟨advance, hi, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨h, r, cacheAt, add, rep', valid', aligned', seen', marked'⟩ :=
      insert_step ready rep valid aligned known cache i old marked hi
    obtain ⟨next, exactTail, repNext, validNext, alignedNext, seenNext, markedNext⟩ :=
      ih rep' valid' aligned' (i :: old) marked' rest
    rw [seen'] at exactTail seenNext
    exact ⟨next, by simp [Polygon.IndexedMap.insertAllCached, Polygon.annotateFrom, cacheAt, add,
      exactTail, Option.bind], repNext, validNext, alignedNext,
      by simpa only [List.foldl_cons] using seenNext,
      by simpa [List.reverse_cons, List.append_assoc] using markedNext⟩

private theorem annotate_edges {p : Polygon ℝ} (seen : Array Bool) (order : List p.Index) :
    (Polygon.annotateFrom p seen order).map (·.edge) = order.map p.edge := by
  induction order generalizing seen with
  | nil => rfl
  | cons i xs ih =>
    simp only [Polygon.annotateFrom, List.map_cons, ih]
    congr 1
    unfold Polygon.insertion
    split <;> rfl

private theorem phaseHead {p : Polygon ℝ} (first rest : List p.Index) :
    (first.reverse ++ rest).head?.map Fin.val =
      ((first.map Fin.val).getLast?).orElse (fun _ => rest.head?.map Fin.val) := by
  rw [List.head?_append, List.head?_reverse, List.getLast?_map]
  cases first.getLast? <;> rfl

private theorem phases_refines {edges : Array Edge} (known : EdgeIds ready.polygon edges)
    (simple : ready.polygon.Simple)
    {st : State} {ref : ready.polygon.IndexedMap} (rep : Represents st.map ref)
    (verified : ref.Verified) (aligned : ref.map.links.size = ref.map.history.nodes.size)
    (old order : List ready.polygon.Index)
    (marked : st.inserted = Polygon.IndexedMap.markInserted old)
    (good : ref.map.CorrectPrefix (old.map ready.polygon.edge))
    (initial : old = [] → ref = Polygon.IndexedMap.empty ready.polygon)
    (flags : Insertion.CorrectFlags (old.map ready.polygon.edge)
      (Polygon.annotateFrom ready.polygon st.seen order))
    (distinct : ((order.map ready.polygon.edge).reverse ++ old.map ready.polygon.edge).Nodup)
    (nc : NonCrossingPrefix ((order.map ready.polygon.edge).reverse ++ old.map ready.polygon.edge))
    (heights : DistinctVertexHeights ((order.map ready.polygon.edge).reverse ++ old.map ready.polygon.edge))
    (schedule : List Nat) (total : schedule.sum = order.length) {map : GuardedMap}
    (ran : GuardedMap.phases s.points edges s.boxes schedule (order.map Fin.val)
      (old.head?.map Fin.val) st = some map) :
    ∃ final, ref.insertPhases old schedule order (Polygon.annotateFrom ready.polygon st.seen order) =
      some final ∧ Represents map final := by
  induction schedule generalizing st ref old order with
  | nil =>
    have emptyOrder : order = [] := List.length_eq_zero_iff.mp (by simpa using total.symm)
    subst order
    cases ran
    exact ⟨_, rfl, rep⟩
  | cons count rest ih =>
    let chunk := order.take count
    let suffix := order.drop count
    let done := chunk.reverse ++ old
    simp only [GuardedMap.phases, marked] at ran
    obtain ⟨hints, refreshed, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨cache, cached, hHints⟩ :=
      refresh_refines ready rep verified (fun live => good.realizes.nonempty live)
        known old refreshed
    change hints = cacheWords cache at hHints
    obtain ⟨advance, inserted, guardedTail⟩ := Option.bind_eq_some_iff.mp ran
    rw [← List.map_take, hHints] at inserted
    obtain ⟨next, exactChunk, nextRep, nextV, nextAligned, afterSeen, afterMarks⟩ :=
      insert_chunk ready rep verified aligned known cache chunk old marked inserted
    have decompose : (order.map ready.polygon.edge).reverse ++ old.map ready.polygon.edge =
        (suffix.map ready.polygon.edge).reverse ++ done.map ready.polygon.edge := by
      have partition : chunk ++ suffix = order := List.take_append_drop count order
      calc
        _ = ((chunk ++ suffix).map ready.polygon.edge).reverse ++ old.map ready.polygon.edge :=
          congrArg (fun xs => (xs.map ready.polygon.edge).reverse ++ old.map ready.polygon.edge) partition.symm
        _ = _ := by simp only [List.map_append, List.reverse_append, List.append_assoc, done, List.map_reverse]
    have chunkFlags : Insertion.CorrectFlags (old.map ready.polygon.edge)
        (Polygon.annotateFrom ready.polygon st.seen chunk) := by
      rw [← annotate_take]
      exact Insertion.correctFlags_take flags count
    have chunkDistinct : (done.map ready.polygon.edge).Nodup :=
      (decompose ▸ distinct).of_append_right
    have chunkSub : ∀ e ∈ done.map ready.polygon.edge,
        e ∈ (order.map ready.polygon.edge).reverse ++ old.map ready.polygon.edge := by
      rw [decompose]
      exact fun _ h => List.mem_append_right _ h
    obtain ⟨expectedCache, builtCache, _, validHints, _, _⟩ :=
      Polygon.IndexedMap.cachePhase_correct verified simple good initial
    have cacheEq : expectedCache = cache := Option.some.inj (builtCache.symm.trans cached)
    subst expectedCache
    have usable (i : ready.polygon.Index) (mem : i ∈ chunk) :
        ∃ h, cache.at i = some h ∧ h.Valid ref i := by
      have absent : i ∉ old := by
        intro hi
        have inChunk : ready.polygon.edge i ∈ (chunk.map ready.polygon.edge).reverse :=
          List.mem_reverse.mpr (List.mem_map.mpr ⟨i, mem, rfl⟩)
        have inOld : ready.polygon.edge i ∈ old.map ready.polygon.edge :=
          List.mem_map.mpr ⟨i, hi, rfl⟩
        have nodup : ((chunk.map ready.polygon.edge).reverse ++ old.map ready.polygon.edge).Nodup := by
          simpa [done] using chunkDistinct
        exact (List.nodup_append.mp nodup).2.2 _ inChunk _ inOld rfl
      obtain ⟨h, there, located⟩ := validHints i absent
      exact ⟨h, there, located.valid⟩
    have supportSet (f : Segment ℝ) (hf : f ∈
        (chunk.map ready.polygon.edge).reverse ++ old.map ready.polygon.edge) :
        f ∈ (order.map ready.polygon.edge).reverse ++ old.map ready.polygon.edge :=
      chunkSub f (by simpa [done] using hf)
    have prefixNodup : ((chunk.map ready.polygon.edge).reverse ++ old.map ready.polygon.edge).Nodup := by
      simpa [done] using chunkDistinct
    obtain ⟨exactNext, exactInserted, exactRoot, _, nextGood⟩ :=
      Polygon.IndexedMap.insertAllCached_correct verified good (annotate_edges st.seen chunk)
        chunkFlags prefixNodup (nc.mono supportSet) (heights.mono supportSet) cache usable
    have exactEq : exactNext = next := Option.some.inj (exactInserted.symm.trans exactChunk)
    subst exactNext
    have nextInitial : done = [] → next = Polygon.IndexedMap.empty ready.polygon := by
      intro eq
      obtain ⟨noChunk, noOld⟩ := List.append_eq_nil_iff.mp (show chunk.reverse ++ old = [] from eq)
      have chunkEmpty := List.reverse_eq_nil_iff.mp noChunk
      simp [chunkEmpty, Polygon.annotateFrom, Polygon.IndexedMap.insertAll] at exactRoot
      rw [← exactRoot, initial noOld]
    have tailFlags : Insertion.CorrectFlags (done.map ready.polygon.edge)
        (Polygon.annotateFrom ready.polygon advance.seen suffix) := by
      have dropped := Insertion.correctFlags_drop flags count
      rw [annotate_take, annotate_drop, ← afterSeen, annotate_edges] at dropped
      simpa only [done, suffix, List.map_append, List.map_reverse] using dropped
    have restSize : rest.sum = suffix.length := by
      have t : count + rest.sum = order.length := total
      simp only [suffix, List.length_drop]
      omega
    rw [← List.map_drop, ← List.map_take, ← phaseHead] at guardedTail
    obtain ⟨final, exactTail, rel⟩ := ih nextRep nextV nextAligned done suffix afterMarks
      (by simpa [done] using nextGood) nextInitial tailFlags (decompose ▸ distinct)
      (decompose ▸ nc) (decompose ▸ heights) restSize guardedTail
    refine ⟨final, ?_, rel⟩
    simp [Polygon.IndexedMap.insertPhases, cached, annotate_take, annotate_drop, ← afterSeen,
      ← show chunk = order.take count from rfl, ← show suffix = order.drop count from rfl,
      Option.bind, exactChunk, exactTail, done]

/-- For a simple polygon and a valid permutation, every completed guarded
map is the exact indexed construction of that permutation. Both the phase
cache and the full neighbor repair are included in the refinement. -/
theorem build_refines (simple : ready.polygon.Simple)
    (order : List ready.polygon.Index)
    (perm : (order.map ready.polygon.edge).Perm ready.polygon.edges)
    {map : GuardedMap}
    (ran : GuardedMap.build s.points s.boxes (order.map Fin.val) = some map) :
    ∃ r, ready.polygon.trapezoidateIndexed order = some r ∧ Represents map r := by
  unfold GuardedMap.build at ran
  dsimp only at ran
  split at ran
  · contradiction
  · obtain ⟨edges, prepared, phasesRan⟩ := Option.bind_eq_some_iff.mp ran
    have known := edgeIds_of_mapM ready (ready.points ▸ prepared)
    let p := ready.polygon
    have size : s.points.size = p.vertices.size := by rw [ready.points, ready.polygon_size]
    have orderSize : order.length = p.vertices.size := by
      simpa [Polygon.edges, p, ready.polygon_size] using perm.length_eq
    let schedule := logarithmicPhaseSizes p.vertices.size
    have total : schedule.sum = order.length := by simp [schedule, logarithmicPhaseSizes_sum, orderSize]
    have noDup : ((order.map p.edge).reverse ++ ([] : List (Segment ℝ))).Nodup := by
      simpa using perm.nodup_iff.mpr p.edges_nodup
    have includes : ∀ e ∈ (order.map p.edge).reverse ++ ([] : List (Segment ℝ)), e ∈ p.edges := by
      intro e he
      exact perm.mem_iff.mp (by simpa using he)
    let start : State := {
      seen := Array.replicate p.vertices.size false
      inserted := Array.replicate p.vertices.size false }
    have native : GuardedMap.phases s.points edges.toArray s.boxes schedule (order.map Fin.val)
        none start = some map := by simpa only [size] using phasesRan
    obtain ⟨r, exactRun, represents⟩ :=
      phases_refines ready known simple (st := start) (represents_empty p) (Polygon.IndexedMap.empty_verified p)
        rfl [] order (by rfl) LinkedMap.empty_endpointStage (fun _ => rfl)
        (p.annotate_spec order).2 noDup (p.noncrossing_edges simple |>.mono includes)
        (p.distinct_edge_heights.mono includes) schedule total native
    have exactRun : p.trapezoidatePhased schedule order = some r := exactRun
    rw [p.trapezoidatePhased_eq_indexed simple schedule perm total] at exactRun
    exact ⟨r, exactRun, represents⟩

end Seidel.IEEE.Binary64.GuardedMap
