import Seidel.StorageWork
import Seidel.BoundaryTrace

/-! Source-level buffer space for the in-place word/field RAM. Payloads are charged
inline, including option tags, and each cons has a tail pointer. Array backing
stores are charged to the map or the bucket array. No copy-on-write heap or
machine-stack-layout assumption is made about Lean's native compiler. -/

namespace Seidel.TrapezoidMap

open private appendRuns from Seidel.Thread

variable {K : Type} [LT K]

/-- Four option tags, two 2-coordinate wall origins and two 4-coordinate supports. -/
def cellWords : Nat := 4 + 2*2 + 2*4

/-- Additional list buffers of the actual remapping recursion. The reverse of a
source list uses two words per entry; map and append each produce a list with two
IDs and a tail pointer. Append shares its right operand, hence never recopies a
recursive suffix. One activation holds the arguments, child, results and cursors
(at most sixteen words with immutable input records referenced by address). -/
def remapWords (runs : List (CutRun K)) : Nat :=
  (runs.map fun r => 2*r.sourcesRev.reverse.length +
    3*(r.sourcesRev.reverse.map (fun id => (id,(0 : CellId)))).length +
    3*r.sourcesRev.length + 16).sum

/-- Shape of the returned remap list, independent of where new nodes start. -/
theorem appendRuns_remap_length (nodes : Array (Node K)) (runs : List (CutRun K)) :
    (appendRuns nodes runs).2.length = (runs.map fun r => r.sourcesRev.length).sum := by
  induction runs generalizing nodes with
  | nil => rfl
  | cons r rs ih => simp [appendRuns,ih]

private theorem remapWords_eq (runs : List (CutRun K)) :
    remapWords runs = 8*(runs.map fun r => r.sourcesRev.length).sum + 16*runs.length := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    simp only [remapWords, List.map_cons, List.sum_cons, List.length_reverse, List.length_map,
      List.length_cons] at *
    omega

variable [DecidableEq K]

theorem cutRemapWords (s : Segment K) (side : CutSide) (rows : List (CellId × Trapezoid K)) :
    remapWords (cutRuns s side rows) ≤ 24*rows.length := by
  rw [remapWords_eq, cutRuns_source_visits]
  have := cutRuns_length_le s side rows
  omega

/-- Payload held by one completed or current run, including the output-list
link. Its source list is singly linked and grows by one cons on a merge. -/
def runWords (r : CutRun K) := cellWords + 2 + 2*r.sourcesRev.length

/-- Read the actual merge decision. A merge reuses the accumulator's tail; a
break holds its completed run while the remaining rows are processed. Frames
and the temporary half-cell are charged separately in the enclosing ledger. -/
def collectPeak (s : Segment K) (side : CutSide) (r : CutRun K) :
    List (CellId × Trapezoid K) → Nat
  | [] => runWords r
  | (id,c) :: rest =>
    let next := cutHalf s side c
    if r.cell.top = next.bottom ∧ r.cell.left = next.left ∧ r.cell.right = next.right then
      max (runWords r) (collectPeak s side
        ⟨{r.cell with top := next.top}, id :: r.sourcesRev⟩ rest)
    else
      runWords r + collectPeak s side ⟨next,[id]⟩ rest

theorem collectPeak_le (s : Segment K) (side : CutSide) (r : CutRun K)
    (rows : List (CellId × Trapezoid K)) :
    collectPeak s side r rows ≤ runWords r + 20*rows.length := by
  induction rows generalizing r with
  | nil => simp [collectPeak]
  | cons row rest ih =>
    obtain ⟨id,c⟩ := row
    simp only [collectPeak, List.length_cons]
    split
    · apply max_le
      · omega
      · apply (ih _).trans
        simp [runWords]; omega
    · have b := ih (⟨cutHalf s side c, [id]⟩ : CutRun K)
      simp only [runWords, cellWords, List.length_cons, List.length_nil] at *
      omega

open private collectRuns from Seidel.Thread

private theorem collectRuns_words_le (s : Segment K) (side : CutSide) (r : CutRun K)
    (rows : List (CellId × Trapezoid K)) :
    ((collectRuns s side r rows).map runWords).sum ≤ collectPeak s side r rows := by
  induction rows generalizing r with
  | nil => simp [collectRuns, collectPeak]
  | cons row rest ih =>
    obtain ⟨id,c⟩ := row
    simp only [collectRuns, collectPeak]
    split
    · exact (ih _).trans (le_max_right ..)
    · simpa using Nat.add_le_add_left (ih _) (runWords r)

def cutRunPeak (s : Segment K) (side : CutSide) : List (CellId × Trapezoid K) → Nat
  | [] => 0
  | (id,c)::rest => collectPeak s side ⟨cutHalf s side c,[id]⟩ rest

theorem cutRunPeak_spec (s : Segment K) (side : CutSide) (rows : List (CellId × Trapezoid K)) :
    ((cutRuns s side rows).map runWords).sum ≤ cutRunPeak s side rows ∧
    cutRunPeak s side rows ≤ 20*rows.length := by
  cases rows with
  | nil => exact ⟨by rfl, by rfl⟩
  | cons row rest =>
    obtain ⟨id,c⟩ := row
    refine ⟨collectRuns_words_le .., (collectPeak_le ..).trans ?_⟩
    simp [runWords,cellWords]; omega

/-- Count the actual zip buffer consumed by the replacement fold. Every entry has
two (source,child) pairs and one tail pointer. -/
def zipWords (m : TrapezoidMap K) (s : Segment K) (rows : List (CellId × Trapezoid K)) :=
  let left := appendRuns m.nodes (cutRuns s .left rows)
  let right := appendRuns left.1 (cutRuns s .right rows)
  5*(left.2.zip right.2).length

theorem zipWords_eq (m : TrapezoidMap K) (s : Segment K) (rows : List (CellId × Trapezoid K)) :
    zipWords m s rows = 5*rows.length := by
  simp [zipWords, List.length_zip, appendRuns_remap_length, cutRuns_source_visits]

end Seidel.TrapezoidMap

namespace Seidel.LinkedMap

open TrapezoidMap

variable {K : Type} [Field K] [LinearOrder K]

/-- Full inline copies of the old address, two list heads and tail pointer,
and both captured old adjacency lists. Sharing the old lists only saves space. -/
def snapshotWords (m : LinkedMap K) (rows : List (CellId × Trapezoid K)) :=
  4*(rows.map fun row => (row.1, m.links[row.1]?.getD {})).length +
    2*m.cutNeighborRepairCount rows

/-- Sum of the sizes of all named buffers, allowing all of them to coexist.
Rows include the cell, ID and list link. Each of four cutRuns passes gets a cell,
source pointer, output cons and activation per row, plus its source cons cells.
The two history remappings charge their reverses, pair maps, appends and
activations separately. The zip is consumed by a fold. The fresh-slot range is a
list of IDs. Repairs may copy a cons for every scanned entry, add two new conses
per candidate, and materialize two successor lists of length at most two, the
second up to twice per old adjacency. Sixteen additional words per active row
cover the successful input-thread walk activation. Constant local slots and the
return records have a fixed root allowance. -/
def cutScratchWords (m : LinkedMap K) (s : Segment K) (rows : List (CellId × Trapezoid K)) :=
  let runs := fun side => cutRuns s side rows
  let perSide := fun side =>
    (cellWords+16)*rows.length + cutRunPeak s side rows
  let growth := (List.range ((m.history.applyThread s rows).nodes.size-m.links.size)).length
  let scan := (repairWithReads (m.history.applyThread s rows) (m.cutLinkSeed s rows)
    (m.cutLinkActions s rows)).2
  64 + (cellWords+2+16)*rows.length + 2*(perSide .left + perSide .right) +
    remapWords (runs .left) + remapWords (runs .right) + zipWords m.history s rows +
    m.snapshotWords rows + 2*growth + 2*scan + 4*m.cutNeighborPairTests s rows +
    12*m.cutNeighborRepairCount rows

theorem Threaded.cutScratchWords_le [IsStrictOrderedRing K] {m : LinkedMap K}
    {edges : List (Segment K)} {s : Segment K} {rows : List (CellId × Trapezoid K)}
    (t : m.Threaded edges s rows) (aligned : m.links.size = m.history.nodes.size) :
    m.cutScratchWords s rows ≤ 64+900*rows.length := by
  have lv := fun row hr => t.live row hr
  have r := cutNeighborRepairCount_le t.prepared.neighbors lv
  have p := cutNeighborPairTests_le s t.prepared.neighbors lv
  have a := (t.repairWithReads_spec aligned).2
  have l := cutRemapWords s .left rows
  have h := cutRemapWords s .right rows
  have gl := (cutRunPeak_spec s .left rows).2
  have gr := (cutRunPeak_spec s .right rows).2
  have g := m.history.applyThread_nodes_le s rows
  simp only [cutScratchWords, snapshotWords, List.length_map, List.length_range, aligned,
    zipWords_eq, cellWords]
  omega

end Seidel.LinkedMap

namespace Seidel.LinkedMap

open TrapezoidMap

variable {K : Type} [Field K] [LinearOrder K]

/-- Two temporary split cells, two 4-option tag records, the old links and fixed
cursors; allow both new singleton lists, copies of all redirected entries, and
a frame for each older neighbor. History and parallel array slots installed by a
successful split are charged as retained map storage. -/
def wallScratchWords (m : LinkedMap K) (id : CellId) :=
  let old := m.links[id]?.getD {}
  32 + 2*cellWords + 2*8 + 4 + 2*m.wallRedirectVisits id +
    8*(old.below.length+old.above.length)

theorem wallScratchWords_le {m : LinkedMap K} (correct : m.NeighborsCorrect)
    {id : CellId} (live : ∃ c, m.history.cell? id = some c) :
    m.wallScratchWords id ≤ 132 := by
  have visits := wallRedirectVisits_le correct live
  obtain ⟨ns, atId, _, _, lo, hi, _, _⟩ := correct id live
  simp only [wallScratchWords, atId, Option.getD_some, cellWords]
  omega

/-- Uniform peak envelope over either endpoint split and the subsequent indexed
cut, measured above the resident persistent map. -/
theorem Threaded.updateScratchPeak_le [IsStrictOrderedRing K] {m lo hi : LinkedMap K}
    {edges : List (Segment K)} {s : Segment K} {rows : List (CellId × Trapezoid K)}
    (t : m.Threaded edges s rows) (aligned : m.links.size = m.history.nodes.size)
    (lc : lo.NeighborsCorrect) (hc : hi.NeighborsCorrect) (i j : CellId)
    (il : ∃ c, lo.history.cell? i = some c) (jl : ∃ c, hi.history.cell? j = some c) :
    max (lo.wallScratchWords i) (max (hi.wallScratchWords j) (m.cutScratchWords s rows)) ≤
      132 + 900*m.history.nodes.size := by
  have a := wallScratchWords_le lc il
  have b := wallScratchWords_le hc jl
  have c := t.cutScratchWords_le aligned
  have h := t.rowCount_le_history
  omega

end Seidel.LinkedMap

namespace Seidel.Polygon.IndexedMap

variable {K : Type} [Field K] [LinearOrder K] {P : Polygon K}

open private enterBucket from Seidel.PhaseAnchors

omit [Field K] in
private theorem foldBuckets_size (events : List (P.Index × CellId)) (a : Array (List CellId)) :
    (events.foldl enterBucket a).size = a.size := by
  induction events generalizing a with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, ih]; simp [enterBucket]

omit [Field K] in
theorem wallBuckets_size (m : P.IndexedMap) : m.wallBuckets.size = P.vertices.size := by
  simp [wallBuckets, foldBuckets_size]

/-- One array slot per input vertex, two words per bucket entry, three per
(vertex,cell) event plus a second copy for flatMap's append. The history range
is a two-word ID list. The per-slot allowance covers up to two local wall IDs,
their option-to-list and append cells, and pending traversal cursors. -/
def anchorScratchWords (m : P.IndexedMap) :=
  32 + m.wallBuckets.size +
    2*(∑ v : P.Index, (bucket m.wallBuckets v).length) +
    6*m.anchorEvents.length + (2+16)*(List.range m.map.history.nodes.size).length

omit [Field K] in
theorem anchorScratchWords_le (m : P.IndexedMap) :
    m.anchorScratchWords ≤ 32 + P.vertices.size + 34*m.map.history.nodes.size := by
  have a := wallBuckets_total_length_le m
  have e := anchorEvents_length_le m
  simp only [anchorScratchWords, wallBuckets_size, List.length_range]
  omega

open private markInserted from Seidel.BoundaryTrace

omit [Field K] in
theorem markInserted_size (old : List P.Index) : (markInserted old).size = P.vertices.size := by
  have each (ids : List P.Index) (a : Array Bool) :
      (ids.foldl (fun flags i => flags.setIfInBounds i.val true) a).size = a.size := by
    induction ids generalizing a with
    | nil => rfl
    | cons i rest ih => rw [List.foldl_cons, ih, Array.size_setIfInBounds]
  simp [markInserted, each]

/-- The flags, boundary order, hint array, and the non-tail scan continuations.
One pending continuation saves the current edge, direction, two cell IDs and
row counter with its return address; sixteen words per edge also accommodate
loop references. The inner read-only walk is tail-recursive. -/
def phaseScratchWords (m : P.IndexedMap) (old : List P.Index) (first : P.Index) (result : PhaseTrace) :=
  m.anchorScratchWords + (markInserted old).size +
    (2+16)*(P.boundaryOrder first).length + 3*result.hints.size + 32

theorem phaseScratchWords_le [IsStrictOrderedRing K] {m : P.IndexedMap} (verified : m.Verified)
    (simple : P.Simple) {old : List P.Index} (good : m.map.CorrectPrefix (old.map P.edge))
    (initial : old = [] → m = empty P) (first : P.Index) {result : PhaseTrace}
    (ran : m.cachePhase old = some result) :
    m.phaseScratchWords old first result ≤ 64 + 23*P.vertices.size + 34*m.map.history.nodes.size := by
  obtain ⟨r, hr, size, _⟩ := cachePhase_correct verified simple good initial
  rw [ran] at hr
  cases hr
  have b := anchorScratchWords_le m
  simp only [phaseScratchWords, size, markInserted_size, boundaryOrder_length]
  omega

end Seidel.Polygon.IndexedMap
