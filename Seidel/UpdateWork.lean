import Seidel.NeighborWork
import Seidel.IndexedMap

namespace Seidel

open TrapezoidMap

namespace TrapezoidMap

variable {K : Type} [LT K] [DecidableEq K]

/-- Total visits of a pass over all reversed source lists on one side. This applies
separately to reverse, map and append in history installation and to getLast? in tag creation. -/
theorem cutRuns_source_visits (s : Segment K) (side : CutSide)
    (rows : List (CellId × Trapezoid K)) :
    ((cutRuns s side rows).map fun run => run.sourcesRev.length).sum = rows.length := by
  simpa [List.length_flatMap, Function.comp_def] using
    congrArg List.length (cutRuns_sources s side rows)

open private collectRuns from Seidel.Thread

/-- Count comparisons of coordinates in the short-circuit merge test. A finite
wall key has two coordinates and a finite support has four. -/
private def mergeComparisons (a b : Trapezoid K) :=
  if a.top = b.bottom then (if a.left = b.left then 10 else 6) else 2

private def collectMeasured (s : Segment K) (side : CutSide) (r : CutRun K) :
    List (CellId × Trapezoid K) → List (CutRun K) × Nat
  | [] => ([r],0)
  | (id,c)::rest =>
    let next := cutHalf s side c
    let charge := mergeComparisons r.cell next
    if r.cell.top = next.bottom ∧ r.cell.left = next.left ∧ r.cell.right = next.right then
      let (rs,k) := collectMeasured s side ⟨{ r.cell with top := next.top }, id::r.sourcesRev⟩ rest
      (rs,charge+k)
    else
      let (rs,k) := collectMeasured s side ⟨next,[id]⟩ rest
      (r::rs,charge+k)

private theorem collectMeasured_spec (s : Segment K) (side : CutSide) (r : CutRun K)
    (rows : List (CellId × Trapezoid K)) :
    (collectMeasured s side r rows).1 = collectRuns s side r rows ∧
    (collectMeasured s side r rows).2 ≤ 10*rows.length := by
  induction rows generalizing r with
  | nil => exact ⟨rfl, by simp [collectMeasured]⟩
  | cons row rest ih =>
    obtain ⟨id,c⟩ := row
    have lim : mergeComparisons r.cell (cutHalf s side c) ≤ 10 := by
      unfold mergeComparisons; split_ifs <;> decide
    simp only [collectMeasured, collectRuns, List.length_cons, Nat.mul_succ]
    split <;> constructor
    · exact (ih _).1
    · exact (Nat.add_le_add lim (ih _).2).trans_eq (Nat.add_comm ..)
    · exact congrArg (r :: ·) (ih _).1
    · exact (Nat.add_le_add lim (ih _).2).trans_eq (Nat.add_comm ..)

def cutRunsMeasured (s : Segment K) (side : CutSide) :
    List (CellId × Trapezoid K) → List (CutRun K) × Nat
  | [] => ([],0)
  | (id,c)::rows => collectMeasured s side ⟨cutHalf s side c,[id]⟩ rows

theorem cutRunsMeasured_spec (s : Segment K) (side : CutSide) (rows : List (CellId × Trapezoid K)) :
    (cutRunsMeasured s side rows).1 = cutRuns s side rows ∧
    (cutRunsMeasured s side rows).2 ≤ 10*(rows.length-1) := by
  cases rows with
  | nil => exact ⟨rfl, by simp [cutRunsMeasured]⟩
  | cons row rest => exact collectMeasured_spec s side _ _

end TrapezoidMap

namespace Trapezoid

variable {K : Type} [Field K] [LinearOrder K]

/-- Charge the six field operations in xAt for each finite support. -/
private def supportRead (support : Option (Segment K)) (y : K) : Option K × Nat :=
  match support with
  | none => (none, 0)
  | some s => (some (s.xAt y), 6)

private def takeBound (f : K → K → K) : Option K → Option K → Option K
  | none, b => b
  | some a, none => some a
  | some a, some b => some (f a b)

/-- Measured wall predicate. Charge both coordinates of a point equality and
the maximal three bound comparisons, allowing for short-circuit evaluation. -/
def wallTestWithCost (a b : Trapezoid K) : Bool × Nat :=
  match a.top, b.bottom with
  | some p, some q =>
    if p = q then
      let (al, ca) := supportRead a.left p.y
      let (bl, cb) := supportRead b.left p.y
      let (ar, cc) := supportRead a.right p.y
      let (br, cd) := supportRead b.right p.y
      let answer := match takeBound max al bl, takeBound min ar br with
        | some l, some r => decide (l < r)
        | _, _ => true
      (answer, 5 + ca + cb + cc + cd)
    else (false, 2)
  | _, _ => (false, 0)

theorem wallTestWithCost_spec (a b : Trapezoid K) :
    (wallTestWithCost a b).1 = a.sharesWallAbove b ∧ (wallTestWithCost a b).2 ≤ 29 := by
  obtain ⟨ab, atp, al, ar⟩ := a
  obtain ⟨bb, bt, bl, br⟩ := b
  cases atp <;> cases bb <;> simp [wallTestWithCost, sharesWallAbove]
  split
  · rename_i eq
    simp only [eq, decide_true, Bool.true_and]
    cases al <;> cases ar <;> cases bl <;> cases br <;> exact ⟨rfl, by simp [supportRead]⟩
  · simp_all

end Trapezoid

namespace LinkedMap

variable {K : Type} [Field K] [LinearOrder K]

/-- Inspecting a list node covers one equality test in erase or membership.
Charge both complete input lists even when a search stops early or a pair fails
its wall test. Updating above leaves below unchanged even for equal addresses. -/
def CutLinkAction.listReads (links : Array NeighborLinks) : CutLinkAction → Nat
  | .clear _ => 0
  | .erase a b | .connect a b =>
    (LinkSide.above.entries links a a).length + (LinkSide.below.entries links b b).length

/-- A charged execution of the actual repair actions. The second component counts
the full lengths of the candidate lists as they exist immediately before each action. -/
def repairWithReads (h : TrapezoidMap K) (links : Array NeighborLinks) :
    List CutLinkAction → Array NeighborLinks × Nat
  | [] => (links, 0)
  | op :: ops =>
    let (result, reads) := repairWithReads h (op.apply h links) ops
    (result, op.listReads links + reads)

theorem repairWithReads_links (h : TrapezoidMap K) (links : Array NeighborLinks) (ops : List CutLinkAction) :
    (repairWithReads h links ops).1 = ops.foldl (CutLinkAction.apply h) links := by
  induction ops generalizing links with
  | nil => rfl
  | cons op ops ih => exact ih _

private theorem repairWithReads_le (h : TrapezoidMap K) (links : Array NeighborLinks)
    (ops : List CutLinkAction) (bounded : ∀ (i : Nat) (op : CutLinkAction), ops[i]? = some op →
      op.listReads ((ops.take i).foldl (CutLinkAction.apply h) links) ≤ 8) :
    (repairWithReads h links ops).2 ≤ 8 * ops.length := by
  induction ops generalizing links with
  | nil => simp [repairWithReads]
  | cons op ops ih =>
    have head := bounded 0 op (by simp)
    have tail := ih (op.apply h links) (fun i o hi => by
      simpa using bounded (i+1) o (by simpa using hi))
    simp only [List.take_zero, List.foldl_nil] at head
    simp only [repairWithReads, List.length_cons, Nat.mul_succ]
    omega

/-- The measured repair returns the same links as the executable update and
inspects at most 168 neighbor-list entries per old thread row. -/
theorem Threaded.repairWithReads_spec [IsStrictOrderedRing K] {m : LinkedMap K}
    {edges : List (Segment K)} {s : Segment K} {rows : List (CellId × Trapezoid K)}
    (threaded : m.Threaded edges s rows) (aligned : m.links.size = m.history.nodes.size) :
    let result := repairWithReads (m.history.applyThread s rows) (m.cutLinkSeed s rows)
      (m.cutLinkActions s rows)
    result.1 = (m.cutThread s rows).links ∧ result.2 ≤ 168 * rows.length := by
  refine ⟨(repairWithReads_links ..).trans (cutThread_links_eq_actions ..).symm, ?_⟩
  apply (repairWithReads_le _ _ _ ?_).trans
  · have := cutLinkActions_length_le s threaded.prepared.neighbors (fun _ hr => threaded.live _ hr)
    omega
  · intro i op atOp
    have b := fun side id addr => threaded.cutLinkActions_address_length_le aligned side atOp (id := id) addr
    cases op with
    | clear => simp [CutLinkAction.listReads]
    | erase a c | connect a c =>
      exact Nat.add_le_add (b .above a (by simp [CutLinkAction.addresses]))
        (b .below c (by simp [CutLinkAction.addresses]))

/-- Source-list traversals performed by the history and original-ID loops.
Reverse, map and append each visit every source in appendRuns. The tag reader
may visit every source once again to fetch the first original source. -/
def sourceListVisits (s : Segment K) (rows : List (CellId × Trapezoid K)) :=
  let visits := fun side => ((cutRuns s side rows).map fun r => r.sourcesRev.length).sum
  4 * (visits .left + visits .right)

omit [Field K] in
theorem sourceListVisits_eq (s : Segment K) (rows : List (CellId × Trapezoid K)) :
    sourceListVisits s rows = 8 * rows.length := by
  simp [sourceListVisits, cutRuns_source_visits]; omega

/-- One reciprocal redirect replaces IDs by a map and preserves both degrees. -/
def redirected (side : LinkSide) (old dest : CellId) (ns : NeighborLinks) : NeighborLinks :=
  let rep := fun k => if k = old then dest else k
  match side with
  | .above => { ns with above := ns.above.map rep }
  | .below => { ns with below := ns.below.map rep }

def redirectSweep (side : LinkSide) (old dest : CellId) (links : Array NeighborLinks)
    (ids : List CellId) :=
  ids.foldl (fun ls i => ls.modify i (redirected side old dest)) links

theorem redirectSweep_lengths (side view : LinkSide) (old dest i : CellId)
    (links : Array NeighborLinks) (ids : List CellId) :
    (view.entries (redirectSweep side old dest links ids) i i).length =
      (view.entries links i i).length := by
  induction ids generalizing links with
  | nil => rfl
  | cons j js ih =>
    rw [show redirectSweep side old dest links (j::js) =
      redirectSweep side old dest (links.modify j (redirected side old dest)) js by rfl, ih]
    cases view <;> cases side <;> by_cases eq : j = i <;>
      simp [LinkSide.entries, Array.getElem?_modify, eq] <;>
      cases links[i]? <;> simp [redirected]

omit [Field K] in
/-- The two length-preserving sweeps are exactly the folds used by openWall. -/
theorem openWall_sweeps (m : LinkedMap K) (id : CellId) (p : Point K) (old : NeighborLinks)
    (c : Trapezoid K) (hc : m.history.cell? id = some c) (ho : m.links[id]? = some old)
    (ha : m.links.size = m.history.nodes.size) :
    (m.openWall id p).map LinkedMap.links =
      some (((((redirectSweep .below id (m.history.nodes.size+1)
        (redirectSweep .above id m.history.nodes.size m.links old.below) old.above).setIfInBounds id
        {}).push { below := old.below, above := [m.history.nodes.size+1] }).push
        { below := [m.history.nodes.size], above := old.above })) := by
  simp only [openWall, hc, ho, ha, ↓reduceIte]
  rfl

/-- Full inner redirect list lengths for the two folds in an endpoint split. All
preceding replacements preserve the length read at a subsequent address. -/
def wallRedirectVisits (m : LinkedMap K) (id : CellId) :=
  let ns := m.links[id]?.getD {}
  (ns.below.map (fun i => (LinkSide.above.entries m.links i i).length)).sum +
    (ns.above.map (fun i => (LinkSide.below.entries m.links i i).length)).sum

private theorem sumTwo (ids : List CellId) (f : CellId → Nat) (h : ∀ i ∈ ids, f i ≤ 2) :
    (ids.map f).sum ≤ 2 * ids.length := by
  induction ids with
  | nil => simp
  | cons k ks ih =>
    have a := h k (by simp)
    have b := ih (fun i hi => h i (by simp [hi]))
    simp; omega

theorem wallRedirectVisits_le {m : LinkedMap K} (valid : m.NeighborsCorrect)
    {id : CellId} (live : ∃ c, m.history.cell? id = some c) : wallRedirectVisits m id ≤ 8 := by
  obtain ⟨ns, stored, _, _, lb, la, below, above⟩ := valid id live
  simp only [wallRedirectVisits, stored, Option.getD_some]
  have lo := sumTwo ns.below (fun i => (LinkSide.above.entries m.links i i).length) (by
    intro i hi
    obtain ⟨c, _, hc, _, _⟩ := (below i).mp hi
    obtain ⟨v, hv, _, _, _, h, _, _⟩ := valid i ⟨c,hc⟩
    simpa [LinkSide.entries, hv] using h)
  have up := sumTwo ns.above (fun i => (LinkSide.below.entries m.links i i).length) (by
    intro i hi
    obtain ⟨_, c, _, hc, _⟩ := (above i).mp hi
    obtain ⟨v, hv, _, _, h, _, _, _⟩ := valid i ⟨c,hc⟩
    simpa [LinkSide.entries, hv] using h)
  omega

/-- Upper charges for data-dependent work in the in-place word/field RAM.
Slot access includes amortized constant-time pushes. One geometry call is a
fixed-arity equality of wall/support records or a sharesWallAbove test. -/
structure UpdateCharge where
  slotReads : Nat
  slotWrites : Nat
  geometryCalls : Nat
  listVisits : Nat
  deriving Repr

def UpdateCharge.total (w : UpdateCharge) :=
  w.slotReads + w.slotWrites + w.geometryCalls + w.listVisits

/-- Count the loops of the indexed cut. The history and the index table each
recompute the two side partitions. The three pushes per run extend history,
neighbors, and indices. Each repair reads its lower successor array slot once
and its upper slot at most twice, modifies two old rows, then tests candidate
pairs. Each candidate reads two history and up to two neighbor slots.

List visits charge the four coalescing passes, source traversals, run-list
folds, zipped history replacements, snapshot and repair folds, creation and
consumption of the fresh-slot range, old adjacency and successor iterations,
and all transient erase/membership scans. -/
def indexedCutCharge (m : LinkedMap K) (s : Segment K) (rows : List (CellId × Trapezoid K)) :
    UpdateCharge :=
  let n := rows.length
  let runs := (cutRuns s .left rows).length + (cutRuns s .right rows).length
  let repairs := m.cutNeighborRepairCount rows
  let pairs := m.cutNeighborPairTests s rows
  let scans := (repairWithReads (m.history.applyThread s rows) (m.cutLinkSeed s rows)
    (m.cutLinkActions s rows)).2
  { slotReads := n + 2*runs + 5*repairs + 4*pairs
    slotWrites := 2*n + 3*runs + 2*repairs + 2*pairs
    geometryCalls := 12*(n-1) + pairs
    listVisits := 8*n + sourceListVisits s rows + 6*runs + 3*repairs + pairs + scans }

theorem Threaded.indexedCutCharge_le [IsStrictOrderedRing K] {m : LinkedMap K}
    {edges : List (Segment K)} {s : Segment K} {rows : List (CellId × Trapezoid K)}
    (threaded : m.Threaded edges s rows) (aligned : m.links.size = m.history.nodes.size) :
    (indexedCutCharge m s rows).total ≤ 412 * rows.length := by
  have lv := fun row hr => threaded.live row hr
  have r := cutNeighborRepairCount_le threaded.prepared.neighbors lv
  have p := cutNeighborPairTests_le s threaded.prepared.neighbors lv
  have a := (threaded.repairWithReads_spec aligned).2
  have l := cutRuns_length_le s .left rows
  have h := cutRuns_length_le s .right rows
  simp only [UpdateCharge.total, indexedCutCharge, sourceListVisits_eq]
  omega

/-- Expand geometry into individual field operations and coordinate comparisons.
Both the history and the tag loops execute the measured left and right passes.
The per-pair allowance is the verified maximum for wallTestWithCost. -/
def indexedCutFieldCharge (m : LinkedMap K) (s : Segment K) (rows : List (CellId × Trapezoid K)) :=
  let w := indexedCutCharge m s rows
  w.slotReads + w.slotWrites + w.listVisits +
    2*((cutRunsMeasured s .left rows).2 + (cutRunsMeasured s .right rows).2) +
    29*m.cutNeighborPairTests s rows

theorem Threaded.indexedCutFieldCharge_le [IsStrictOrderedRing K] {m : LinkedMap K}
    {edges : List (Segment K)} {s : Segment K} {rows : List (CellId × Trapezoid K)}
    (threaded : m.Threaded edges s rows) (aligned : m.links.size = m.history.nodes.size) :
    indexedCutFieldCharge m s rows ≤ 900 * rows.length := by
  have lv := fun row hr => threaded.live row hr
  have r := cutNeighborRepairCount_le threaded.prepared.neighbors lv
  have p := cutNeighborPairTests_le s threaded.prepared.neighbors lv
  have a := (threaded.repairWithReads_spec aligned).2
  have l := cutRuns_length_le s .left rows
  have h := cutRuns_length_le s .right rows
  have gl := (cutRunsMeasured_spec s .left rows).2
  have gr := (cutRunsMeasured_spec s .right rows).2
  simp only [indexedCutFieldCharge, indexedCutCharge, sourceListVisits_eq]
  omega

/-- An indexed endpoint split reads the old tag, sink and links; modifies one
reciprocal slot per neighbor; replaces two old slots and pushes six children
across the three arrays. The inner redirects use maps of length-preserving ID
replacements. Directional location is measured separately. -/
def indexedWallCharge (m : LinkedMap K) (id : CellId) : UpdateCharge :=
  let old := m.links[id]?.getD {}
  let degree := old.below.length + old.above.length
  { slotReads := 3+degree, slotWrites := 8+degree, geometryCalls := 0,
    listVisits := degree + m.wallRedirectVisits id }

theorem indexedWallCharge_le {m : LinkedMap K} (valid : m.NeighborsCorrect)
    {id : CellId} (live : ∃ c, m.history.cell? id = some c) :
    (indexedWallCharge m id).total ≤ 31 := by
  have r := wallRedirectVisits_le valid live
  obtain ⟨ns, stored, _, _, lb, la, _, _⟩ := valid id live
  simp only [indexedWallCharge, UpdateCharge.total, stored, Option.getD_some]
  omega

end LinkedMap
end Seidel
