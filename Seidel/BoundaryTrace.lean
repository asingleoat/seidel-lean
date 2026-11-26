import Seidel.CachedInsertion
import Seidel.PhaseAnchors
import Seidel.PhaseCrossings
import Mathlib.Data.List.ChainOfFn
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Seidel.Polygon

open LinkedMap (SweepDir)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {P : Polygon K}

/-- Select the direction that follows the polygon's boundary order. -/
def sweepDir (P : Polygon K) (i : P.Index) : SweepDir :=
  if (P.vertex i).y < (P.vertex (P.next i)).y then .up else .down

omit [Field K] [IsStrictOrderedRing K] in
theorem sweepDir_endpoints (P : Polygon K) (i : P.Index) :
    (P.sweepDir i).start (P.edge i) = P.vertex i ∧
    (P.sweepDir i).finish (P.edge i) = P.vertex (P.next i) := by
  by_cases h : (P.vertex i).y < (P.vertex (P.next i)).y <;>
    simp [sweepDir, edge, Segment.between, SweepDir.start, SweepDir.finish, h]

/-- Enumerate every edge once, beginning at `first` and following boundary order. -/
def boundaryOrder (P : Polygon K) (first : P.Index) : List P.Index :=
  List.ofFn (finCycle first)

omit [Field K] [IsStrictOrderedRing K] in
theorem boundaryOrder_mem (P : Polygon K) (first i : P.Index) : i ∈ P.boundaryOrder first :=
  List.mem_ofFn.mpr ⟨(finCycle first).symm i, (finCycle first).apply_symm_apply i⟩

omit [Field K] [IsStrictOrderedRing K] in
theorem boundaryOrder_nodup (P : Polygon K) (first : P.Index) : (P.boundaryOrder first).Nodup :=
  List.nodup_ofFn_ofInjective (finCycle first).injective

omit [Field K] [IsStrictOrderedRing K] in
@[simp] theorem boundaryOrder_length (P : Polygon K) (first : P.Index) :
    (P.boundaryOrder first).length = P.vertices.size := by simp [boundaryOrder]

omit [Field K] [IsStrictOrderedRing K] in
theorem boundaryOrder_head (P : Polygon K) (first : P.Index) : (P.boundaryOrder first).head? = some first := by
  unfold boundaryOrder
  have notNil : List.ofFn (finCycle first) ≠ [] := List.ne_nil_of_mem (P.boundaryOrder_mem first first)
  rw [List.head?_eq_some_head notNil, List.head_ofFn]
  have := first.neZero
  have zero (h : 0 < P.vertices.size) : (⟨0, h⟩ : P.Index) = 0 := Fin.ext (by simp)
  simp [zero]

omit [Field K] [IsStrictOrderedRing K] in
theorem boundaryOrder_chain (P : Polygon K) (first : P.Index) :
    (P.boundaryOrder first).IsChain (fun i j => P.next i = j) := by
  have := first.neZero
  apply List.isChain_ofFn.mpr
  intro n hn
  have succ (i : P.Index) : P.next i = i + 1 := by
    apply Fin.ext
    have below := i.isLt
    have larger := P.atLeastThree
    unfold next
    rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (show 1 < P.vertices.size by omega)]
    split <;> split <;> simp_all <;> omega
  rw [succ]
  simp only [finCycle_apply]
  rw [add_right_comm]
  congr 1
  exact Fin.ext (Fin.val_add_one_of_lt' (i := (⟨n, Nat.lt_of_succ_lt hn⟩ : P.Index)) hn)

namespace IndexedMap

/-- The saved directional cells in the order expected by `insertFrom`. -/
structure EdgeHints where
  upper : CellId
  lower : CellId

def EdgeHints.Valid (m : P.IndexedMap) (i : P.Index) (h : EdgeHints) : Prop :=
  let s := P.edge i
  m.DirectionalHint s.upper (SweepDir.down.vector s) h.upper ∧
  m.DirectionalHint s.lower (SweepDir.up.vector s) h.lower

/-- At the time of caching, both hints are the current root-query results. -/
def EdgeHints.Located (m : P.IndexedMap) (i : P.Index) (h : EdgeHints) : Prop :=
  let s := P.edge i
  m.map.history.locateAlongFrom 0 s.upper (SweepDir.down.vector s) = some h.upper ∧
  m.map.history.locateAlongFrom 0 s.lower (SweepDir.up.vector s) = some h.lower

omit [IsStrictOrderedRing K] in
theorem EdgeHints.Located.valid {m : P.IndexedMap} {i : P.Index} {h : EdgeHints} (located : h.Located m i) :
    h.Valid m i := ⟨DirectionalHint.now located.1, DirectionalHint.now located.2⟩

private def EdgeHints.ofTrace (dir : SweepDir) (start dest : CellId) : EdgeHints :=
  match dir with
  | .up => ⟨dest, start⟩
  | .down => ⟨start, dest⟩

omit [IsStrictOrderedRing K] in
private theorem EdgeHints.ofTrace_located (m : P.IndexedMap) (i : P.Index) (dir : SweepDir) {start dest : CellId}
    (near : m.map.history.locateAlongFrom 0 (dir.start (P.edge i)) (dir.vector (P.edge i)) = some start)
    (far : m.map.history.locateAlongFrom 0 (dir.finish (P.edge i)) (dir.reverse.vector (P.edge i)) = some dest) :
    (EdgeHints.ofTrace dir start dest).Located m i := by
  cases dir with
  | up => exact ⟨far, near⟩
  | down => exact ⟨near, far⟩

/-- The chosen cell IDs, indexed by edge, and the exact number of trace rows. -/
structure PhaseTrace where
  hints : Array (Option EdgeHints)
  rows : Nat

def PhaseTrace.at (trace : PhaseTrace) (i : P.Index) : Option EdgeHints :=
  trace.hints[i.val]?.getD none

private def PhaseTrace.record (tail : PhaseTrace) (i : P.Index) (hint : EdgeHints) (rows : Nat) : PhaseTrace :=
  ⟨tail.hints.setIfInBounds i.val (some hint), rows + tail.rows⟩

omit [Field K] [IsStrictOrderedRing K] in
private theorem PhaseTrace.record_at (tail : PhaseTrace) (size : tail.hints.size = P.vertices.size)
    (i j : P.Index) (hint : EdgeHints) (rows : Nat) :
    (tail.record i hint rows).at j = if i = j then some hint else tail.at j := by
  by_cases same : i = j
  · subst j
    have within : i.val < tail.hints.size := by rw [size]; exact i.isLt
    simp [PhaseTrace.at, PhaseTrace.record, Array.getElem?_setIfInBounds_self_of_lt within]
  · have ne : i.val ≠ j.val := fun e => same (Fin.ext e)
    simp [PhaseTrace.at, PhaseTrace.record, Array.getElem?_setIfInBounds_ne ne, same]

private def marked (flags : Array Bool) (i : P.Index) : Bool := flags[i.val]?.getD false

private def markInserted (old : List P.Index) : Array Bool :=
  old.foldl (fun flags i => flags.setIfInBounds i.val true) (Array.replicate P.vertices.size false)

omit [Field K] [IsStrictOrderedRing K] in
private theorem markInserted_spec (old : List P.Index) (i : P.Index) : marked (markInserted old) i = true ↔ i ∈ old := by
  have each (ids : List P.Index) (a : Array Bool) (h : a.size = P.vertices.size) :
      marked (ids.foldl (fun f j => f.setIfInBounds j.val true) a) i = true ↔ marked a i = true ∨ i ∈ ids := by
    induction ids generalizing a with
    | nil => simp
    | cons j tail ih =>
      rw [List.foldl_cons, ih _ (by simpa using h)]
      have within : j.val < a.size := by rw [h]; exact j.isLt
      by_cases same : i = j
      · subst j
        simp [marked, Array.getElem?_setIfInBounds_self_of_lt within]
      · have ne : j.val ≠ i.val := fun e => same (Fin.ext e.symm)
        simp [marked, Array.getElem?_setIfInBounds_ne ne, same]
  simpa [markInserted, marked] using each old (Array.replicate P.vertices.size false) (by simp)

private def scanBoundary (m : P.IndexedMap) (flags : Array Bool) (buckets : Array (List CellId)) :
    List P.Index → Option CellId → Option PhaseTrace
  | [], _ => some ⟨Array.replicate P.vertices.size none, 0⟩
  | i :: rest, carry => do
    if marked flags i then
      m.scanBoundary flags buckets rest none
    else
      let dir := P.sweepDir i
      let s := P.edge i
      let start ← (m.findAnchor buckets i (dir.vector s)).orElse (fun _ => carry)
      let (dest, rows) ← dir.readOnlyThread m.map s start
      let tail ← m.scanBoundary flags buckets rest (some dest)
      return tail.record i (EdgeHints.ofTrace dir start dest) rows

/-- Make endpoint hints from the fixed map of a nonempty phase prefix.
The first edge is an inserted edge, so the cyclic scan can start with no hint. -/
def tracePhase (m : P.IndexedMap) (old : List P.Index) : Option PhaseTrace := do
  let first ← old.head?
  m.scanBoundary (markInserted old) m.wallBuckets (P.boundaryOrder first) none

omit [Field K] [IsStrictOrderedRing K] in
private theorem polygon_edge_mem (i : P.Index) : P.edge i ∈ P.edges := List.mem_ofFn.mpr ⟨i, rfl⟩

omit [Field K] [IsStrictOrderedRing K] in
private theorem phase_vertex {old : List P.Index} {i : P.Index} (inserted : i ∈ old) :
    IsVertex (old.map P.edge) (P.vertex i) ∧ IsVertex (old.map P.edge) (P.vertex (P.next i)) := by
  have mem : P.edge i ∈ old.map P.edge := List.mem_map.mpr ⟨i, inserted, rfl⟩
  exact ⟨⟨P.edge i, mem, (P.edge_endpoints i _).mpr (Or.inl rfl)⟩,
    ⟨P.edge i, mem, (P.edge_endpoints i _).mpr (Or.inr rfl)⟩⟩

omit [Field K] [IsStrictOrderedRing K] in
private theorem phase_subset (old : List P.Index) : ∀ s ∈ old.map P.edge, s ∈ P.edges := by
  rintro s hs
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
  exact polygon_edge_mem i

omit [IsStrictOrderedRing K] in
private theorem phase_edge_disjoint (simple : P.Simple) {old : List P.Index} {i : P.Index} (missing : i ∉ old) :
    ∀ t ∈ old.map P.edge, (P.edge i).NonCrossing t := by
  rintro t ht
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
  exact simple i j (fun eq => missing (eq ▸ hj))

private theorem phase_source_off (simple : P.Simple) (old : List P.Index) (i : P.Index)
    (free : ¬ IsVertex (old.map P.edge) (P.vertex i)) : ¬ OnMapBoundary (old.map P.edge) (P.vertex i) := by
  have included : ∀ s ∈ P.edge i :: old.map P.edge, s ∈ P.edges := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | mem
    · exact polygon_edge_mem i
    · exact phase_subset old s mem
  exact fresh_endpoint_offBoundary ((P.noncrossing_edges simple).mono included)
    (P.distinct_edge_heights.mono included) ((P.edge_endpoints i _).mpr (Or.inl rfl)) free

omit [IsStrictOrderedRing K] in
private theorem bucket_empty_of_free {m : P.IndexedMap} (verified : m.Verified)
    {edges : List (Segment K)} (good : m.map.CorrectPrefix edges) {v : P.Index}
    (free : ¬ IsVertex edges (P.vertex v)) : bucket m.wallBuckets v = [] := by
  cases h : bucket m.wallBuckets v with
  | nil => rfl
  | cons id rest =>
    have mem : id ∈ bucket m.wallBuckets v := by simp [h]
    obtain ⟨c, live, wall⟩ := (mem_wallBuckets verified v id).mp mem
    exact False.elim (free (by simpa using (good.bounds live).wall _ wall))

private def BoundarySeed (m : P.IndexedMap) (old todo : List P.Index) (carry : Option CellId) : Prop :=
  ∀ i, todo.head? = some i → ¬ IsVertex (old.map P.edge) (P.vertex i) →
    ∃ id d, carry = some id ∧ d.y ≠ 0 ∧ m.map.history.locateAlongFrom 0 (P.vertex i) d = some id

private theorem boundary_seed_resolves {m : P.IndexedMap} (verified : m.Verified) (simple : P.Simple)
    {old : List P.Index} (good : m.map.CorrectPrefix (old.map P.edge)) (i : P.Index) (missing : i ∉ old)
    {carry : Option CellId} {todo : List P.Index} (seed : m.BoundarySeed old (i :: todo) carry) :
    let dir := P.sweepDir i
    let s := P.edge i
    ∃ id, (m.findAnchor m.wallBuckets i (dir.vector s)).orElse (fun _ => carry) = some id ∧
      m.map.history.locateAlongFrom 0 (dir.start s) (dir.vector s) = some id := by
  let dir := P.sweepDir i
  let s := P.edge i
  change ∃ id, (m.findAnchor m.wallBuckets i (dir.vector s)).orElse (fun _ => carry) = some id ∧
      m.map.history.locateAlongFrom 0 (dir.start s) (dir.vector s) = some id
  have source : dir.start s = P.vertex i := (P.sweepDir_endpoints i).1
  by_cases known : IsVertex (old.map P.edge) (P.vertex i)
  · obtain ⟨r, hr, off⟩ := dir.start_ray_off_boundary (phase_edge_disjoint simple missing)
    change ∀ ε, 0 < ε → ε < r → ¬ OnMapBoundary (old.map P.edge) ((dir.start s).advance (dir.vector s) ε) at off
    obtain ⟨id, found, root⟩ := findAnchor_correct verified good
      ((P.noncrossing_edges simple).mono (phase_subset old)) (P.distinct_edge_heights.mono (phase_subset old))
      i known (dir.nonhorizontal s) hr (by simpa only [source] using off)
    exact ⟨id, by rw [found]; rfl, by simpa only [source] using root⟩
  · obtain ⟨id, d, carried, dy, root⟩ := seed i rfl known
    have noAnchor : m.findAnchor m.wallBuckets i (dir.vector s) = none := by
      simp [findAnchor, bucket_empty_of_free verified good known]
    have same := SweepDir.change_direction_at_free_vertex good (phase_source_off simple old i known)
      dy (dir.nonhorizontal s)
    exact ⟨id, by rw [noAnchor]; exact carried, by rw [source, ← same]; exact root⟩

omit [IsStrictOrderedRing K] in
private theorem boundary_seed_skipped {m : P.IndexedMap} {old rest : List P.Index} {i : P.Index}
    (inserted : i ∈ old) (chain : (i :: rest).IsChain (fun a b => P.next a = b)) :
    m.BoundarySeed old rest none := by
  intro j first free
  have follows : P.next i = j := (List.isChain_cons.mp chain).1 j (by simp [first])
  exact False.elim (free (follows ▸ (phase_vertex inserted).2))

private theorem boundary_seed_traced {m : P.IndexedMap} {old rest : List P.Index} {i : P.Index}
    (chain : (i :: rest).IsChain (fun a b => P.next a = b)) {dest : CellId}
    (far : m.map.history.locateAlongFrom 0 ((P.sweepDir i).finish (P.edge i))
      ((P.sweepDir i).reverse.vector (P.edge i)) = some dest) :
    m.BoundarySeed old rest (some dest) := by
  intro j first _
  have follows : P.next i = j := (List.isChain_cons.mp chain).1 j (by simp [first])
  exact ⟨dest, (P.sweepDir i).reverse.vector (P.edge i), rfl, (P.sweepDir i).reverse.nonhorizontal (P.edge i),
    by simpa only [(P.sweepDir_endpoints i).2, follows] using far⟩

private def phaseRowBound (old : List P.Index) (walls : P.Index → Finset (Point K)) (i : P.Index) :=
  if i ∈ old then 0 else (walls i).card + 1

private def PhaseTrace.Spec (result : PhaseTrace) (m : P.IndexedMap) (old todo : List P.Index) : Prop :=
  result.hints.size = P.vertices.size ∧
    ∀ i : P.Index, if i ∈ todo ∧ i ∉ old then ∃ h, result.at i = some h ∧ h.Located m i else result.at i = none

private theorem scanBoundary_correct {m : P.IndexedMap} (verified : m.Verified) (simple : P.Simple)
    {old : List P.Index} (good : m.map.CorrectPrefix (old.map P.edge))
    (walls : P.Index → Finset (Point K))
    (cover : ∀ i ∉ old, ∀ p, CrossesExtension (old.map P.edge) (P.edge i) p → p ∈ walls i)
    (todo : List P.Index) (distinct : todo.Nodup) (chain : todo.IsChain (fun i j => P.next i = j))
    (carry : Option CellId) (seed : m.BoundarySeed old todo carry) :
    ∃ result, m.scanBoundary (markInserted old) m.wallBuckets todo carry = some result ∧
      result.Spec m old todo ∧ result.rows ≤ (todo.map (phaseRowBound old walls)).sum := by
  induction todo generalizing carry with
  | nil => exact ⟨⟨Array.replicate P.vertices.size none, 0⟩, rfl, by simp [PhaseTrace.Spec, PhaseTrace.at], le_rfl⟩
  | cons i rest ih =>
    obtain ⟨noRepeat, distinctTail⟩ := List.nodup_cons.mp distinct
    have following := (List.isChain_cons.mp chain).2
    by_cases present : i ∈ old
    · have flagged := (markInserted_spec old i).mpr present
      obtain ⟨tail, ran, spec, count⟩ := ih distinctTail following none (boundary_seed_skipped present chain)
      refine ⟨tail, by simp [scanBoundary, flagged, ran], ⟨spec.1, ?_⟩, by simpa [phaseRowBound, present] using count⟩
      intro j
      by_cases same : j = i
      · subst j
        simpa [noRepeat, present] using spec.2 i
      · simpa [List.mem_cons, same] using spec.2 j
    · have flagged : marked (markInserted old) i = false := by
        apply Bool.eq_false_of_not_eq_true
        exact fun h => present ((markInserted_spec old i).mp h)
      let dir := P.sweepDir i
      let s := P.edge i
      obtain ⟨start, seeded, near⟩ := boundary_seed_resolves verified simple good i present seed
      obtain ⟨dest, rows, threaded, far, _, rowBound⟩ := dir.readOnlyThread_correct good
        (phase_edge_disjoint simple present) (P.distinct_edge_heights.mono (phase_subset old)) near (walls i)
        (cover i present)
      obtain ⟨tail, ran, spec, count⟩ := ih distinctTail following (some dest) (boundary_seed_traced chain far)
      let hint := EdgeHints.ofTrace dir start dest
      have filled : m.scanBoundary (markInserted old) m.wallBuckets (i :: rest) carry =
          some (tail.record i hint rows) := by
        dsimp only [dir] at threaded
        simp only [scanBoundary, flagged, Bool.false_eq_true, ↓reduceIte, seeded, bind, Option.bind,
          threaded, ran, hint, dir, Option.pure_def]
      refine ⟨tail.record i hint rows, filled, ⟨by simpa [PhaseTrace.record] using spec.1, ?_⟩, ?_⟩
      · intro j
        rw [tail.record_at spec.1]
        by_cases same : i = j
        · subst j
          simp [present, EdgeHints.ofTrace_located m i dir near far, hint]
        · simpa [Ne.symm same, same] using spec.2 j
      · simpa [PhaseTrace.record, phaseRowBound, present] using Nat.add_le_add rowBound count

/-- The complete cyclic pass records both correct directional cells for
every missing edge. Inserted edges have no cache entry. The total read-only
thread work is bounded by one per missing edge plus their crossed walls. -/
theorem tracePhase_correct {m : P.IndexedMap} (verified : m.Verified) (simple : P.Simple)
    {old : List P.Index} (good : m.map.CorrectPrefix (old.map P.edge)) (nonempty : old ≠ [])
    (walls : P.Index → Finset (Point K))
    (cover : ∀ i ∉ old, ∀ p, CrossesExtension (old.map P.edge) (P.edge i) p → p ∈ walls i) :
    ∃ result, m.tracePhase old = some result ∧ result.hints.size = P.vertices.size ∧
      (∀ i : P.Index, if i ∈ old then result.at i = none else ∃ h, result.at i = some h ∧ h.Located m i) ∧
      result.rows ≤ ∑ i : P.Index, (if i ∈ old then 0 else (walls i).card + 1) := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  let todo := P.boundaryOrder first
  have seed : m.BoundarySeed (first :: rest) todo none := by
    intro i head free
    rw [P.boundaryOrder_head first] at head
    have same := Option.some.inj head
    subst i
    exact False.elim (free (phase_vertex (List.mem_cons_self (a := first))).1)
  obtain ⟨result, ran, spec, bound⟩ := scanBoundary_correct verified simple good walls cover todo
    (P.boundaryOrder_nodup first) (P.boundaryOrder_chain first) none seed
  refine ⟨result, by simpa [tracePhase, todo, Option.bind] using ran, spec.1, ?_, ?_⟩
  · intro i
    have entry := spec.2 i
    by_cases present : i ∈ first :: rest
    · simpa [present] using entry
    · simpa [present, show i ∈ todo from P.boundaryOrder_mem first i] using entry
  · have asSet : todo.toFinset = Finset.univ := by
      ext i
      simp [todo, P.boundaryOrder_mem]
    have asSum := List.sum_toFinset (f := phaseRowBound (first :: rest) walls) (P.boundaryOrder_nodup first)
    rw [show (P.boundaryOrder first) = todo from rfl, asSet] at asSum
    rw [← asSum] at bound
    exact bound

private def emptyPhaseTrace (P : Polygon K) : PhaseTrace :=
  ⟨Array.replicate P.vertices.size (some ⟨0, 0⟩), 0⟩

/-- Cache construction in the initial phase takes one array initialization;
all directions from all endpoints start in the only cell. Later phases
use the cyclic boundary pass over the fixed prefix. -/
def cachePhase (m : P.IndexedMap) (old : List P.Index) : Option PhaseTrace :=
  if old.isEmpty then some (emptyPhaseTrace P) else m.tracePhase old

/-- A noninitial cache has the precise crossing-origin count used in the
uniform subset bound. The initial cache performs no thread rows. -/
theorem cachePhase_correct {m : P.IndexedMap} (verified : m.Verified) (simple : P.Simple)
    {old : List P.Index} (good : m.map.CorrectPrefix (old.map P.edge)) (initial : old = [] → m = empty P) :
    ∃ result, m.cachePhase old = some result ∧ result.hints.size = P.vertices.size ∧
      (∀ i ∉ old, ∃ h, result.at i = some h ∧ h.Located m i) ∧
      (old = [] → result.rows = 0) ∧
      result.rows ≤ ∑ i : P.Index, (if i ∈ old then 0 else
        (deletionCrossings (insert (P.edge i) (old.map P.edge).toFinset) (P.edge i)).card + 1) := by
  classical
  cases old with
  | nil =>
    have eq := initial rfl
    subst m
    refine ⟨emptyPhaseTrace P, rfl, by simp [emptyPhaseTrace], ?_, (fun _ => rfl), Nat.zero_le _⟩
    intro i _
    refine ⟨⟨0, 0⟩, by simp [PhaseTrace.at, emptyPhaseTrace, i.isLt], ?_⟩
    exact ⟨rfl, rfl⟩
  | cons first rest =>
    let old := first :: rest
    let edges := (old.map P.edge).toFinset
    let walls (i : P.Index) := deletionCrossings (insert (P.edge i) edges) (P.edge i)
    have cover (i : P.Index) (missing : i ∉ old) (p : Point K)
        (crosses : CrossesExtension (old.map P.edge) (P.edge i) p) : p ∈ walls i := by
      have new : P.edge i ∉ edges := by
        intro mem
        obtain ⟨j, hj, same⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
        exact missing (P.edge_injective same ▸ hj)
      apply (mem_deletionCrossings_insert new p).mpr
      have mem (s : Segment K) : s ∈ edges.toList ↔ s ∈ old.map P.edge := by simp [edges]
      simpa only [CrossesExtension, IsVertex, mem, onExtension_congr mem] using crosses
    obtain ⟨result, done, size, hints, bound⟩ := tracePhase_correct verified simple good (by simp) walls cover
    exact ⟨result, by simpa [cachePhase] using done, size, fun i absent => by simpa [absent] using hints i,
      by simp, bound⟩

end IndexedMap
end Seidel.Polygon
