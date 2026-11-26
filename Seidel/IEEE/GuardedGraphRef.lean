import Seidel.CachedInsertion
import Seidel.IEEE.GuardedGraph
import Seidel.IEEE.GuardedInsertRef

namespace Seidel.IEEE.Binary64.GuardedMap

open private path_nodup locate_endpoints from Seidel.IEEE.GuardedInsertRef

/-- Proof-side interpretation of a numeric support ID. All support IDs stored
in a live cell are in bounds by the indexed-map invariant. -/
noncomputable def familyEdge (p : Polygon ℝ) [g : p.EdgeFamily] (i : Nat) : Segment ℝ :=
  g.edge (if h : i < p.vertices.size then ⟨i, h⟩ else ⟨0, Nat.zero_lt_of_lt p.atLeastThree⟩)

@[simp] theorem familyEdge_index {p : Polygon ℝ} [g : p.EdgeFamily] (i : p.Index) :
    familyEdge p i.val = g.edge i := by simp [familyEdge]

theorem geometry_family_tags {p : Polygon ℝ} [g : p.EdgeFamily] (t : p.CellIndices) :
    geometry (vertex p) (familyEdge p) (tags t) = t.geometryWith g.edge := by
  simp [geometry, tags, Polygon.CellIndices.geometryWith, Option.map_map, Function.comp_def]

def familyWords {p : Polygon ℝ} [g : p.EdgeFamily] (i : p.Index) : Edge :=
  ((g.endpointIds i).1.val, (g.endpointIds i).2.val)

/-- Indexed preparation of the edge table succeeded for this edge family. -/
structure FamilyIds (p : Polygon ℝ) [p.EdgeFamily] (edges : Array Edge) : Prop where
  size : edges.size = p.vertices.size
  read : ∀ i : p.Index, edges[i.val]? = some (familyWords (p := p) i)

theorem FamilyIds.geometry {p : Polygon ℝ} [g : p.EdgeFamily] {edges : Array Edge}
    (ids : FamilyIds p edges) : EdgeGeometry edges (vertex p) (familyEdge p) := by
  intro i ends read
  let k : p.Index := ⟨i, ids.size ▸ (Array.getElem?_eq_some_iff.mp read).1⟩
  have eq : ends = familyWords (p := p) k := Option.some.inj (read.symm.trans (ids.read k))
  rw [eq]
  change (familyEdge p k.val).lower = vertex p (g.endpointIds k).1.val ∧
    (familyEdge p k.val).upper = vertex p (g.endpointIds k).2.val
  simp only [familyEdge_index, vertex_index]
  exact ⟨(g.endpointIds_geometry k).1.symm, (g.endpointIds_geometry k).2.symm⟩

private theorem openWall_map {p : Polygon ℝ} {ref next : p.IndexedMap}
    {v : p.Index} {id} (ran : ref.openWall id v = some next) :
    ref.map.openWall id (p.vertex v) = some next.map := by
  obtain ⟨t, _, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨m, hm, finish⟩ := Option.bind_eq_some_iff.mp rest
  cases finish
  exact hm

variable {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)
section Insertion

variable [g : ready.polygon.EdgeFamily]

private theorem upperWith {m n : GuardedMap} {ref : ready.polygon.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    (i : ready.polygon.Index) (hint : Nat) (fresh : Bool)
    (ran : m.prepareUpper s.points (familyWords (p := ready.polygon) i) hint fresh = some n) :
    ∃ r : ready.polygon.IndexedMap, ref.map.prepareUpper (g.edge i) hint fresh = some r.map ∧
      Represents n r ∧ r.VerifiedWith g.edge ∧ r.map.links.size = r.map.history.nodes.size := by
  cases fresh
  · cases ran
    exact ⟨_, rfl, rep, verified, aligned⟩
  · have direction := g.endpointIds_geometry i
    simp only [prepareUpper, ite_true, familyWords] at ran
    obtain ⟨id, locate, opened⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨r, wall, rep', checked, aligned'⟩ := openWall_refinesWith rep verified aligned opened
    have found := locate_endpoints ready rep locate
    rw [direction.1, direction.2] at found
    have action := openWall_map wall
    rw [direction.2] at action
    exact ⟨r, by simpa [LinkedMap.prepareUpper, Segment.direction, neg_sub, found, Option.bind]
      using action, rep', checked, aligned'⟩

private theorem lowerWith {m n : GuardedMap} {ref : ready.polygon.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    (i : ready.polygon.Index) (hint : Nat) (fresh : Bool) {entry : Nat}
    (ran : m.prepareLower s.points (familyWords (p := ready.polygon) i) hint fresh = some (n, entry)) :
    ∃ r : ready.polygon.IndexedMap, ref.map.prepareLower (g.edge i) hint fresh = some (r.map, entry) ∧
      Represents n r ∧ r.VerifiedWith g.edge ∧ r.map.links.size = r.map.history.nodes.size := by
  have direction := g.endpointIds_geometry i
  simp only [prepareLower, familyWords] at ran
  obtain ⟨id, locate, rest⟩ := Option.bind_eq_some_iff.mp ran
  have found := locate_endpoints ready rep locate
  rw [direction.1, direction.2] at found
  cases fresh
  · cases rest
    exact ⟨_, by simp [LinkedMap.prepareLower, Segment.direction, found, Option.bind],
      rep, verified, aligned⟩
  · simp only [ite_true] at rest
    obtain ⟨opened, wall, next⟩ := Option.bind_eq_some_iff.mp rest
    cases next
    obtain ⟨r, hr, rep', checked, aligned'⟩ := openWall_refinesWith rep verified aligned wall
    have action := openWall_map hr
    rw [direction.1] at action
    exact ⟨r, by simp [LinkedMap.prepareLower, Segment.direction, found, action, rep.size, Option.bind],
      rep', checked, aligned'⟩

/-- A guarded insertion into an arbitrary edge family executes the geometric
insertion from the same history hints and retains the original edge and vertex IDs. -/
theorem insertFrom_family {m out : GuardedMap} {ref : ready.polygon.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    {edges : Array Edge} (ids : FamilyIds ready.polygon edges) (i : ready.polygon.Index)
    (upHint downHint : Nat) (upperNew lowerNew : Bool)
    (ran : m.insertFrom s.points edges s.boxes i.val upHint downHint upperNew lowerNew = some out) :
    ∃ r : ready.polygon.IndexedMap, ref.map.insertFrom (g.edge i) upHint downHint upperNew lowerNew = some r.map ∧
      Represents out r ∧ r.VerifiedWith g.edge ∧ r.map.links.size = r.map.history.nodes.size := by
  simp only [insertFrom, ids.read, bind, Option.bind] at ran
  obtain ⟨up, openedUp, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨prepared, entry⟩, openedLo, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rows, threaded, cutDone⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rUp, hu, upRep, upV, upAligned⟩ :=
    upperWith ready rep verified aligned i upHint upperNew openedUp
  obtain ⟨rPre, hp, preRep, preV, preAligned⟩ :=
    lowerWith ready upRep upV upAligned i downHint lowerNew openedLo
  have ht := thread_refines ids.geometry (boxes_geometry ready) (ready.points ▸ height_geometry ready)
    prepared rPre.map preRep.links (represented_cellsWith preRep preV geometry_family_tags)
    i.val (familyWords (p := ready.polygon) i).2 (ids.geometry (ids.read i)).2
    (represented_top_idWith preRep preV (g.endpointIds i).2)
    prepared.nodes.size entry threaded
  have exactRows : rPre.map.findThreadFrom (g.edge i) entry =
      some (rows.map fun r => (r.1, geometry (vertex ready.polygon) (familyEdge ready.polygon) r.2)) := by
    simpa [LinkedMap.findThreadFrom, preRep.size] using ht
  have path := (LinkedMap.findThreadFrom_spec.mp exactRows).1
  have unique : (rows.map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using path_nodup path
  obtain ⟨newRep, newVerified, newAligned⟩ :=
    cut_refines_rowsWith preRep preV preAligned ids.geometry (boxes_geometry ready) geometry_family_tags
      i rows (thread_rows_live prepared _ _ threaded) unique cutDone
  refine ⟨_, ?_, newRep, newVerified, newAligned⟩
  simp [LinkedMap.insertFrom, hu, hp, exactRows, Option.bind]

/-- Directional certificates computed at an earlier phase remain valid after
the upper endpoint wall is opened. Both searches then agree with the root. -/
private theorem cached_eq_root {p : Polygon ℝ} {ref : p.IndexedMap} {old : List (Segment ℝ)}
    (base : ref.map.CorrectPrefix old) (e : Segment ℝ) (fresh : e ∉ old)
    (nc : NonCrossingPrefix (e :: old)) (heights : DistinctVertexHeights (e :: old))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex old e.upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex old e.lower) {up down : CellId}
    (upperHint : ref.DirectionalHint e.upper ⟨-e.direction.x, -e.direction.y⟩ up)
    (lowerHint : ref.DirectionalHint e.lower e.direction down) :
    ref.map.insertFrom e up down upperNew lowerNew = ref.map.insert e upperNew lowerNew := by
  have disjoint (t : Segment ℝ) (ht : t ∈ old) := nc e (by simp) t (by simp [ht]) (fun eq => fresh (eq.symm ▸ ht))
  obtain ⟨upper, rawUpper, stage⟩ := LinkedMap.prepareUpper_spec base nc heights upperFlag
  have upperEq : ref.map.prepareUpper e up upperNew = some upper := by
    cases upperNew with
    | false => exact rawUpper
    | true =>
      obtain ⟨leaf, root, split⟩ := Option.bind_eq_some_iff.mp rawUpper
      exact Option.bind_eq_some_iff.mpr ⟨leaf, upperHint.resolve base.historyForward root, split⟩
  have preservation := (LinkedMap.prepareUpper_oneLayer base nc heights upperFlag rawUpper).preserves
  let indexedUpper : p.IndexedMap := ⟨upper, ref.indices⟩
  have hint := lowerHint.extend (n := indexedUpper) preservation
  obtain ⟨n, id, _, _, rawLower, _⟩ := LinkedMap.prepareLower_spec stage nc disjoint heights lowerFlag
  have lowerEq : upper.prepareLower e down lowerNew = some (n, id) := by
    cases lowerNew <;> obtain ⟨leaf, root, split⟩ := Option.bind_eq_some_iff.mp rawLower <;>
      exact Option.bind_eq_some_iff.mpr ⟨leaf, hint.resolve stage.historyForward root, split⟩
  simp [LinkedMap.insert, LinkedMap.insertFrom, rawUpper, upperEq, rawLower, lowerEq, Option.bind]

/-- Inserting from certified phase hints preserves the full prefix invariant,
the indexed metadata and all earlier directional certificates. -/
theorem insertFrom_family_cached_correct {m out : GuardedMap} {ref : ready.polygon.IndexedMap}
    {old : List (Segment ℝ)} (base : ref.map.CorrectPrefix old) (rep : Represents m ref)
    (verified : ref.VerifiedWith g.edge) {edges : Array Edge} (ids : FamilyIds ready.polygon edges)
    (i : ready.polygon.Index) (fresh : g.edge i ∉ old) (nc : NonCrossingPrefix (g.edge i :: old))
    (heights : DistinctVertexHeights (g.edge i :: old)) {upperNew lowerNew : Bool}
    (upperFlag : upperNew = true ↔ ¬ IsVertex old (g.edge i).upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex old (g.edge i).lower) {up down : CellId}
    (upperHint : ref.DirectionalHint (g.edge i).upper ⟨-(g.edge i).direction.x, -(g.edge i).direction.y⟩ up)
    (lowerHint : ref.DirectionalHint (g.edge i).lower (g.edge i).direction down)
    (ran : m.insertFrom s.points edges s.boxes i.val up down upperNew lowerNew = some out) :
    ∃ r : ready.polygon.IndexedMap, Represents out r ∧ r.VerifiedWith g.edge ∧
      r.map.CorrectPrefix (g.edge i :: old) ∧
      ref.map.insert (g.edge i) upperNew lowerNew = some r.map ∧
      ∀ {q d id}, ref.DirectionalHint q d id → r.DirectionalHint q d id := by
  obtain ⟨r, act, rep', good', _⟩ := insertFrom_family ready rep verified base.aligned ids i
    up down upperNew lowerNew ran
  rw [cached_eq_root base (g.edge i) fresh nc heights upperFlag lowerFlag upperHint lowerHint] at act
  obtain ⟨n, raw, correct⟩ := LinkedMap.insert_correct base fresh nc heights upperFlag lowerFlag
  have eq := Option.some.inj (raw.symm.trans act)
  exact ⟨r, rep', good', eq ▸ correct, act, fun h => h.extend
    (LinkedMap.insert_preserves_decisions base fresh nc heights upperFlag lowerFlag act)⟩

end Insertion

/-- The global successor table consists of genuine edges, with no edge
traversed in both directions. Multiple disjoint cycles are allowed. -/
structure SuccessorSpec (p : Polygon ℝ) (successor : Array Nat) where
  next : p.Index → p.Index
  read (i : p.Index) : successor[i.val]? = some (next i).val
  next_ne (i : p.Index) : next i ≠ i
  next_next_ne (i : p.Index) : next (next i) ≠ i

namespace SuccessorSpec

variable {p : Polygon ℝ} {successor : Array Nat} (t : SuccessorSpec p successor)

noncomputable def segment (i : p.Index) : Segment ℝ :=
  Segment.between (p.vertex i) (p.vertex (t.next i))
    (fun eq => t.next_ne i (p.heights eq).symm)

theorem segment_endpoints (i : p.Index) (q : Point ℝ) :
    (q = (t.segment i).lower ∨ q = (t.segment i).upper) ↔ q = p.vertex i ∨ q = p.vertex (t.next i) :=
  Segment.between_endpoints _ _ _ q

theorem segment_injective : Function.Injective t.segment := by
  intro i j equal
  have member (k : p.Index) (h : k = i ∨ k = t.next i) : k = j ∨ k = t.next j := by
    have onI := (t.segment_endpoints i (p.vertex k)).mpr (h.imp (congrArg p.vertex) (congrArg p.vertex))
    rw [equal] at onI
    exact ((t.segment_endpoints j (p.vertex k)).mp onI).imp
      (fun e => p.heights (congrArg Point.y e)) (fun e => p.heights (congrArg Point.y e))
  rcases member i (Or.inl rfl) with same | swapped
  · exact same
  · rcases member (t.next i) (Or.inr rfl) with other | other
    · exact (t.next_next_ne j (swapped ▸ other)).elim
    · exact (t.next_ne i (other.trans swapped.symm)).elim

@[instance_reducible] noncomputable def family : p.EdgeFamily where
  edge := t.segment
  endpointIds i := if (p.vertex i).y < (p.vertex (t.next i)).y then (i, t.next i) else (t.next i, i)
  endpointIds_geometry i := by unfold segment Segment.between; split_ifs <;> exact ⟨rfl, rfl⟩
  edge_injective := t.segment_injective

@[simp] theorem family_edge : t.family.edge = t.segment := rfl

@[simp] theorem family_ends (i : p.Index) : t.family.endpointIds i =
    (if (p.vertex i).y < (p.vertex (t.next i)).y then (i, t.next i) else (t.next i, i)) := rfl

end SuccessorSpec

open private mapM_reads from Seidel.IEEE.GuardedEdgeRef

private theorem graphEdge_refines {successor} (t : SuccessorSpec ready.polygon successor)
    (i : ready.polygon.Index) {ends : Edge}
    (ran : graphEdge s.points successor i.val = some ends) :
    ends = @familyWords ready.polygon t.family i := by
  have diff : i.val ≠ (t.next i).val := fun h => t.next_ne i (Fin.ext h.symm)
  simp only [graphEdge, t.read, bind, Option.bind, diff, ite_false] at ran
  obtain ⟨up, hu, ran⟩ := Option.bind_eq_some_iff.mp ran
  rw [ready.points] at hu
  have ord := height_geometry ready hu
  rw [vertex_index, vertex_index] at ord
  cases up
  · have no := mt ord.mpr Bool.false_ne_true
    simpa [familyWords, no] using (Option.some.inj ran).symm
  · simpa [familyWords, ord.mp rfl] using (Option.some.inj ran).symm

theorem graphEdges_refines {successor} (t : SuccessorSpec ready.polygon successor)
    {edges : Array Edge} (ran : graphEdges s.points successor = some edges) :
    @FamilyIds ready.polygon t.family edges := by
  let : ready.polygon.EdgeFamily := t.family
  unfold graphEdges at ran
  split at ran
  · contradiction
  · obtain ⟨es, before, endEq⟩ := Option.bind_eq_some_iff.mp ran
    cases endEq
    have rows := mapM_reads before
    have size : es.toArray.size = ready.polygon.vertices.size := by
      simpa [ready.points] using rows.length_eq.symm
    refine ⟨size, fun i => ?_⟩
    have hi : i.val < s.points.size := by simpa [ready.points] using i.isLt
    have he : i.val < es.toArray.size := size.symm ▸ i.isLt
    rw [Array.getElem?_eq_getElem he]
    apply congrArg some
    apply graphEdge_refines ready t
    simpa using rows.get (i := i.val) (by simpa using hi) (by simpa using he)

private def Seen {p : Polygon ℝ} (bits : Array Bool) (old : List (Segment ℝ)) : Prop :=
  bits.size = p.vertices.size ∧
    ∀ i : p.Index, bits[i.val]?.getD false = true ↔ IsVertex old (p.vertex i)

private theorem seen_mark {p : Polygon ℝ} [g : p.EdgeFamily] {bits : Array Bool}
    {old : List (Segment ℝ)} (before : Seen (p := p) bits old) (i : p.Index) :
    Seen (p := p)
      ((bits.setIfInBounds (g.endpointIds i).1.val true).setIfInBounds (g.endpointIds i).2.val true)
      (g.edge i :: old) := by
  refine ⟨by simp [before.1], fun j => ?_⟩
  have inj : Function.Injective p.vertex := fun _ _ h => p.heights (congrArg Point.y h)
  have fit (k : p.Index) : k.val < bits.size := before.1.symm ▸ k.isLt
  rw [isVertex_cons, ← (g.endpointIds_geometry i).1, ← (g.endpointIds_geometry i).2,
    inj.eq_iff, inj.eq_iff, ← before.2 j]
  by_cases lo : (g.endpointIds i).1 = j <;> by_cases hi : (g.endpointIds i).2 = j <;>
    simp_all [Fin.val_inj]
  tauto

private theorem family_heights {p : Polygon ℝ} [g : p.EdgeFamily] (xs : List p.Index) :
    DistinctVertexHeights (xs.map g.edge) := by
  have resolve {q : Point ℝ} (hq : IsVertex (xs.map g.edge) q) : ∃ i, q = p.vertex i := by
    obtain ⟨_, hm, h⟩ := hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    rcases h with low | high
    · exact ⟨_, low.trans (g.endpointIds_geometry i).1.symm⟩
    · exact ⟨_, high.trans (g.endpointIds_geometry i).2.symm⟩
  intro a b ha hb eq
  obtain ⟨i, rfl⟩ := resolve ha
  obtain ⟨j, rfl⟩ := resolve hb
  exact congrArg p.vertex (p.heights eq)

private theorem graph_chunk [g : ready.polygon.EdgeFamily] {edges : Array Edge} (ids : FamilyIds ready.polygon edges)
    (nc : ∀ i j, i ≠ j → (g.edge i).NonCrossing (g.edge j))
    (order old : List ready.polygon.Index) {st out : State} {ref : ready.polygon.IndexedMap}
    (seen : Seen (p := ready.polygon) st.seen (old.map g.edge)) (rep : Represents st.map ref)
    (valid : ref.VerifiedWith g.edge) (correct : ref.map.CorrectPrefix (old.map g.edge))
    (ds : (order.reverse ++ old).Nodup)
    (ran : (order.map Fin.val).foldlM (fun st i => insertGraph st s edges i 0 0) st = some out) :
    ∃ next : ready.polygon.IndexedMap, Represents out.map next ∧ next.VerifiedWith g.edge ∧
      next.map.CorrectPrefix ((order.reverse ++ old).map g.edge) := by
  induction order generalizing old st ref with
  | nil =>
    cases ran
    exact ⟨ref, rep, valid, by simpa using correct⟩
  | cons i tail ih =>
    simp only [List.map_cons, List.foldlM_cons] at ran
    obtain ⟨st', added, more⟩ := Option.bind_eq_some_iff.mp ran
    simp only [insertGraph] at added
    split at added
    · contradiction
    · simp only [ids.read, bind, Option.bind] at added
      obtain ⟨m, inserted, done⟩ := Option.bind_eq_some_iff.mp added
      cases done
      obtain ⟨r, raw, rep', valid', _⟩ := insertFrom_family ready rep valid correct.aligned ids i 0 0 _ _ inserted
      have all : (tail.reverse ++ i :: old).Nodup := by
        simpa [List.reverse_cons, List.append_assoc] using ds
      have fresh : g.edge i ∉ old.map g.edge := by
        rintro mem
        obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
        exact (List.nodup_cons.mp all.of_append_right).1 (g.edge_injective eq ▸ hj)
      have flag (v : ready.polygon.Index) :
          (!st.seen[v.val]?.getD false) = true ↔ ¬ IsVertex (old.map g.edge) (ready.polygon.vertex v) := by
        rw [← seen.2]
        cases st.seen[v.val]?.getD false <;> decide
      have noncross : NonCrossingPrefix ((i :: old).map g.edge) := by
        intro a ha b hb h
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
        exact nc j k (fun eq => h (congrArg g.edge eq))
      obtain ⟨exactMap, executed, nextCorrect⟩ := LinkedMap.insert_correct correct fresh noncross
        (family_heights (p := ready.polygon) (i :: old))
        (by simpa only [← (g.endpointIds_geometry i).2] using flag (g.endpointIds i).2)
        (by simpa only [← (g.endpointIds_geometry i).1] using flag (g.endpointIds i).1)
      have eq : exactMap = r.map := Option.some.inj (executed.symm.trans raw)
      rw [eq] at nextCorrect
      obtain ⟨next, hnext⟩ := ih (i :: old) (seen_mark seen i) rep' valid' nextCorrect all more
      exact ⟨next, by simpa [List.reverse_cons, List.append_assoc] using hnext⟩

/-- A successful root-based graph build on any order of distinct noncrossing
edges realizes the trapezoidation and preserves all original bound IDs. -/
theorem buildGraph_correct {successor} (t : SuccessorSpec ready.polygon successor)
    (order : List ready.polygon.Index) (distinct : order.Nodup)
    (noncrossing : ∀ i j, i ≠ j → (t.segment i).NonCrossing (t.segment j))
    {m : GuardedMap} (ran : buildGraph s successor (order.map Fin.val) = some m) :
    ∃ ref : ready.polygon.IndexedMap, Represents m ref ∧ ref.VerifiedWith t.segment ∧
      ref.map.CorrectPrefix (order.reverse.map t.segment) := by
  let : ready.polygon.EdgeFamily := t.family
  simp only [buildGraph] at ran
  split at ran
  · contradiction
  · obtain ⟨edges, prepared, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨st, steps, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    have ids := graphEdges_refines ready t prepared
    have seen : Seen (p := ready.polygon) (emptyGraph s.points.size).seen [] := by
      refine ⟨by simp [emptyGraph, ready.points], ?_⟩
      intro i
      have hi : i.val < s.points.size := by simpa [ready.points] using i.isLt
      simp [emptyGraph, IsVertex, hi]
    have empty : (Polygon.IndexedMap.empty ready.polygon).VerifiedWith t.segment := by
      refine ⟨rfl, ?_⟩
      intro id c live
      obtain ⟨rfl, rfl⟩ := TrapezoidMap.empty_cell_cases live
      exact ⟨{}, rfl, rfl⟩
    simpa only [List.append_nil, SuccessorSpec.family_edge] using graph_chunk (g := t.family) ready ids noncrossing order [] seen (represents_empty ready.polygon)
      empty LinkedMap.empty_endpointStage (by simpa using distinct) steps

private theorem graph_chunk_order {s : GuardedSweep} {edges : Array Edge}
    (order : List Nat) {st out : State} (size : st.inserted.size = edges.size)
    (ran : order.foldlM (fun st i => insertGraph st s edges i 0 0) st = some out) :
    order.Nodup ∧ ∀ i ∈ order, i < edges.size ∧ st.inserted[i]? ≠ some true := by
  induction order generalizing st with
  | nil => simp
  | cons i tail ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨after, added, rest⟩ := Option.bind_eq_some_iff.mp ran
    unfold insertGraph at added
    split at added
    · contradiction
    · rename_i unmarked
      obtain ⟨⟨lo, hi⟩, atEdge, update⟩ := Option.bind_eq_some_iff.mp added
      obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp update
      cases done
      have h := ih (by simp [size]) rest
      have fit : i < edges.size := (Array.getElem?_eq_some_iff.mp atEdge).1
      have inside : i < st.inserted.size := size.symm ▸ fit
      have fresh : i ∉ tail := fun mem => (h.2 i mem).2 (by simp [inside])
      refine ⟨List.nodup_cons.mpr ⟨fresh, h.1⟩, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | later
      · exact ⟨fit, fun marked => unmarked (by simp [marked])⟩
      · have diff : i ≠ j := fun eq => fresh (eq ▸ later)
        exact ⟨(h.2 j later).1, by simpa [Array.getElem?_setIfInBounds, diff] using (h.2 j later).2⟩

/-- The runtime order check and insertion bitset together guarantee every
edge was inserted once, even when the caller supplied raw natural-number IDs. -/
theorem buildGraph_complete {successor} (t : SuccessorSpec ready.polygon successor)
    (noncrossing : ∀ i j, i ≠ j → (t.segment i).NonCrossing (t.segment j))
    {order : List Nat} {m : GuardedMap} (ran : buildGraph s successor order = some m) :
    ∃ (indexed : List ready.polygon.Index) (ref : ready.polygon.IndexedMap),
      indexed.map Fin.val = order ∧ indexed.Perm (List.finRange ready.polygon.vertices.size) ∧
      Represents m ref ∧ ref.VerifiedWith t.segment ∧ ref.map.CorrectPrefix (indexed.reverse.map t.segment) := by
  let : ready.polygon.EdgeFamily := t.family
  have start := ran
  simp only [buildGraph] at start
  split at start
  · contradiction
  · rename_i size
    obtain ⟨edges, prepared, rest⟩ := Option.bind_eq_some_iff.mp start
    obtain ⟨st, steps, _⟩ := Option.bind_eq_some_iff.mp rest
    have ids := graphEdges_refines ready t prepared
    have full : edges.size = s.points.size := by simpa [ready.points] using ids.size
    have ⟨unique, fit⟩ := graph_chunk_order order (by simp [emptyGraph, full]) steps
    let indexed : List ready.polygon.Index := order.attach.map fun i =>
      ⟨i.val, ids.size ▸ (fit i.val i.property).1⟩
    have vals : indexed.map Fin.val = order := by simp [indexed, List.map_map, Function.comp_def]
    have distinct : indexed.Nodup := List.Nodup.of_map Fin.val (vals ▸ unique)
    have length : indexed.length = ready.polygon.vertices.size := by
      have len : order.length = s.points.size := by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr size)).1
      simpa [indexed, ready.points] using len
    have perm : indexed.Perm (List.finRange _) :=
      (List.subperm_of_subset distinct (fun i _ => List.mem_finRange i)).perm_of_length_le (by simp [length])
    obtain ⟨ref, h⟩ := buildGraph_correct ready t indexed distinct noncrossing (vals ▸ ran)
    exact ⟨indexed, ref, vals, perm, h⟩

end Seidel.IEEE.Binary64.GuardedMap
