import Seidel.SearchPath
import Seidel.SearchGeometry

namespace Seidel.LinkedMap

open TrapezoidMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Field K] [IsStrictOrderedRing K] in
theorem openWall_oneLayer {m n : LinkedMap K} {id : CellId} {p : Point K} {c : Trapezoid K}
    (aligned : m.links.size = m.history.nodes.size) (live : m.history.cell? id = some c)
    (opened : m.openWall id p = some n) : m.history.OneLayer n.history := by
  obtain ⟨actual, ran, graph, _⟩ := openWall_at_live live aligned p
  have eq := Option.some.inj (ran.symm.trans opened)
  subst actual
  have fits := cell_lt_size live
  have nodes j := wall_split_node m.history id j p.y { c with top := some p }
    { c with bottom := some p } fits
  have unchanged {i : CellId} {node : Node K} (stored : m.history.nodes[i]? = some node)
      (outside : i ≠ id) : n.history.nodes[i]? = some node := by
    have inside := (Array.getElem?_eq_some_iff.mp stored).1
    simp [graph, nodes, outside, inside.ne, (inside.trans (Nat.lt_succ_self _)).ne, stored]
  constructor
  · intro i node stored
    cases node with
    | sink => trivial
    | y | x =>
      apply unchanged stored
      rintro rfl
      simp [sink_node live] at stored
  · intro i cell stored
    by_cases split : i = id
    · subst i
      let first := m.history.nodes.size
      refine Or.inr ⟨.y p.y first (first + 1), ?_, ?_⟩
      · simp [first, graph, nodes, fits.ne, (fits.trans (Nat.lt_succ_self _)).ne]
      · intro j hj
        simp only [Node.children, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact ⟨{ c with top := some p }, by simp [first, graph, nodes]⟩
        · exact ⟨{ c with bottom := some p }, by simp [first, graph, nodes]⟩
    · exact Or.inl (unchanged stored split)

omit [IsStrictOrderedRing K] in
theorem Threaded.cut_oneLayer {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    {rows : List (CellId × Trapezoid K)} (threaded : m.Threaded edges s rows) :
    m.history.OneLayer (m.cutThread s rows).history := by
  rw [cutThread_history]
  have unchanged {i : CellId} {node : Node K} (stored : m.history.nodes[i]? = some node)
      (outside : i ∉ rows.map Prod.fst) : (m.history.applyThread s rows).nodes[i]? = some node :=
    (m.history.applyThread_other_node s rows (Array.getElem?_eq_some_iff.mp stored).1 outside).trans stored
  constructor
  · intro i node stored
    cases node with
    | sink => trivial
    | y | x =>
      apply unchanged stored
      intro member
      obtain ⟨row, hr, eq⟩ := List.mem_map.mp member
      subst i
      have old := sink_node (threaded.live row hr)
      rw [old] at stored
      cases stored
  · intro i c stored
    by_cases member : i ∈ rows.map Prod.fst
    · obtain ⟨l, lo, low, loUses⟩ := source_in_cutRuns s .left rows member
      obtain ⟨r, hi, high, hiUses⟩ := source_in_cutRuns s .right rows member
      refine Or.inr ⟨_, m.history.applyThread_at_source s rows low high loUses hiUses
        (Array.getElem?_eq_some_iff.mp stored).1 threaded.unique_sources, ?_⟩
      intro j hj
      simp only [Node.children, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact ⟨_, m.history.applyThread_left_run s rows low threaded.sources_in_bounds⟩
      · exact ⟨_, m.history.applyThread_right_run s rows high threaded.sources_in_bounds⟩
    · exact Or.inl (unchanged stored member)

/-- An endpoint stage either reuses an existing vertex or opens its wall
through a cell containing the endpoint in its strict interior. -/
def WallUpdate (m n : LinkedMap K) (p : Point K) : Prop :=
  m = n ∨ ∃ id c, m.history.cell? id = some c ∧ c.Interior p ∧ m.openWall id p = some n

omit [IsStrictOrderedRing K] in
private theorem WallUpdate.oneLayer {m n : LinkedMap K} {p : Point K} (step : WallUpdate m n p)
    (aligned : m.links.size = m.history.nodes.size) : m.history.OneLayer n.history := by
  rcases step with rfl | ⟨id, c, live, _, opened⟩
  · exact .refl _
  · exact openWall_oneLayer aligned live opened

omit [IsStrictOrderedRing K] in
private theorem WallUpdate.keeps {m n : LinkedMap K} {p : Point K} (step : WallUpdate m n p)
    (aligned : m.links.size = m.history.nodes.size)
    {id : CellId} {c : Trapezoid K} (live : m.history.cell? id = some c) (outside : ¬ c.Interior p) :
    n.history.cell? id = some c := by
  rcases step with rfl | ⟨i, d, stored, inside, opened⟩
  · exact live
  · have fits := cell_lt_size live
    have different : id ≠ i := by
      rintro rfl
      exact outside ((Option.some.inj (stored.symm.trans live)) ▸ inside)
    rw [openWall_cells aligned stored opened]
    simp [different, fits.ne, (fits.trans (Nat.lt_succ_self _)).ne, live]

private theorem prepareUpper_wallUpdate {m n : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (base : m.CorrectPrefix edges) (nc : NonCrossingPrefix (s :: edges))
    (heights : DistinctVertexHeights (s :: edges)) {fresh : Bool}
    (flag : fresh = true ↔ ¬ IsVertex edges s.upper)
    (ran : m.prepareUpper s 0 fresh = some n) : WallUpdate m n s.upper := by
  cases fresh with
  | false => exact Or.inl (Option.some.inj ran)
  | true =>
    let down : Point K := ⟨-s.direction.x, -s.direction.y⟩
    have vertical : down.y ≠ 0 := neg_ne_zero.mpr (sub_pos.mpr s.lower_lt_upper).ne'
    obtain ⟨id, c, actual, live, inside, found, opened, _⟩ := base.open_fresh_endpoint nc heights
      (d := down) (Or.inr rfl) (flag.mp rfl) (by simp) vertical
    dsimp [down] at found
    have agrees : m.prepareUpper s 0 true = some actual := by
      simp [prepareUpper, found, opened, Option.bind]
    obtain rfl := Option.some.inj (agrees.symm.trans ran)
    exact Or.inr ⟨id, c, live, inside, opened⟩

/-- Opening or reusing the upper wall preserves the earlier search decisions. -/
theorem prepareUpper_oneLayer {m n : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (base : m.CorrectPrefix edges) (nc : NonCrossingPrefix (s :: edges))
    (heights : DistinctVertexHeights (s :: edges)) {fresh : Bool}
    (flag : fresh = true ↔ ¬ IsVertex edges s.upper)
    (ran : m.prepareUpper s 0 fresh = some n) : m.history.OneLayer n.history :=
  (prepareUpper_wallUpdate base nc heights flag ran).oneLayer base.aligned

private theorem prepareLower_wallUpdate {m n : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (upper : m.EndpointStage edges [s.upper]) (nc : NonCrossingPrefix (s :: edges))
    (heights : DistinctVertexHeights (s :: edges)) {fresh : Bool} {start : CellId}
    (flag : fresh = true ↔ ¬ IsVertex edges s.lower)
    (ran : m.prepareLower s 0 fresh = some (n, start)) : WallUpdate m n s.lower := by
  cases fresh with
  | false =>
    change (_ >>= fun i => some (m, i)) = some (n, start) at ran
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp ran
    exact Or.inl (congrArg Prod.fst (Option.some.inj same))
  | true =>
    have vertical : 0 < s.direction.y := sub_pos.mpr s.lower_lt_upper
    have freshHeight : ∀ p ∈ [s.upper], p.y ≠ s.lower.y := by
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact s.lower_lt_upper.ne'
    obtain ⟨id, c, actual, live, inside, found, opened, _⟩ := upper.open_fresh_endpoint nc heights
      (Or.inl rfl) (flag.mp rfl) freshHeight vertical.ne'
    have agrees : m.prepareLower s 0 true = some (actual, m.history.nodes.size + 1) := by
      simp [prepareLower, found, opened, Option.bind]
    have eq : actual = n := congrArg Prod.fst (Option.some.inj (agrees.symm.trans ran))
    subst n
    exact Or.inr ⟨id, c, live, inside, opened⟩

/-- Identify the two endpoint-wall stages and the threaded cut of a successful insertion. -/
theorem insert_layers {m n : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (base : m.CorrectPrefix edges) (freshEdge : s ∉ edges)
    (nc : NonCrossingPrefix (s :: edges)) (heights : DistinctVertexHeights (s :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges s.upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges s.lower)
    (ran : m.insert s upperNew lowerNew = some n) :
    ∃ upper prepared rows, WallUpdate m upper s.upper ∧ WallUpdate upper prepared s.lower ∧
      upper.EndpointStage edges [s.upper] ∧ prepared.EndpointStage edges [s.lower, s.upper] ∧
      prepared.Threaded edges s rows ∧ n = prepared.cutThread s rows := by
  have disjoint (t : Segment K) (mem : t ∈ edges) : s.NonCrossing t :=
    nc _ (by simp) _ (by simp [mem]) (fun eq => freshEdge (eq.symm ▸ mem))
  obtain ⟨upper, upperRan, upperStage⟩ := prepareUpper_spec base nc heights upperFlag
  obtain ⟨prepared, entry, c, y, preparedRan, stage, live, bottom, strict, inside⟩ :=
    prepareLower_spec upperStage nc disjoint heights lowerFlag
  obtain ⟨rows, trace⟩ := findThreadFrom_succeeds_of_geometry stage.prepared disjoint heights strict
    ⟨c, live, inside⟩
  have threaded : prepared.Threaded edges s rows :=
    ⟨stage.prepared, stage.locates, nc.mono (fun _ h => List.mem_cons_of_mem _ h), disjoint, heights,
      entry, c, y, live, bottom, strict, inside, trace⟩
  have computed : m.insert s upperNew lowerNew = some (prepared.cutThread s rows) := by
    simp [insert, insertFrom, upperRan, preparedRan, trace, Option.bind]
  exact ⟨upper, prepared, rows, prepareUpper_wallUpdate base nc heights upperFlag upperRan,
    prepareLower_wallUpdate upperStage nc heights lowerFlag preparedRan,
    upperStage, stage, threaded, Option.some.inj (ran.symm.trans computed)⟩

/-- All existing decision nodes survive a successful insertion. -/
theorem insert_preserves_decisions {m n : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (base : m.CorrectPrefix edges) (freshEdge : s ∉ edges)
    (nc : NonCrossingPrefix (s :: edges)) (heights : DistinctVertexHeights (s :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges s.upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges s.lower)
    (ran : m.insert s upperNew lowerNew = some n) (id : CellId) (node : Node K) :
    m.history.nodes[id]? = some node →
      (match node with | .sink _ => True | _ => n.history.nodes[id]? = some node) := by
  intro stored
  obtain ⟨_, _, _, up, lo, upper, _, threaded, rfl⟩ := insert_layers base freshEdge nc heights upperFlag lowerFlag ran
  have first := up.oneLayer base.aligned
  have second := lo.oneLayer upper.aligned
  have last := threaded.cut_oneLayer
  cases node with
  | sink => trivial
  | y | x => exact last.preserves id _ (second.preserves id _ (first.preserves id _ stored))

/-- All internal decisions survive a sequence of admissible insertions. -/
theorem insertAll_preserves_decisions {m n : LinkedMap K} {edges : List (Segment K)} {commands : List (Insertion K)}
    (base : m.CorrectPrefix edges) (flags : Insertion.CorrectFlags edges commands)
    (distinct : ((commands.map (·.edge)).reverse ++ edges).Nodup)
    (nc : NonCrossingPrefix ((commands.map (·.edge)).reverse ++ edges))
    (heights : DistinctVertexHeights ((commands.map (·.edge)).reverse ++ edges))
    (ran : m.insertAll commands = some n) : ∀ (id : CellId) (node : Node K), m.history.nodes[id]? = some node →
      (match node with | .sink _ => True | _ => n.history.nodes[id]? = some node) := by
  induction commands generalizing m edges with
  | nil =>
    obtain rfl := Option.some.inj ran
    intro id node stored
    cases node <;> trivial
  | cons ins rest ih =>
    have concat : (((ins :: rest).map (·.edge)).reverse ++ edges) =
        (rest.map (·.edge)).reverse ++ ins.edge :: edges := by simp [List.reverse_cons, List.append_assoc]
    rw [concat] at distinct nc heights
    have included (t : Segment K) (mem : t ∈ ins.edge :: edges) :
        t ∈ (rest.map (·.edge)).reverse ++ ins.edge :: edges := List.mem_append_right _ mem
    have fresh := (List.nodup_cons.mp distinct.of_append_right).1
    obtain ⟨next, insRan, nextCorrect⟩ := insert_correct base fresh (nc.mono included) (heights.mono included) flags.1 flags.2.1
    have nextRan : next.insertAll rest = some n := by simpa [insertAll, insRan, Option.bind] using ran
    have keep := ih nextCorrect flags.2.2 distinct nc heights nextRan
    intro id node stored
    cases node with
    | sink => trivial
    | y | x => exact keep id _ (insert_preserves_decisions base fresh (nc.mono included) (heights.mono included)
        flags.1 flags.2.1 insRan id _ stored)

/-- One insertion extends any successful search by at most three decisions.
If the segment misses the open cell at the old sink, the search length is unchanged.
The starting node need not be the root, which allows the result to charge
a search starting from a cached sink. -/
theorem insert_comparisons {m n : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (base : m.CorrectPrefix edges) (freshEdge : s ∉ edges)
    (nc : NonCrossingPrefix (s :: edges)) (heights : DistinctVertexHeights (s :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges s.upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges s.lower)
    (ran : m.insert s upperNew lowerNew = some n)
    {q : Point K} {tie : Node K → Option Nat} (validTie : Node.ChildTie tie)
    {start leaf target before after : Nat}
    (oldPath : m.history.SearchPath q tie start leaf before)
    (newPath : n.history.SearchPath q tie start target after) :
    before ≤ after ∧ after ≤ before + 3 ∧
      ∀ c, m.history.cell? leaf = some c →
        (∀ p, c.Interior p → ¬ s.OnSegment p) → after = before := by
  obtain ⟨upper, prepared, rows, upperUpdate, lowerUpdate, upperStage, stage, threaded, rfl⟩ :=
    insert_layers base freshEdge nc heights upperFlag lowerFlag ran
  have first := upperUpdate.oneLayer base.aligned
  have second := lowerUpdate.oneLayer upperStage.aligned
  have last := threaded.cut_oneLayer
  have firstNode := first.has_node oldPath.start_node
  have secondNode := second.has_node firstNode
  obtain ⟨_, afterLower, lowerPath⟩ := last.pullback stage.historyForward validTie newPath secondNode
  obtain ⟨_, afterUpper, upperPath⟩ := second.pullback upperStage.historyForward validTie lowerPath firstNode
  have a := first.comparisons_le validTie oldPath upperPath
  have b := second.comparisons_le validTie upperPath lowerPath
  have d := last.comparisons_le validTie lowerPath newPath
  refine ⟨by omega, by omega, ?_⟩
  intro oldCell atOld misses
  have upperSaved := upperUpdate.keeps base.aligned atOld
    (fun inside => misses _ inside (s.onSegment_at_endpoint (Or.inr rfl)))
  have saved := lowerUpdate.keeps upperStage.aligned upperSaved
    (fun inside => misses _ inside (s.onSegment_at_endpoint (Or.inl rfl)))
  have uncut : leaf ∉ rows.map Prod.fst := by
    intro member
    obtain ⟨row, hr, eq⟩ := List.mem_map.mp member
    have oldShape := Option.some.inj ((eq ▸ threaded.live row hr).symm.trans saved)
    obtain ⟨lo, hi, _, _, hslo, hlt, hshi, interior⟩ := threaded.row_geometry row hr
    obtain ⟨a, loa, ahi⟩ := exists_between hlt
    exact misses (s.pointAt a) (oldShape ▸ interior a loa ahi) ((s.onSegment_pointAt a).mpr
      ⟨hslo.trans loa.le, ahi.le.trans hshi⟩)
  have finalSaved : (prepared.cutThread s rows).history.nodes[leaf]? = some (.sink oldCell) :=
    (prepared.history.applyThread_other_node s rows (cell_lt_size saved) uncut).trans (sink_node saved)
  apply oldPath.comparisons_eq_of_retained_sink (n := (prepared.cutThread s rows).history) _ newPath finalSaved
  intro i node item
  cases node with
  | sink => trivial
  | y | x => exact last.preserves i _ (second.preserves i _ (first.preserves i _ item))

/-- The endpoint-search decisions evaluated by insertion from two saved
nodes. A reused upper endpoint requires no search. The lower search runs
after any upper-endpoint wall has been opened. -/
def insertionEndpointComparisonsFrom (m : LinkedMap K) (s : Segment K) (upperStart lowerStart : CellId)
    (upperNew : Bool) : Option Nat := do
  let upperCost ← if upperNew then
      (m.history.walkCount s.upper (Node.tieAlong ⟨-s.direction.x, -s.direction.y⟩) upperStart
        m.history.nodes.size).map Prod.snd
    else some 0
  let upper ← m.prepareUpper s upperStart upperNew
  let (_, lowerCost) ← upper.history.walkCount s.lower (Node.tieAlong s.direction) lowerStart upper.history.nodes.size
  return upperCost + lowerCost

def insertionEndpointComparisons (m : LinkedMap K) (s : Segment K) (upperNew : Bool) : Option Nat :=
  m.insertionEndpointComparisonsFrom s 0 0 upperNew

/-- The current edge can add at most one decision to the lower-endpoint
search before its threading begins. Both reference paths are measured
in the preceding history, before opening either endpoint wall. -/
theorem insertionEndpointComparisonsFrom_le {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (base : m.CorrectPrefix edges) (nc : NonCrossingPrefix (s :: edges))
    (heights : DistinctVertexHeights (s :: edges)) {upperNew : Bool}
    (flag : upperNew = true ↔ ¬ IsVertex edges s.upper)
    {upperStart lowerStart : CellId}
    (upperAnswer : m.history.locateAlongFrom upperStart s.upper ⟨-s.direction.x, -s.direction.y⟩ =
      m.history.locateAlongFrom 0 s.upper ⟨-s.direction.x, -s.direction.y⟩)
    {u l upperCost lowerCost : Nat}
    (upperPath : m.history.SearchPath s.upper (Node.tieAlong ⟨-s.direction.x, -s.direction.y⟩) upperStart u upperCost)
    (lowerPath : m.history.SearchPath s.lower (Node.tieAlong s.direction) lowerStart l lowerCost) :
    ∃ measured, m.insertionEndpointComparisonsFrom s upperStart lowerStart upperNew = some measured ∧
      measured ≤ upperCost + lowerCost + 1 := by
  obtain ⟨upper, ran, valid⟩ := prepareUpper_spec base nc heights flag
  have cachedRan : m.prepareUpper s upperStart upperNew = some upper := by
    simpa only [prepareUpper, upperAnswer] using ran
  have update := prepareUpper_wallUpdate base nc heights flag ran
  have upperFits := upperPath.fits base.historyForward (Node.tieAlong_child _)
  have lowerFits := lowerPath.fits base.historyForward (Node.tieAlong_child _)
  have enoughUpper : upperCost < m.history.nodes.size := by omega
  have enoughLower : lowerCost < m.history.nodes.size := by omega
  have upperMeasured := upperPath.walkCount_eq enoughUpper
  have previous : m.history.locateAlongFrom lowerStart s.lower s.direction = some l :=
    lowerPath.walk enoughLower
  have updated : ∃ i, upper.history.locateAlongFrom lowerStart s.lower s.direction = some i := by
    rcases update with rfl | ⟨id, c, live, _, opened⟩
    · exact ⟨l, previous⟩
    · refine ⟨_, openWall_walk base.aligned live opened (Node.tieAlong s.direction) previous ?_⟩
      exact fun _ => s.lower_lt_upper.ne
  obtain ⟨i, found⟩ := updated
  obtain ⟨extra, measuredPath⟩ := SearchPath.of_walk found
  have growth := ((update.oneLayer base.aligned).comparisons_le
    (Node.tieAlong_child _) lowerPath measuredPath).2
  have fits := measuredPath.fits valid.historyForward (Node.tieAlong_child _)
  have enough : extra < upper.history.nodes.size := by omega
  have lowerMeasured := measuredPath.walkCount_eq enough
  cases upperNew with
  | false =>
    exact ⟨extra, by simp [insertionEndpointComparisonsFrom, cachedRan, lowerMeasured, Option.bind], by omega⟩
  | true =>
    exact ⟨upperCost + extra,
      by simp [insertionEndpointComparisonsFrom, cachedRan, upperMeasured, lowerMeasured, Option.bind], by omega⟩

/-- The root-based insertion counter is the case with both starts at node zero. -/
theorem insertionEndpointComparisons_le {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (base : m.CorrectPrefix edges) (nc : NonCrossingPrefix (s :: edges))
    (heights : DistinctVertexHeights (s :: edges)) {upperNew : Bool}
    (flag : upperNew = true ↔ ¬ IsVertex edges s.upper)
    {u l upperCost lowerCost : Nat}
    (upperPath : m.history.SearchPath s.upper (Node.tieAlong ⟨-s.direction.x, -s.direction.y⟩) 0 u upperCost)
    (lowerPath : m.history.SearchPath s.lower (Node.tieAlong s.direction) 0 l lowerCost) :
    ∃ measured, m.insertionEndpointComparisons s upperNew = some measured ∧
      measured ≤ upperCost + lowerCost + 1 :=
  insertionEndpointComparisonsFrom_le base nc heights flag rfl upperPath lowerPath

end Seidel.LinkedMap
