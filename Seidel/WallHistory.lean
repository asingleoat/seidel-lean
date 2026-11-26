import Seidel.HistoryRefinement
import Seidel.WallSplit
import Seidel.CellGeometry
import Seidel.Determinacy
import Mathlib.Algebra.Order.Field.Basic

namespace Seidel.LinkedMap

variable {K : Type} [Field K] [LinearOrder K]

omit [Field K] in
theorem sink_node {m : TrapezoidMap K} {id : CellId} {c : Trapezoid K}
    (h : m.cell? id = some c) : m.nodes[id]? = some (.sink c) := by
  cases hn : m.nodes[id]? with
  | none => simp [TrapezoidMap.cell?, hn] at h
  | some node => cases node <;> simp_all [TrapezoidMap.cell?]

omit [Field K] in
theorem wall_split_node (m : TrapezoidMap K) (id j : CellId) (y : K)
    (below above : Trapezoid K) (h : id < m.nodes.size) :
    (m.split id (.y y) below above).nodes[j]? =
      if j = m.nodes.size + 1 then some (.sink above)
      else if j = m.nodes.size then some (.sink below)
      else if j = id then some (.y y m.nodes.size (m.nodes.size + 1))
      else m.nodes[j]? := by
  simp only [TrapezoidMap.split, Array.getElem?_push, Array.size_push, Array.size_setIfInBounds,
    Array.getElem?_setIfInBounds, h, ↓reduceIte]
  by_cases e : j = id
  · simp only [if_pos e, if_pos e.symm]
  · simp only [if_neg e, if_neg (Ne.symm e)]

omit [Field K] in
theorem openWall_forward {m n : LinkedMap K} {id : CellId} {p : Point K} {c : Trapezoid K}
    (aligned : m.links.size = m.history.nodes.size) (hc : m.history.cell? id = some c)
    (opened : m.openWall id p = some n) (forward : m.history.Forward) : n.history.Forward := by
  obtain ⟨actual, result, graph, _⟩ := openWall_at_live hc aligned p
  have eq := Option.some.inj (result.symm.trans opened)
  subst actual
  have fits := TrapezoidMap.cell_lt_size hc
  have size : n.history.nodes.size = m.history.nodes.size + 2 := by simp [graph, TrapezoidMap.split, Nat.add_assoc]
  intro i node atNode j child
  rw [graph, wall_split_node m.history id i p.y _ _ fits] at atNode
  split_ifs at atNode with hi lo retired
  · obtain rfl := Option.some.inj atNode
    exact (List.not_mem_nil child).elim
  · obtain rfl := Option.some.inj atNode
    exact (List.not_mem_nil child).elim
  · obtain rfl := Option.some.inj atNode
    simp only [Node.children, List.mem_cons, List.not_mem_nil, or_false] at child
    subst i
    rw [size]
    rcases child with rfl | rfl
    · exact ⟨fits, (Nat.lt_succ_self _).trans (Nat.lt_succ_self _)⟩
    · exact ⟨fits.trans (Nat.lt_succ_self _), Nat.lt_succ_self _⟩
  · obtain ⟨lt, bound⟩ := forward atNode j child
    exact ⟨lt, bound.trans_le (by rw [size]; exact Nat.le_add_right _ _)⟩

/-- Opening a wall extends the old search at exactly the replaced sink.
At other leaves the answer is unchanged, including at the new height. -/
theorem openWall_walk_tie {m n : LinkedMap K} {id start leaf : CellId} {p q : Point K}
    {c : Trapezoid K} (aligned : m.links.size = m.history.nodes.size)
    (hc : m.history.cell? id = some c) (split : m.openWall id p = some n)
    (tie : Node K → Option Nat)
    (previous : m.history.walk q tie start m.history.nodes.size = some leaf)
    (atTie : leaf = id → q.y = p.y →
      tie (.y p.y m.history.nodes.size (m.history.nodes.size + 1)) = some (m.history.nodes.size + 1)) :
    n.history.walk q tie start n.history.nodes.size = some (if leaf = id then
      if q.y < p.y then m.history.nodes.size else m.history.nodes.size + 1 else leaf) := by
  obtain ⟨actual, opened, graph, _⟩ := openWall_at_live hc aligned p
  have e : actual = n := Option.some.inj (opened.symm.trans split)
  subst actual
  have idIn := TrapezoidMap.cell_lt_size hc
  have nodes (j : Nat) := wall_split_node m.history id j p.y { c with top := some p }
    { c with bottom := some p } idIn
  have preserves (j : Nat) (node : Node K) (old : m.history.nodes[j]? = some node) :
      match node with
      | .sink _ => True
      | _ => n.history.nodes[j]? = some node := by
    have jIn : j < m.history.nodes.size := by
      by_contra h
      simp [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at old
    have notUpper := (jIn.trans (Nat.lt_succ_self _)).ne
    have wasSink := sink_node hc
    cases node with
    | sink => trivial
    | y | x =>
      have different : j ≠ id := by
        intro eq
        subst j
        simp [wasSink] at old
      simp [graph, nodes, different, jIn.ne, notUpper, old]
  have tail : n.history.walk q tie leaf 2 = some (if leaf = id then
      if q.y < p.y then m.history.nodes.size else m.history.nodes.size + 1 else leaf) := by
    by_cases eq : leaf = id
    · subst leaf
      have lower : n.history.nodes[m.history.nodes.size]? = some (.sink { c with top := some p }) := by
        simp [graph, nodes]
      have upper : n.history.nodes[m.history.nodes.size + 1]? =
          some (.sink { c with bottom := some p }) := by simp [graph, nodes]
      have root : n.history.nodes[id]? =
          some (.y p.y m.history.nodes.size (m.history.nodes.size + 1)) := by
        simp [graph, nodes, idIn.ne, (idIn.trans (Nat.lt_succ_self _)).ne]
      rcases lt_trichotomy q.y p.y with h | h | h
      · simp [TrapezoidMap.walk, Node.select, root, lower, h]
      · have route := atTie rfl h
        simp [TrapezoidMap.walk, Node.select, root, upper, h, route, Option.bind]
      · simp [TrapezoidMap.walk, Node.select, root, upper, h, h.not_gt]
    · obtain ⟨old, hOld⟩ := m.history.walk_returns_cell q tie previous
      have inBounds := TrapezoidMap.cell_lt_size hOld
      have unchanged : n.history.nodes[leaf]? = some (.sink old) := by
        simp [graph, nodes, eq, inBounds.ne, (inBounds.trans (Nat.lt_succ_self _)).ne, sink_node hOld]
      simp [TrapezoidMap.walk, unchanged, eq]
  have size : n.history.nodes.size = m.history.nodes.size + 2 := by
    simp [graph, TrapezoidMap.split, Nat.add_assoc]
  rw [size]
  exact m.history.walk_refine n.history q _
    (fun j node old => by cases node <;> exact preserves j _ old) previous tail

theorem openWall_walk {m n : LinkedMap K} {id start leaf : CellId} {p q : Point K}
    {c : Trapezoid K} (aligned : m.links.size = m.history.nodes.size)
    (hc : m.history.cell? id = some c) (split : m.openWall id p = some n)
    (tie : Node K → Option Nat)
    (previous : m.history.walk q tie start m.history.nodes.size = some leaf)
    (avoid : leaf = id → q.y ≠ p.y) :
    n.history.walk q tie start n.history.nodes.size = some (if leaf = id then
      if q.y < p.y then m.history.nodes.size else m.history.nodes.size + 1 else leaf) :=
  openWall_walk_tie aligned hc split tie previous (fun he h => (avoid he h).elim)

theorem openWall_locateFrom {m n : LinkedMap K} {id start leaf : CellId} {p q : Point K}
    {c : Trapezoid K} (aligned : m.links.size = m.history.nodes.size)
    (hc : m.history.cell? id = some c) (split : m.openWall id p = some n)
    (previous : m.history.locateFrom start q = some leaf) (avoid : q.y ≠ p.y) :
    n.history.locateFrom start q = some (if leaf = id then
      if q.y < p.y then m.history.nodes.size else m.history.nodes.size + 1 else leaf) :=
  openWall_walk aligned hc split (fun _ => none) previous (fun _ => avoid)

/-- At a point in a live interior, root search returns that cell. Together
with coverage this specifies all queries off the live boundary. -/
def _root_.Seidel.TrapezoidMap.Locates (m : TrapezoidMap K) : Prop :=
  ∀ {q id}, m.Contains id q → m.locateUp q = some id

/-- Upper-tie search succeeds at any point off the input segments, including
points on horizontal walls. There it returns a cell whose closure contains
the query. -/
def _root_.Seidel.TrapezoidMap.WeakLocates (m : TrapezoidMap K) (edges : List (Segment K)) : Prop :=
  ∀ q, (∀ t ∈ edges, ¬ t.OnSegment q) →
    ∃ id c, m.locateUp q = some id ∧ m.cell? id = some c ∧ c.WeakInterior q

theorem _root_.Seidel.TrapezoidMap.WeakLocates.locates [IsStrictOrderedRing K]
    {m : TrapezoidMap K} {edges : List (Segment K)} (weak : m.WeakLocates edges)
    (valid : m.Realizes edges) (unique : ∀ q i j, m.Contains i q → m.Contains j q → i = j) : m.Locates := by
  rintro q id ⟨c, hc, inside⟩
  have off := valid.interiorOff hc inside
  obtain ⟨i, d, found, live, near⟩ := weak q (fun t ht hit => off (Or.inl ⟨t, ht, hit⟩))
  have int : d.Interior q := by
    by_contra no
    exact off (valid.facetOn live ((d.onFacet_iff q).mpr ⟨near, no⟩))
  have same := unique q i id ⟨d, live, int⟩ ⟨c, hc, inside⟩
  exact same ▸ found

theorem _root_.Seidel.TrapezoidMap.Locates.unique {m : TrapezoidMap K} (locates : m.Locates)
    (q : Point K) (i j : CellId) (hi : m.Contains i q) (hj : m.Contains j q) : i = j :=
  Option.some.inj ((locates hi).symm.trans (locates hj))

/-- A ray that immediately enters a live interior is routed to that cell. -/
theorem _root_.Seidel.TrapezoidMap.Locates.locateAlong_of_ray [IsStrictOrderedRing K]
    {m : TrapezoidMap K} (locates : m.Locates) {q d : Point K} (nonhorizontal : d.y ≠ 0)
    {id : CellId} {radius : K} (positive : 0 < radius)
    (enters : ∀ ε, 0 < ε → ε < radius → m.Contains id (q.advance d ε)) :
    m.locateAlongFrom 0 q d = some id := by
  obtain ⟨δ, hδ, agreement⟩ := m.locateAlongFrom_eventually_up 0 q d nonhorizontal
  obtain ⟨ε, he, small⟩ := exists_between (lt_min positive hδ)
  exact (agreement ε he (lt_min_iff.mp small).2).symm.trans
    (locates (enters ε he (lt_min_iff.mp small).1))

/-- Splitting a live cell's interior preserves root search, with the two
children replacing that cell's former interior on their respective sides. -/
theorem openWall_locates {m n : LinkedMap K} {id : CellId} {p : Point K}
    {c : Trapezoid K} (aligned : m.links.size = m.history.nodes.size)
    (hc : m.history.cell? id = some c) (inside : c.Interior p)
    (split : m.openWall id p = some n) (locates : m.history.Locates) : n.history.Locates := by
  intro q j hj
  obtain ⟨d, hd, int⟩ := hj
  rw [openWall_cells aligned hc split] at hd
  have idIn := TrapezoidMap.cell_lt_size hc
  split_ifs at hd with hi lo retired
  · have eq := Option.some.inj hd
    subst d
    obtain ⟨old, above⟩ := (c.interior_split p q inside).2.mp int
    have walk := openWall_walk aligned hc split _ (locates ⟨c, hc, old⟩) (fun _ => above.ne')
    simpa [TrapezoidMap.locateUp, TrapezoidMap.locateUpFrom, above.not_gt, hi] using walk
  · have eq := Option.some.inj hd
    subst d
    obtain ⟨old, below⟩ := (c.interior_split p q inside).1.mp int
    have walk := openWall_walk aligned hc split _ (locates ⟨c, hc, old⟩) (fun _ => below.ne)
    simpa [TrapezoidMap.locateUp, TrapezoidMap.locateUpFrom, below, lo] using walk
  · have walk := openWall_walk aligned hc split _ (locates ⟨d, hd, int⟩)
      (fun eq => (retired eq).elim)
    simpa [TrapezoidMap.locateUp, TrapezoidMap.locateUpFrom, retired] using walk

/-- Opening a wall keeps closure-valued root search correct, including at
the new wall height. -/
theorem openWall_weakLocates {m n : LinkedMap K} {id : CellId} {p : Point K}
    {c : Trapezoid K} (aligned : m.links.size = m.history.nodes.size)
    (hc : m.history.cell? id = some c) (inside : c.Interior p)
    (split : m.openWall id p = some n) {edges : List (Segment K)} (locates : m.history.WeakLocates edges) :
    n.history.WeakLocates edges := by
  intro q off
  obtain ⟨leaf, d, found, live, near⟩ := locates q off
  have walk := openWall_walk_tie aligned hc split Node.tieUp found (fun _ _ => rfl)
  have cells (j : CellId) := openWall_cells (j := j) aligned hc split
  by_cases selected : leaf = id
  · subst leaf
    have equal := Option.some.inj (live.symm.trans hc)
    subst d
    have geometry := c.weakInterior_split p q inside
    by_cases lower : q.y < p.y
    · exact ⟨m.history.nodes.size, { c with top := some p },
        by simpa [TrapezoidMap.locateUp, TrapezoidMap.locateUpFrom, lower] using walk,
        by simp [cells], geometry.1.mpr ⟨near, lower.le⟩⟩
    · exact ⟨m.history.nodes.size + 1, { c with bottom := some p },
        by simpa [TrapezoidMap.locateUp, TrapezoidMap.locateUpFrom, lower] using walk,
        by simp [cells], geometry.2.mpr ⟨near, le_of_not_gt lower⟩⟩
  · have fits := TrapezoidMap.cell_lt_size live
    exact ⟨leaf, d, by simpa [TrapezoidMap.locateUp, TrapezoidMap.locateUpFrom, selected] using walk,
      by simp [cells, fits.ne, (fits.trans (Nat.lt_succ_self _)).ne, selected, live], near⟩

end Seidel.LinkedMap
