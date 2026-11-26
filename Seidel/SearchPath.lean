import Seidel.Direction
import Seidel.HistoryRefinement

namespace Seidel

namespace Node

variable {K : Type} [Ring K] [LinearOrder K]

def ChildTie (tie : Node K → Option Nat) : Prop :=
  ∀ node child, tie node = some child → child ∈ node.children

omit [Ring K] in
theorem tieUp_child : ChildTie (@tieUp K _) := by
  intro node child h
  cases node <;> simp [tieUp, children] at h ⊢
  exact Or.inr h.symm

theorem tieAlong_child (d : Point K) : ChildTie (tieAlong d) := by
  intro node child h
  cases node with
  | sink => simp [tieAlong] at h
  | y | x =>
    simp only [tieAlong] at h
    split_ifs at h <;> simp_all [children]

theorem select_child (node : Node K) (q : Point K) {tie : Node K → Option Nat} {child : Nat}
    (valid : ChildTie tie) (routed : node.select q tie some = some child) : child ∈ node.children := by
  cases node with
  | sink => simp [select] at routed
  | y | x =>
    simp only [select] at routed
    split_ifs at routed
    · simpa [children] using Or.inl (Option.some.inj routed).symm
    · simpa [children] using Or.inr (Option.some.inj routed).symm
    · exact valid _ _ (by simpa using routed)

end Node

namespace TrapezoidMap

variable {K : Type} [Ring K] [LinearOrder K]

/-- A successful traversal of the evaluator. The natural index counts
internal-node decisions, with the terminal sink counted separately as a read. -/
inductive SearchPath (m : TrapezoidMap K) (q : Point K) (tie : Node K → Option Nat) :
    CellId → CellId → Nat → Prop
  | done {id c} (stored : m.nodes[id]? = some (.sink c)) : SearchPath m q tie id id 0
  | step {id next leaf count node} (stored : m.nodes[id]? = some node)
      (routed : node.select q tie some = some next) (tail : SearchPath m q tie next leaf count) :
      SearchPath m q tie id leaf (count + 1)

theorem SearchPath.of_walk {m : TrapezoidMap K} {q : Point K} {tie : Node K → Option Nat}
    {start fuel leaf : Nat} (found : m.walk q tie start fuel = some leaf) :
    ∃ count, m.SearchPath q tie start leaf count := by
  induction fuel generalizing start with
  | zero => simp [walk] at found
  | succ fuel ih =>
    cases stored : m.nodes[start]? with
    | none => simp [walk, stored] at found
    | some node =>
      rw [m.walk_at_node q tie stored] at found
      cases node with
      | sink =>
        have eq := Option.some.inj found
        subst leaf
        exact ⟨0, .done stored⟩
      | y | x =>
        obtain ⟨next, routed, tail⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨count, path⟩ := ih tail
        exact ⟨count + 1, .step stored routed path⟩

theorem SearchPath.walk {m : TrapezoidMap K} {q : Point K} {tie : Node K → Option Nat}
    {start leaf count fuel : Nat} (path : m.SearchPath q tie start leaf count) (enough : count < fuel) :
    m.walk q tie start fuel = some leaf := by
  induction path generalizing fuel with
  | done h =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [TrapezoidMap.walk, h]
  | @step id next leaf count node stored routed _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [m.walk_at_node q tie stored]
      cases node with
      | sink => simp [Node.select] at routed
      | y | x => exact Option.bind_eq_some_iff.mpr ⟨_, routed, ih (by omega)⟩

theorem SearchPath.unique {m : TrapezoidMap K} {q : Point K} {tie : Node K → Option Nat}
    {start leaf target count total : Nat} (a : m.SearchPath q tie start leaf count)
    (b : m.SearchPath q tie start target total) : leaf = target ∧ count = total := by
  induction a generalizing target total with
  | done stored =>
    cases b with
    | done => exact ⟨rfl, rfl⟩
    | step atStart routed _ =>
      have eq := Option.some.inj (stored.symm.trans atStart)
      simp [← eq, Node.select] at routed
  | step atStart routed _ ih =>
    cases b with
    | done stored =>
      have eq := Option.some.inj (stored.symm.trans atStart)
      simp [← eq, Node.select] at routed
    | step stored' routed' other =>
      have eq := Option.some.inj (atStart.symm.trans stored')
      subst_vars
      have same := Option.some.inj (routed.symm.trans routed')
      subst_vars
      obtain ⟨sameLeaf, sameCount⟩ := ih other
      exact ⟨sameLeaf, congrArg (· + 1) sameCount⟩

theorem SearchPath.leaf_node {m : TrapezoidMap K} {q : Point K} {tie : Node K → Option Nat}
    {start leaf count : Nat} (path : m.SearchPath q tie start leaf count) :
    ∃ c, m.nodes[leaf]? = some (.sink c) := by
  induction path with
  | done stored => exact ⟨_, stored⟩
  | step _ _ _ ih => exact ih

theorem SearchPath.start_node {m : TrapezoidMap K} {q : Point K} {tie : Node K → Option Nat}
    {start leaf count : Nat} (path : m.SearchPath q tie start leaf count) :
    ∃ node, m.nodes[start]? = some node := by
  cases path with
  | done stored => exact ⟨_, stored⟩
  | step stored _ _ => exact ⟨_, stored⟩

/-- Extending the history keeps every decision that has already been stored.
A path in the old history followed by a suffix from its sink gives the
full traversal in the new history. -/
theorem SearchPath.append_refinement {m n : TrapezoidMap K} {q : Point K} {tie : Node K → Option Nat}
    (preserves : ∀ (i : CellId) (node : Node K), m.nodes[i]? = some node →
      match node with | .sink _ => True | _ => n.nodes[i]? = some node)
    {start leaf target count extra : Nat} (a : m.SearchPath q tie start leaf count)
    (b : n.SearchPath q tie leaf target extra) : n.SearchPath q tie start target (count + extra) := by
  induction a with
  | done => simpa using b
  | @step id next leaf count node stored routed _ ih =>
    have saved : n.nodes[id]? = some node := by
      cases node with
      | sink => simp [Node.select] at routed
      | y | x => exact preserves id _ stored
    rw [show count + 1 + extra = count + extra + 1 by omega]
    exact SearchPath.step saved routed (ih b)

/-- Refinement factors a new traversal at the sink it previously reached. -/
theorem SearchPath.suffix_of_refinement {m n : TrapezoidMap K} {q : Point K} {tie : Node K → Option Nat}
    (preserves : ∀ (i : CellId) (node : Node K), m.nodes[i]? = some node →
      match node with | .sink _ => True | _ => n.nodes[i]? = some node)
    {start leaf target count total : Nat} (a : m.SearchPath q tie start leaf count)
    (b : n.SearchPath q tie start target total) :
    ∃ extra, n.SearchPath q tie leaf target extra ∧ total = count + extra := by
  induction a generalizing target total with
  | done => exact ⟨total, b, by simp⟩
  | @step id next leaf count node stored routed _ ih =>
    have saved : n.nodes[id]? = some node := by
      cases node with
      | sink => simp [Node.select] at routed
      | y | x => exact preserves id _ stored
    cases b with
    | done atStart =>
      have eq := Option.some.inj (atStart.symm.trans saved)
      simp [← eq, Node.select] at routed
    | step atStart routed' tail =>
      have eq := Option.some.inj (saved.symm.trans atStart)
      subst_vars
      have same := Option.some.inj (routed.symm.trans routed')
      subst_vars
      obtain ⟨extra, suffix, length⟩ := ih tail
      exact ⟨extra, suffix, by omega⟩

/-- A refinement that replaces old sinks by at most one decision with
fresh sink children and keeps all existing decisions intact. -/
structure OneLayer (m n : TrapezoidMap K) : Prop where
  preserves : ∀ (i : CellId) (node : Node K), m.nodes[i]? = some node →
    match node with | .sink _ => True | _ => n.nodes[i]? = some node
  sinks : ∀ (i : CellId) (c : Trapezoid K), m.nodes[i]? = some (.sink c) →
    n.nodes[i]? = some (.sink c) ∨
      ∃ fork, n.nodes[i]? = some fork ∧ ∀ j ∈ fork.children, ∃ d, n.nodes[j]? = some (.sink d)

omit [Ring K] in
theorem OneLayer.refl (m : TrapezoidMap K) : m.OneLayer m where
  preserves i node h := by cases node <;> trivial
  sinks _ _ h := Or.inl h

omit [Ring K] in
theorem OneLayer.has_node {m n : TrapezoidMap K} (update : m.OneLayer n) {i : Nat}
    (old : ∃ node, m.nodes[i]? = some node) : ∃ node, n.nodes[i]? = some node := by
  obtain ⟨node, h⟩ := old
  cases node with
  | sink c => exact (update.sinks i c h).elim (fun saved => ⟨_, saved⟩) (fun ⟨fork, atFork, _⟩ => ⟨fork, atFork⟩)
  | y | x => exact ⟨_, update.preserves i _ h⟩

/-- A successful traversal in the new graph can also be run in the old
graph from an old node, where it stops at the first old sink. -/
theorem OneLayer.pullback {m n : TrapezoidMap K} (update : m.OneLayer n)
    (forward : m.Forward) {q : Point K} {tie : Node K → Option Nat} (validTie : Node.ChildTie tie)
    {start target count : Nat} (path : n.SearchPath q tie start target count)
    (old : ∃ node, m.nodes[start]? = some node) :
    ∃ leaf cost, m.SearchPath q tie start leaf cost := by
  induction path with
  | @done id c stored =>
    obtain ⟨node, actual⟩ := old
    cases node with
    | sink => exact ⟨id, 0, .done actual⟩
    | y | x =>
      have no := Option.some.inj (stored.symm.trans (update.preserves id _ actual))
      cases no
  | @step id next leaf count fork stored routed _ ih =>
    obtain ⟨node, actual⟩ := old
    cases node with
    | sink => exact ⟨id, 0, .done actual⟩
    | y | x =>
      have same := Option.some.inj (stored.symm.trans (update.preserves id _ actual))
      subst fork
      have nextIn := (forward actual next (Node.select_child _ q validTie routed)).2
      obtain ⟨endId, cost, earlier⟩ := ih ⟨m.nodes[next], Array.getElem?_eq_getElem nextIn⟩
      exact ⟨endId, cost + 1, .step actual routed earlier⟩

theorem OneLayer.comparisons_le {m n : TrapezoidMap K} (update : m.OneLayer n)
    {q : Point K} {tie : Node K → Option Nat} (validTie : Node.ChildTie tie)
    {start leaf target before after : Nat} (old : m.SearchPath q tie start leaf before)
    (new : n.SearchPath q tie start target after) : before ≤ after ∧ after ≤ before + 1 := by
  obtain ⟨extra, path, eq⟩ := old.suffix_of_refinement update.preserves new
  obtain ⟨c, stored⟩ := old.leaf_node
  have one : extra ≤ 1 := by
    rcases update.sinks leaf c stored with saved | ⟨fork, replaced, children⟩
    · have exactZero := (path.unique (.done saved)).2
      omega
    · cases path with
      | done => omega
      | @step id next finish count node atRoot routed tail =>
        have same := Option.some.inj (atRoot.symm.trans replaced)
        subst node
        obtain ⟨d, child⟩ := children next (Node.select_child _ q validTie routed)
        have exactZero := (tail.unique (.done child)).2
        omega
  omega

/-- If the original sink survives unchanged, refinement adds no decisions. -/
theorem SearchPath.comparisons_eq_of_retained_sink {m n : TrapezoidMap K}
    (preserves : ∀ (i : CellId) (node : Node K), m.nodes[i]? = some node →
      match node with | .sink _ => True | _ => n.nodes[i]? = some node)
    {q : Point K} {tie : Node K → Option Nat} {start leaf target before after : Nat} {c : Trapezoid K}
    (old : m.SearchPath q tie start leaf before) (new : n.SearchPath q tie start target after)
    (saved : n.nodes[leaf]? = some (.sink c)) : after = before := by
  obtain ⟨extra, path, eq⟩ := old.suffix_of_refinement preserves new
  have exactZero := (path.unique (.done saved)).2
  omega

/-- Execute the same history traversal, recording the number of internal
decisions. Each decision runs a constant-size predicate. A sink contributes
one node read and no decision. -/
def walkCount (m : TrapezoidMap K) (q : Point K) (tie : Node K → Option Nat)
    (id : CellId) : Nat → Option (CellId × Nat)
  | 0 => none
  | fuel + 1 =>
    match m.nodes[id]? with
    | none => none
    | some (.sink _) => some (id, 0)
    | some node => (node.select q tie some).bind fun next =>
        (walkCount m q tie next fuel).map fun (leaf, steps) => (leaf, steps + 1)

/-- Erasing the counter leaves the original evaluator, even on failed searches. -/
@[simp] theorem walkCount_result (m : TrapezoidMap K) (q : Point K) (tie : Node K → Option Nat)
    (id fuel : Nat) : (m.walkCount q tie id fuel).map Prod.fst = m.walk q tie id fuel := by
  induction fuel generalizing id with
  | zero => rfl
  | succ fuel ih =>
    cases atNode : m.nodes[id]? with
    | none => simp [walkCount, walk, atNode]
    | some node =>
      rw [m.walk_at_node q tie atNode]
      have traverse : ((node.select q tie some).bind (fun next =>
          (m.walkCount q tie next fuel).map (fun (leaf, steps) => (leaf, steps + 1)))).map Prod.fst =
          (node.select q tie some).bind (fun next => m.walk q tie next fuel) := by
        cases selected : node.select q tie some with
        | none => simp
        | some next =>
          simp only [Option.bind_some]
          rw [← ih next]
          cases m.walkCount q tie next fuel <;> rfl
      cases node with
      | sink => simp [walkCount, atNode]
      | y | x => simpa only [walkCount, atNode] using traverse

theorem SearchPath.walkCount_eq {m : TrapezoidMap K} {q : Point K} {tie : Node K → Option Nat}
    {start leaf count fuel : Nat} (path : m.SearchPath q tie start leaf count) (enough : count < fuel) :
    m.walkCount q tie start fuel = some (leaf, count) := by
  induction path generalizing fuel with
  | done stored =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [walkCount, stored]
  | @step id next leaf count node stored routed _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have tail := ih (fuel := fuel) (by omega)
      cases node with
      | sink => simp [Node.select] at routed
      | y | x => simp [walkCount, stored, routed, tail]

theorem SearchPath.of_walkCount {m : TrapezoidMap K} {q : Point K} {tie : Node K → Option Nat}
    {start leaf count fuel : Nat} (measured : m.walkCount q tie start fuel = some (leaf, count)) :
    m.SearchPath q tie start leaf count := by
  induction fuel generalizing start count with
  | zero => simp [walkCount] at measured
  | succ fuel ih =>
    cases stored : m.nodes[start]? with
    | none => simp [walkCount, stored] at measured
    | some node =>
      have stepCase (h : (node.select q tie some).bind (fun next =>
          (m.walkCount q tie next fuel).map fun (i, c) => (i, c + 1)) = some (leaf, count)) :
          m.SearchPath q tie start leaf count := by
        obtain ⟨next, selected, tail⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨target, cost⟩, ran, eq⟩ := Option.map_eq_some_iff.mp tail
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact .step stored selected (ih ran)
      cases node with
      | sink c =>
        have eq : (start, 0) = (leaf, count) := Option.some.inj (by simpa [walkCount, stored] using measured)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact .done stored
      | y | x => exact stepCase (by simpa only [walkCount, stored] using measured)

theorem SearchPath.fits {m : TrapezoidMap K} {q : Point K} {tie : Node K → Option Nat}
    (forward : m.Forward) (validTie : Node.ChildTie tie) {start leaf count : Nat}
    (path : m.SearchPath q tie start leaf count) : start + count < m.nodes.size := by
  induction path with
  | done stored => simpa using (Array.getElem?_eq_some_iff.mp stored).1
  | @step id next leaf count node stored routed _ ih =>
    have increase := (forward stored next (Node.select_child _ q validTie routed)).1
    omega

/-- An old directional search result remains a valid entry point whenever
the history keeps its internal decisions. -/
theorem locateAlongFrom_cached {m n : TrapezoidMap K}
    (preserves : ∀ (i : CellId) (node : Node K), m.nodes[i]? = some node →
      match node with | .sink _ => True | _ => n.nodes[i]? = some node)
    (forward : n.Forward) {q d : Point K} {start cached target : CellId}
    (old : m.locateAlongFrom start q d = some cached)
    (new : n.locateAlongFrom start q d = some target) :
    n.locateAlongFrom cached q d = some target := by
  obtain ⟨_, a⟩ := SearchPath.of_walk old
  obtain ⟨_, b⟩ := SearchPath.of_walk new
  obtain ⟨_, suffix, _⟩ := a.suffix_of_refinement preserves b
  exact suffix.walk (by have h := suffix.fits forward (Node.tieAlong_child d); omega)

/-- A cached search pays exactly the decisions appended since the old
root traversal reached its saved sink. -/
theorem walkCount_cached {m n : TrapezoidMap K}
    (preserves : ∀ (i : CellId) (node : Node K), m.nodes[i]? = some node →
      match node with | .sink _ => True | _ => n.nodes[i]? = some node)
    (forward : n.Forward) {q : Point K} {tie : Node K → Option Nat} (validTie : Node.ChildTie tie)
    {start cached target before after : Nat}
    (old : m.walkCount q tie start m.nodes.size = some (cached, before))
    (new : n.walkCount q tie start n.nodes.size = some (target, after)) :
    before ≤ after ∧ n.walkCount q tie cached n.nodes.size = some (target, after - before) := by
  obtain ⟨extra, suffix, eq⟩ :=
    (SearchPath.of_walkCount old).suffix_of_refinement preserves (SearchPath.of_walkCount new)
  have fits := suffix.fits forward validTie
  have diff : after - before = extra := by omega
  exact ⟨by omega, diff.symm ▸ suffix.walkCount_eq (by omega)⟩

section Directional

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A successful directional traversal and sufficiently nearby ordinary
traversals have the same sequence of nodes and the same comparison count. -/
theorem SearchPath.eventually_up {m : TrapezoidMap F} {q d : Point F} (dy : d.y ≠ 0)
    {start leaf count : Nat} (path : m.SearchPath q (Node.tieAlong d) start leaf count) :
    ∃ δ : F, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → m.SearchPath (q.advance d ε) Node.tieUp start leaf count := by
  induction path with
  | done stored => exact ⟨1, zero_lt_one, fun _ _ _ => .done stored⟩
  | @step id next leaf count node stored routed _ ih =>
    obtain ⟨a, ha, first⟩ := node.select_eventually q d Node.tieUp (fun _ _ _ => rfl)
      (fun h => (dy h).elim)
    obtain ⟨b, hb, rest⟩ := ih
    refine ⟨min a b, lt_min ha hb, fun ε he small => .step stored ?_ (rest ε he (lt_min_iff.mp small).2)⟩
    exact (first ε he (lt_min_iff.mp small).1).trans routed

/-- A successful upper-tie path can also be followed with a vertically
upward direction. Its visited segment decisions already have strict sign. -/
theorem SearchPath.as_upward {m : TrapezoidMap F} {q : Point F} {start leaf count : Nat}
    (path : m.SearchPath q Node.tieUp start leaf count) :
    m.SearchPath q (Node.tieAlong ⟨0, 1⟩) start leaf count := by
  induction path with
  | done stored => exact .done stored
  | @step id next leaf count node stored routed _ ih =>
    refine .step stored ?_ ih
    cases node with
    | sink => simp [Node.select] at routed
    | y h below above =>
      simpa [Node.select, Node.tieAlong, Node.tieUp, zero_lt_one, not_lt_of_ge (zero_le_one : (0 : F) ≤ 1)]
        using routed
    | x s left right =>
      by_cases positive : 0 < s.orient q
      · simpa [Node.select, positive] using routed
      · by_cases negative : s.orient q < 0
        · simpa [Node.select, positive, negative] using routed
        · simp [Node.select, positive, negative, Node.tieUp] at routed

end Directional

end TrapezoidMap
end Seidel
