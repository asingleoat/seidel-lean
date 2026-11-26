import Seidel.IndexedMap
import Seidel.SearchUpdates

namespace Seidel.Polygon.IndexedMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {P : Polygon K}

/-- A hint remembers the result of a directional query at an earlier phase.
The internal decisions along that query are still present. -/
def DirectionalHint (m : P.IndexedMap) (q d : Point K) (id : CellId) : Prop :=
  ∃ old : TrapezoidMap K, old.locateAlongFrom 0 q d = some id ∧
    ∀ (j : CellId) (node : Node K), old.nodes[j]? = some node →
      match node with | .sink _ => True | _ => m.map.history.nodes[j]? = some node

omit [IsStrictOrderedRing K] in
theorem DirectionalHint.now {m : P.IndexedMap} {q d : Point K} {id : CellId}
    (ran : m.map.history.locateAlongFrom 0 q d = some id) : m.DirectionalHint q d id := by
  refine ⟨m.map.history, ran, ?_⟩
  intro j node h
  cases node <;> trivial

omit [IsStrictOrderedRing K] in
theorem DirectionalHint.extend {m n : P.IndexedMap} {q d : Point K} {id : CellId}
    (hint : m.DirectionalHint q d id)
    (preserves : ∀ (j : CellId) (node : Node K), m.map.history.nodes[j]? = some node →
      match node with | .sink _ => True | _ => n.map.history.nodes[j]? = some node) :
    n.DirectionalHint q d id := by
  obtain ⟨old, ran, saved⟩ := hint
  refine ⟨old, ran, ?_⟩
  intro j node h
  cases node with
  | sink => trivial
  | y | x => exact preserves j _ (saved j _ h)

omit [IsStrictOrderedRing K] in
theorem DirectionalHint.resolve {m : P.IndexedMap} {q d : Point K} {id leaf : CellId}
    (hint : m.DirectionalHint q d id) (forward : m.map.history.Forward)
    (root : m.map.history.locateAlongFrom 0 q d = some leaf) :
    m.map.history.locateAlongFrom id q d = some leaf := by
  obtain ⟨_, ran, saved⟩ := hint
  exact TrapezoidMap.locateAlongFrom_cached saved forward ran root

/-- Both cached endpoint stages produce the same intermediate states and
thread entry as the root searches. The lower hint survives a fresh upper wall. -/
theorem prepareEndpoints_eq_root {m : P.IndexedMap} {edges : List (Segment K)}
    (verified : m.Verified) (base : m.map.CorrectPrefix edges) (i : P.Index)
    (freshEdge : P.edge i ∉ edges) (nc : NonCrossingPrefix (P.edge i :: edges))
    (heights : DistinctVertexHeights (P.edge i :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges (P.edge i).upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges (P.edge i).lower)
    {upperStart lowerStart : CellId}
    (upperHint : m.DirectionalHint (P.edge i).upper
      ⟨-(P.edge i).direction.x, -(P.edge i).direction.y⟩ upperStart)
    (lowerHint : m.DirectionalHint (P.edge i).lower (P.edge i).direction lowerStart) :
    m.prepareUpper i upperStart upperNew = m.prepareUpper i 0 upperNew ∧
      ∀ upper, m.prepareUpper i 0 upperNew = some upper →
        upper.prepareLower i lowerStart lowerNew = upper.prepareLower i 0 lowerNew := by
  let s := P.edge i
  have disjoint (t : Segment K) (mem : t ∈ edges) : s.NonCrossing t :=
    nc (P.edge i) (by simp) t (by simp [mem]) (fun eq => freshEdge (eq.symm ▸ mem))
  obtain ⟨uRaw, rawUpper, upperStage⟩ := LinkedMap.prepareUpper_spec base nc heights upperFlag
  obtain ⟨u, upper, uMap, _⟩ := prepareUpper_verified verified base.aligned rawUpper
  have upperAgree : m.prepareUpper i upperStart upperNew = some u := by
    cases upperNew with
    | false => exact upper
    | true =>
      let down : Point K := ⟨-s.direction.x, -s.direction.y⟩
      change (m.map.history.locateAlongFrom 0 s.upper down >>= (m.openWall · (P.endpointIds i).2)) = some u at upper
      obtain ⟨leaf, root, split⟩ := Option.bind_eq_some_iff.mp upper
      have cached := upperHint.resolve base.historyForward root
      exact Option.bind_eq_some_iff.mpr ⟨leaf, cached, split⟩
  have preserves := (LinkedMap.prepareUpper_oneLayer base nc heights upperFlag rawUpper).preserves
  rw [← uMap] at preserves upperStage
  obtain ⟨_, _, _, _, rawLower, _, _, _, _, _⟩ :=
    LinkedMap.prepareLower_spec upperStage nc disjoint heights lowerFlag
  have rootSome : ∃ leaf, u.map.history.locateAlongFrom 0 s.lower s.direction = some leaf := by
    cases look : u.map.history.locateAlongFrom 0 s.lower s.direction with
    | none => simp [LinkedMap.prepareLower, s, look, Option.bind] at rawLower
    | some leaf => exact ⟨leaf, rfl⟩
  obtain ⟨_, root⟩ := rootSome
  have cached := (lowerHint.extend (n := u) preserves).resolve upperStage.historyForward root
  dsimp only [s] at root
  have lowerAgree : u.prepareLower i lowerStart lowerNew = u.prepareLower i 0 lowerNew := by
    simp [prepareLower, root, cached]
  exact ⟨upperAgree.trans upper.symm, fun _ h => (Option.some.inj (upper.symm.trans h)) ▸ lowerAgree⟩

/-- Valid phase hints yield the same indexed insertion as root searches. -/
theorem insertFrom_eq_root {m : P.IndexedMap} {edges : List (Segment K)}
    (verified : m.Verified) (base : m.map.CorrectPrefix edges) (i : P.Index)
    (freshEdge : P.edge i ∉ edges) (nc : NonCrossingPrefix (P.edge i :: edges))
    (heights : DistinctVertexHeights (P.edge i :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges (P.edge i).upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges (P.edge i).lower)
    {upperStart lowerStart : CellId}
    (upperHint : m.DirectionalHint (P.edge i).upper
      ⟨-(P.edge i).direction.x, -(P.edge i).direction.y⟩ upperStart)
    (lowerHint : m.DirectionalHint (P.edge i).lower (P.edge i).direction lowerStart) :
    m.insertFrom i upperStart lowerStart upperNew lowerNew = m.insertFrom i 0 0 upperNew lowerNew := by
  obtain ⟨sameUpper, sameLower⟩ := prepareEndpoints_eq_root verified base i freshEdge nc heights
    upperFlag lowerFlag upperHint lowerHint
  unfold insertFrom
  rw [sameUpper]
  cases done : m.prepareUpper i 0 upperNew with
  | none => rfl
  | some upper => simp [sameLower upper done, Option.bind]

/-- Inserting from valid endpoint hints preserves the geometric map, the
original-index metadata, and the validity of any other cached endpoint. -/
theorem insertFrom_cached_verified {m : P.IndexedMap} {edges : List (Segment K)}
    (verified : m.Verified) (base : m.map.CorrectPrefix edges) (i : P.Index)
    (freshEdge : P.edge i ∉ edges) (nc : NonCrossingPrefix (P.edge i :: edges))
    (heights : DistinctVertexHeights (P.edge i :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges (P.edge i).upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges (P.edge i).lower)
    {upperStart lowerStart : CellId}
    (upperHint : m.DirectionalHint (P.edge i).upper
      ⟨-(P.edge i).direction.x, -(P.edge i).direction.y⟩ upperStart)
    (lowerHint : m.DirectionalHint (P.edge i).lower (P.edge i).direction lowerStart) :
    ∃ n, m.insertFrom i upperStart lowerStart upperNew lowerNew = some n ∧ n.Verified ∧
      n.map.CorrectPrefix (P.edge i :: edges) ∧
      ∀ {q d id}, m.DirectionalHint q d id → n.DirectionalHint q d id := by
  rw [insertFrom_eq_root verified base i freshEdge nc heights upperFlag lowerFlag upperHint lowerHint]
  obtain ⟨n, ran, raw, recorded, good⟩ := insert_verified verified base i freshEdge nc heights upperFlag lowerFlag
  exact ⟨n, ran, recorded, good,
    fun hint => hint.extend (LinkedMap.insert_preserves_decisions base freshEdge nc heights upperFlag lowerFlag raw)⟩

end Seidel.Polygon.IndexedMap
