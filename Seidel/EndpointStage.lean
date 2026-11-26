import Seidel.FreshWall
import Seidel.ThreadProgress
import Seidel.WallHistory
import Seidel.WallSplitNeighbors

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The original clipped walls, plus the extensions of the endpoints that
have been handled so far. A reused endpoint contributes its existing wall. -/
def EndpointBoundary (edges : List (Segment K)) (opened : List (Point K)) (q : Point K) : Prop :=
  OnMapBoundary edges q ∨ ∃ p ∈ opened, OnExtension edges p q

namespace LinkedMap

/-- Invariants while opening fresh endpoint walls and leaving shared ones in place. -/
structure EndpointStage (m : LinkedMap K) (edges : List (Segment K)) (opened : List (Point K)) : Prop where
  realizes : m.history.RealizesBoundary (EndpointBoundary edges opened)
  bounds : ∀ {id c}, m.history.cell? id = some c →
    c.BoundsFrom edges (fun p => IsVertex edges p ∨ p ∈ opened)
  neighbors : m.NeighborsCorrect
  aligned : m.links.size = m.history.nodes.size
  locates : m.history.Locates
  weakLocates : m.history.WeakLocates edges
  historyForward : m.history.Forward

theorem empty_endpointStage : (empty : LinkedMap K).EndpointStage [] [] := by
  have noNeighbors (a b : CellId) : ¬ (empty : LinkedMap K).IsAboveNeighbor a b := by
    rintro ⟨c, d, live, _, p, hp, _⟩
    obtain ⟨_, rfl⟩ := TrapezoidMap.empty_cell_cases live
    contradiction
  refine ⟨TrapezoidMap.empty_realizes.congr (fun q => ?_), ?_, ?_, rfl, ?_, ?_, TrapezoidMap.empty_forward⟩
  · simp [EndpointBoundary]
  · intro id c live
    obtain ⟨_, rfl⟩ := TrapezoidMap.empty_cell_cases live
    constructor <;> rintro _ (h | h) <;> contradiction
  · rintro id ⟨c, live⟩
    obtain ⟨rfl, _⟩ := TrapezoidMap.empty_cell_cases live
    exact ⟨{}, rfl, by simp, by simp, by simp, by simp,
      fun b => by simp [noNeighbors], fun a => by simp [noNeighbors]⟩
  · rintro q id ⟨c, live, _⟩
    obtain ⟨rfl, _⟩ := TrapezoidMap.empty_cell_cases live
    rfl
  · exact fun q _ => ⟨0, {}, rfl, rfl, trivial, trivial, trivial, trivial⟩

omit [IsStrictOrderedRing K] in
private theorem endpointBoundary_cons {edges : List (Segment K)} {opened : List (Point K)}
    (p q : Point K) : EndpointBoundary edges (p :: opened) q ↔
      EndpointBoundary edges opened q ∨ OnExtension edges p q := by
  unfold EndpointBoundary
  simp only [List.mem_cons]
  constructor
  · rintro (old | ⟨v, rfl | mem, ext⟩)
    · exact Or.inl (Or.inl old)
    · exact Or.inr ext
    · exact Or.inl (Or.inr ⟨v, mem, ext⟩)
  · rintro ((old | ⟨v, mem, ext⟩) | ext)
    · exact Or.inl old
    · exact Or.inr ⟨v, Or.inr mem, ext⟩
    · exact Or.inr ⟨p, Or.inl rfl, ext⟩

/-- Opening a wall at a fresh height preserves the endpoint-stage invariants. -/
theorem EndpointStage.open_wall {m n : LinkedMap K} {edges : List (Segment K)}
    {opened : List (Point K)} (stage : m.EndpointStage edges opened)
    {id : CellId} {c : Trapezoid K} (hc : m.history.cell? id = some c)
    {p : Point K} (inside : c.Interior p)
    (fresh : ∀ v, IsVertex edges v ∨ v ∈ opened → v.y ≠ p.y)
    (split : m.openWall id p = some n) : n.EndpointStage edges (p :: opened) := by
  have atHeight (q : Point K) (level : q.y = p.y) :
      EndpointBoundary edges opened q ↔ ∃ t ∈ edges, t.OnSegment q := by
    constructor
    · rintro (old | ⟨v, hv, wall⟩)
      · rcases (onMapBoundary_iff_vertices edges q).mp old with hit | ⟨v, hv, wall⟩
        · exact hit
        · exact (fresh v (Or.inl hv) (wall.1.symm.trans level)).elim
      · exact (fresh v (Or.inr hv) (wall.1.symm.trans level)).elim
    · exact fun hit => Or.inl (Or.inl hit)
  have noBounds (i : CellId) (d : Trapezoid K) (hd : m.history.cell? i = some d) :
      d.top ≠ some p ∧ d.bottom ≠ some p :=
    ⟨fun ht => fresh p ((stage.bounds hd).wall p (Or.inr ht)) rfl,
      fun hb => fresh p ((stage.bounds hd).wall p (Or.inl hb)) rfl⟩
  refine ⟨?_, ?_, openWall_neighborsCorrect stage.aligned hc inside noBounds stage.neighbors split,
    openWall_aligned split, openWall_locates stage.aligned hc inside split stage.locates,
    openWall_weakLocates stage.aligned hc inside split stage.weakLocates,
    openWall_forward stage.aligned hc split stage.historyForward⟩
  · exact (openWall_realizesBoundary stage.realizes
      (TrapezoidMap.Locates.unique (m := m.history) stage.locates)
      stage.aligned hc inside atHeight split).congr (fun q => (endpointBoundary_cons p q).symm)
  · intro j d hd
    let extend : ∀ v, IsVertex edges v ∨ v ∈ opened → IsVertex edges v ∨ v ∈ p :: opened :=
      fun _ hv => hv.imp (fun h => h) (List.mem_cons_of_mem p)
    obtain ⟨lo, hi⟩ := ((stage.bounds hc).mono_vertices extend).split inside
      (Or.inr List.mem_cons_self)
    rw [openWall_cells stage.aligned hc split] at hd
    split_ifs at hd
    · have e := Option.some.inj hd
      subst d
      exact hi
    · have e := Option.some.inj hd
      subst d
      exact lo
    · exact (stage.bounds hd).mono_vertices extend

omit [IsStrictOrderedRing K] in
/-- Processing a previously inserted endpoint adds a redundant extension to
its geometric specification and leaves the executable structure unchanged. -/
theorem EndpointStage.reuse {m : LinkedMap K} {edges : List (Segment K)}
    {opened : List (Point K)} (stage : m.EndpointStage edges opened)
    {p : Point K} (old : IsVertex edges p) : m.EndpointStage edges (p :: opened) := by
  refine ⟨stage.realizes.congr (fun q => ?_), fun hc => (stage.bounds hc).mono_vertices
    (fun _ h => h.imp id (List.mem_cons_of_mem _)), stage.neighbors, stage.aligned, stage.locates,
    stage.weakLocates, stage.historyForward⟩
  rw [endpointBoundary_cons]
  refine ⟨Or.inl, fun h => h.elim id (fun wall => ?_)⟩
  exact Or.inl ((onMapBoundary_iff_vertices edges q).mpr (Or.inr ⟨p, old, wall⟩))

omit [IsStrictOrderedRing K] in
/-- Processing both endpoint walls produces the geometric invariant needed
by `findThreadFrom`. -/
theorem EndpointStage.prepared {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (stage : m.EndpointStage edges [s.lower, s.upper]) : m.PreparedGeometry edges s := by
  have vertex (p : Point K) : IsVertex edges p ∨ p ∈ [s.lower, s.upper] ↔ IsVertex (s :: edges) p := by
    simp only [isVertex_cons, List.mem_cons, List.not_mem_nil, or_false]
    exact or_left_comm.trans (or_congr_right or_comm)
  refine ⟨stage.realizes.congr (fun q => ?_),
    fun hc => (stage.bounds hc).mono_vertices (fun p => (vertex p).mp), stage.neighbors⟩
  simp only [EndpointBoundary, onMapBoundary_iff_vertices, BeforeCutBoundary, ← vertex]
  constructor
  · rintro ((hit | ⟨p, old, wall⟩) | ⟨p, newWall, wall⟩)
    · exact Or.inl hit
    · exact Or.inr ⟨p, Or.inl old, wall⟩
    · exact Or.inr ⟨p, Or.inr newWall, wall⟩
  · rintro (hit | ⟨p, old | newWall, wall⟩)
    · exact Or.inl (Or.inl hit)
    · exact Or.inl (Or.inr ⟨p, old, wall⟩)
    · exact Or.inr ⟨p, newWall, wall⟩

/-- A fresh endpoint can be found by its directional root query. The
computed `openWall` establishes the next endpoint stage. -/
theorem EndpointStage.open_fresh_endpoint {m : LinkedMap K} {edges : List (Segment K)}
    {opened : List (Point K)} (stage : m.EndpointStage edges opened) {s : Segment K}
    (noncrossing : NonCrossingPrefix (s :: edges)) (heights : DistinctVertexHeights (s :: edges))
    {p d : Point K} (endpoint : p = s.lower ∨ p = s.upper) (fresh : ¬ IsVertex edges p)
    (newHeight : ∀ q ∈ opened, q.y ≠ p.y) (nonhorizontal : d.y ≠ 0) :
    ∃ id cell next, m.history.cell? id = some cell ∧ cell.Interior p ∧
      m.history.locateAlongFrom 0 p d = some id ∧ m.openWall id p = some next ∧
      next.EndpointStage edges (p :: opened) := by
  have hv : IsVertex (s :: edges) p := ⟨s, by simp, endpoint⟩
  have unusedHeight (v : Point K) (member : IsVertex edges v ∨ v ∈ opened) : v.y ≠ p.y := by
    rcases member with old | opened
    · intro level
      have eq := heights v p ((isVertex_cons edges s v).mpr (Or.inr (Or.inr old))) hv level
      exact fresh (eq ▸ old)
    · exact newHeight v opened
  have off : ¬ EndpointBoundary edges opened p := by
    rintro (old | ⟨q, hq, wall⟩)
    · exact fresh_endpoint_offBoundary noncrossing heights endpoint fresh old
    · exact newHeight q hq wall.1.symm
  obtain ⟨id, cell, live, inside⟩ := stage.realizes.covers p off
  obtain ⟨r, hr, stays⟩ := cell.interior_stays_along p d inside
  have located := TrapezoidMap.Locates.locateAlong_of_ray stage.locates nonhorizontal hr
    (fun ε he smaller => ⟨cell, live, stays ε he smaller⟩)
  obtain ⟨next, opened, _, _⟩ := openWall_at_live live stage.aligned p
  exact ⟨id, cell, next, live, inside, located, opened, stage.open_wall live inside unusedHeight opened⟩

end LinkedMap
end Seidel
