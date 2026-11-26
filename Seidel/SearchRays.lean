import Seidel.SearchExpectation

namespace Seidel

open scoped BigOperators

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem uniformly_short {α : Type} (xs : List α) (holds : α → K → Prop)
    (each : ∀ x ∈ xs, ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → holds x ε) :
    ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ∀ x ∈ xs, holds x ε := by
  induction xs with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha, atX⟩ := each x (by simp)
    obtain ⟨b, hb, rest⟩ := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    refine ⟨min a b, lt_min ha hb, fun ε he hε y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | inTail
    · exact atX ε he (lt_min_iff.mp hε).1
    · exact rest ε he (lt_min_iff.mp hε).2 y inTail

private theorem short_ray_avoids_height (q d : Point K) (nonhorizontal : d.y ≠ 0) (y : K) :
    ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → (q.advance d ε).y ≠ y := by
  obtain ⟨δ, hδ, sign⟩ := affine_sign_eventually (q.y - y) d.y
  refine ⟨δ, hδ, fun ε he small equality => ?_⟩
  have zero : q.y - y + ε * d.y = 0 := by
    have atY : q.y + ε * d.y = y := equality
    rw [← add_sub_right_comm, atY, sub_self]
  rcases lt_trichotomy (q.y - y) 0 with less | equal | greater
  · exact ((sign ε he small).2.mpr (Or.inl less)).ne zero
  · rcases lt_or_gt_of_ne nonhorizontal with down | up
    · exact ((sign ε he small).2.mpr (Or.inr ⟨equal, down⟩)).ne zero
    · exact ((sign ε he small).1.mpr (Or.inr ⟨equal, up⟩)).ne' zero
  · exact ((sign ε he small).1.mpr (Or.inl greater)).ne' zero

/-- A short nonhorizontal ray that avoids the input edges can be shortened
to avoid the wall heights of every prefix simultaneously. -/
theorem short_ray_off_all_prefixes (edges : Finset (Segment K)) (q d : Point K) (nonhorizontal : d.y ≠ 0)
    (clear : ∃ δ : K, 0 < δ ∧
      ∀ ε, 0 < ε → ε < δ → ∀ s ∈ edges, ¬ s.OnSegment (q.advance d ε)) :
    ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ∀ s ⊆ edges, ¬ OnMapBoundary s.toList (q.advance d ε) := by
  let ys := edges.toList.flatMap (fun s => [s.lower.y, s.upper.y])
  obtain ⟨a, ha, avoid⟩ := uniformly_short ys (fun y ε => (q.advance d ε).y ≠ y)
    (fun y _ => short_ray_avoids_height q d nonhorizontal y)
  obtain ⟨b, hb, avoidEdges⟩ := clear
  refine ⟨min a b, lt_min ha hb, fun ε he small subset within atBoundary => ?_⟩
  rcases (onMapBoundary_iff_vertices ..).mp atBoundary with ⟨s, mem, hit⟩ | ⟨p, vertex, extension⟩
  · exact avoidEdges ε he (lt_min_iff.mp small).2 s (within (Finset.mem_toList.mp mem)) hit
  · obtain ⟨s, mem, endpoint⟩ := vertex
    have yIn : p.y ∈ ys := List.mem_flatMap.mpr
      ⟨s, Finset.mem_toList.mpr (within (Finset.mem_toList.mp mem)), by rcases endpoint with rfl | rfl <;> simp⟩
    exact avoid ε he (lt_min_iff.mp small).1 p.y yIn extension.1

/-- Points off the closed segments admit a short ray clear of those
segments. The same radius serves every subset of the fixed input. -/
theorem short_ray_off_segments (edges : Finset (Segment K)) (q d : Point K)
    (off : ∀ s ∈ edges, ¬ s.OnSegment q) :
    ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ∀ s ∈ edges, ¬ s.OnSegment (q.advance d ε) := by
  have stable (s : Segment K) (away : ¬ s.OnSegment q) :
      ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ¬ s.OnSegment (q.advance d ε) := by
    by_cases lo : q.y < s.lower.y
    · obtain ⟨δ, hδ, sign⟩ := affine_sign_eventually (q.y - s.lower.y) d.y
      refine ⟨δ, hδ, fun ε he hε hit => ?_⟩
      have still := (sign ε he hε).2.mpr (Or.inl (sub_neg.mpr lo))
      have shifted : (q.advance d ε).y < s.lower.y := by
        apply sub_neg.mp
        change q.y + ε*d.y - s.lower.y < 0
        rwa [add_sub_right_comm]
      exact shifted.not_ge hit.1
    by_cases hi : s.upper.y < q.y
    · obtain ⟨δ, hδ, sign⟩ := affine_sign_eventually (q.y - s.upper.y) d.y
      refine ⟨δ, hδ, fun ε he hε hit => ?_⟩
      have still := (sign ε he hε).1.mpr (Or.inl (sub_pos.mpr hi))
      have shifted : s.upper.y < (q.advance d ε).y := by
        apply sub_pos.mp
        change 0 < q.y + ε*d.y - s.upper.y
        rwa [add_sub_right_comm]
      exact shifted.not_ge hit.2.1
    · have notZero : s.orient q ≠ 0 := fun eq =>
        away ⟨le_of_not_gt lo, le_of_not_gt hi, (s.orient_zero_iff q).mp eq⟩
      obtain ⟨δ, hδ, sign⟩ := affine_sign_eventually (s.orient q) (s.orientDir d)
      refine ⟨δ, hδ, fun ε he hε hit => ?_⟩
      have zero := (s.orient_zero_iff _).mpr hit.2.2
      rw [s.orient_advance] at zero
      rcases lt_or_gt_of_ne notZero with less | greater
      · exact ((sign ε he hε).2.mpr (Or.inl less)).ne zero
      · exact ((sign ε he hε).1.mpr (Or.inl greater)).ne' zero
  simpa only [Finset.mem_toList] using uniformly_short edges.toList (fun s ε => ¬ s.OnSegment (q.advance d ε))
    (fun s mem => stable s (off s (Finset.mem_toList.mp mem)))

/-- Outgoing rays along a noninserted edge immediately enter its relative
interior. Therefore they avoid every earlier noncrossing edge, even if
the starting vertex is shared. -/
theorem Segment.outgoing_rays_clear (s : Segment K) (edges : Finset (Segment K))
    (disjoint : ∀ t ∈ edges, s.NonCrossing t) :
    (∀ ε : K, 0 < ε → ε < 1 → ∀ t ∈ edges, ¬ t.OnSegment (s.lower.advance s.direction ε)) ∧
    (∀ ε : K, 0 < ε → ε < 1 → ∀ t ∈ edges,
      ¬ t.OnSegment (s.upper.advance ⟨-s.direction.x, -s.direction.y⟩ ε)) := by
  have up : 0 < s.direction.y := sub_pos.mpr s.lower_lt_upper
  have dy : s.upper.y - s.lower.y = s.direction.y := rfl
  have excludes (y : K) (inRange : s.StrictHeight y) (t : Segment K) (mem : t ∈ edges) :
      ¬ t.OnSegment (s.pointAt y) := by
    intro hit
    have on : s.OnSegment (s.pointAt y) := (s.onSegment_pointAt y).mpr ⟨inRange.1.le, inRange.2.le⟩
    rcases (disjoint t mem _ on hit).1 with lo | hi
    · exact inRange.1.ne' ((congrArg (fun p : Point K => p.y) lo) : y = s.lower.y)
    · exact inRange.2.ne ((congrArg (fun p : Point K => p.y) hi) : y = s.upper.y)
  constructor
  · intro ε he small t mem
    rw [← s.pointAt_lower, ← s.pointAt_advance_direction]
    have upper := (mul_lt_mul_of_pos_right small up)
    have lower := mul_pos he up
    apply excludes _ _ t mem
    change s.lower.y < s.lower.y + ε * s.direction.y ∧ s.lower.y + ε * s.direction.y < s.upper.y
    have cap : ε * s.direction.y < s.upper.y - s.lower.y := by simpa only [one_mul, dy] using upper
    exact ⟨lt_add_of_pos_right _ lower, by simpa only [add_comm] using lt_sub_iff_add_lt.mp cap⟩
  · intro ε he small t mem
    have neg : s.upper.advance ⟨-s.direction.x, -s.direction.y⟩ ε =
        s.upper.advance s.direction (-ε) := by
      simp [Point.advance, neg_mul, mul_neg]
    rw [neg, ← s.pointAt_upper, ← s.pointAt_advance_direction]
    have upper := (mul_lt_mul_of_pos_right small up)
    have lower := mul_pos he up
    apply excludes _ _ t mem
    change s.lower.y < s.upper.y + -ε * s.direction.y ∧ s.upper.y + -ε * s.direction.y < s.upper.y
    have cap : ε * s.direction.y < s.upper.y - s.lower.y := by simpa only [one_mul, dy] using upper
    rw [neg_mul, ← sub_eq_add_neg]
    exact ⟨lt_sub_iff_add_lt.mpr (by simpa only [add_comm] using lt_sub_iff_add_lt.mp cap), sub_lt_self _ lower⟩

namespace LinkedMap

/-- Count the successful decisions of a directional query. -/
def rootDirectionalComparisons (q d : Point K) (commands : List (Insertion K)) : Option Nat :=
  (LinkedMap.empty.insertAll commands).bind fun m =>
    (m.history.walkCount q (Node.tieAlong d) 0 m.history.nodes.size).map Prod.snd

private theorem build_annotated_order {edges : Finset (Segment K)} {order : List (Segment K)}
    (perm : order.Perm edges.toList) (nc : NonCrossingPrefix edges.toList)
    (heights : DistinctVertexHeights edges.toList) {commands : List (Insertion K)}
    (matching : commands.map (·.edge) = order.reverse) (flags : Insertion.CorrectFlags [] commands) :
    ∃ m : LinkedMap K, (empty : LinkedMap K).insertAll commands = some m ∧ m.CorrectPrefix order := by
  have incl (s : Segment K) (mem : s ∈ order) : s ∈ edges.toList := perm.mem_iff.mp mem
  have same : (commands.map (·.edge)).reverse ++ [] = order := by simp [matching]
  rw [← same]
  apply insertAll_correct (empty_endpointStage (K := K)) flags
  · simpa [matching] using perm.nodup_iff.mpr edges.nodup_toList
  · simpa [matching] using nc.mono incl
  · simpa [matching] using heights.mono incl

private theorem build_annotated_split {edges : Finset (Segment K)} {order : List (Segment K)}
    (perm : order.Perm edges.toList) (nc : NonCrossingPrefix edges.toList)
    (heights : DistinctVertexHeights edges.toList) {commands : List (Insertion K)}
    (matching : commands.map (·.edge) = order.reverse) (flags : Insertion.CorrectFlags [] commands) (start : Nat) :
    ∃ m n : LinkedMap K, (empty : LinkedMap K).insertAll (commands.take start) = some m ∧
      m.insertAll (commands.drop start) = some n ∧ m.CorrectPrefix (((commands.take start).map (·.edge)).reverse) ∧
      n.CorrectPrefix order ∧
      (∀ (id : CellId) (node : Node K), m.history.nodes[id]? = some node →
        match node with | .sink _ => True | _ => n.history.nodes[id]? = some node) := by
  let front := commands.take start
  let tail := commands.drop start
  let old := (front.map (·.edge)).reverse
  have prefixEq : (tail.map (·.edge)).reverse ++ old = order := by
    change (tail.map (·.edge)).reverse ++ (front.map (·.edge)).reverse = order
    rw [← List.reverse_append, ← List.map_append]
    simp [front, tail, matching]
  have subset (s : Segment K) (hs : s ∈ order) : s ∈ edges.toList := perm.mem_iff.mp hs
  have distinct : order.Nodup := perm.nodup_iff.mpr edges.nodup_toList
  have whole : (commands.map (·.edge)).reverse ++ [] = order := by simp [matching]
  obtain ⟨m, ranOld, oldGood⟩ := insertAll_prefix_correct (order := commands)
    (empty_endpointStage (K := K)) flags (whole.symm ▸ distinct)
    (whole.symm ▸ nc.mono subset) (whole.symm ▸ heights.mono subset) start
  have base : m.CorrectPrefix old := by simpa [old, front] using oldGood
  have tailFlags : Insertion.CorrectFlags old tail := by
    simpa [old, front, tail] using Insertion.correctFlags_drop flags start
  have tailDistinct := prefixEq.symm ▸ distinct
  obtain ⟨n, ranNew, newGood⟩ := insertAll_correct base tailFlags tailDistinct
    (prefixEq.symm ▸ nc.mono subset) (prefixEq.symm ▸ heights.mono subset)
  have keeps := insertAll_preserves_decisions base tailFlags tailDistinct
    (prefixEq.symm ▸ nc.mono subset) (prefixEq.symm ▸ heights.mono subset) ranNew
  exact ⟨m, n, ranOld, ranNew, base, prefixEq ▸ newGood, keeps⟩

/-- A fixed nonhorizontal outgoing ray has the same expected comparison
bound as a point query, even when its base is an input vertex. -/
theorem uniform_rootDirectionalComparisons_le [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) (heights : DistinctVertexHeights edges.toList)
    (q d : Point K) (nonhorizontal : d.y ≠ 0)
    (clear : ∃ δ : K, 0 < δ ∧
      ∀ ε, 0 < ε → ε < δ → ∀ s ∈ edges, ¬ s.OnSegment (q.advance d ε))
    (annotate : List (Segment K) → List (Insertion K))
    (valid : ∀ order : List (Segment K), order.Perm edges.toList →
      (annotate order.reverse).map (·.edge) = order.reverse ∧ Insertion.CorrectFlags [] (annotate order.reverse)) :
    (∀ order ∈ edges.toList.permutations, (rootDirectionalComparisons q d (annotate order.reverse)).isSome) ∧
      ((edges.toList.permutations.map (fun order =>
        (rootDirectionalComparisons q d (annotate order.reverse)).getD 0)).sum : ℚ) / edges.card.factorial ≤
          12 * harmonic edges.card := by
  obtain ⟨r, hr, rayOff⟩ := short_ray_off_all_prefixes edges q d nonhorizontal clear
  have stable (order : List (Segment K)) (mem : order ∈ edges.toList.permutations) :
      ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
        rootSearchComparisons (q.advance d ε) (annotate order.reverse) =
          rootDirectionalComparisons q d (annotate order.reverse) := by
    have perm := List.mem_permutations.mp mem
    obtain ⟨matching, flags⟩ := valid order perm
    obtain ⟨m, ran, correct⟩ := build_annotated_order perm nc heights matching flags
    have off (ε : K) (he : 0 < ε) (small : ε < r) : ¬ OnMapBoundary order (q.advance d ε) :=
      fun bad => rayOff ε he small edges (Finset.Subset.refl _)
        ((onMapBoundary_congr (fun _ => perm.mem_iff) _).mp bad)
    obtain ⟨leaf, cell, a, live, pa, enters⟩ := correct.realizes_map.exists_cell_on_ray q d hr off
    have found := TrapezoidMap.Locates.locateAlong_of_ray correct.locates nonhorizontal pa
      (fun ε he hε => ⟨cell, live, enters ε he hε⟩)
    obtain ⟨count, path⟩ := TrapezoidMap.SearchPath.of_walk found
    obtain ⟨δ, hδ, upperPath⟩ := path.eventually_up nonhorizontal
    have fit : count < m.history.nodes.size := by
      simpa using path.fits correct.historyForward (Node.tieAlong_child d)
    refine ⟨δ, hδ, fun ε he hε => ?_⟩
    have directional := path.walkCount_eq fit
    have ordinary := (upperPath ε he hε).walkCount_eq fit
    simp [rootSearchComparisons, rootDirectionalComparisons, ran, directional, ordinary]
  obtain ⟨δ, hδ, all⟩ := uniformly_short edges.toList.permutations
    (fun order ε => rootSearchComparisons (q.advance d ε) (annotate order.reverse) =
      rootDirectionalComparisons q d (annotate order.reverse)) stable
  obtain ⟨ε, he, small⟩ := exists_between (lt_min hr hδ)
  have both := lt_min_iff.mp small
  have result := uniform_rootSearchComparisons_le edges nc heights (q.advance d ε)
    (rayOff ε he both.1) annotate valid
  refine ⟨fun order mem => all ε he both.2 order mem ▸ result.1 order mem, ?_⟩
  have mapped := List.map_congr_left
    (fun o mem => congrArg (·.getD 0) (all ε he both.2 o mem))
  rw [← mapped]
  exact result.2

/-- A nonhorizontal directional search from a saved phase sink has the
same harmonic interval bound, including at shared endpoints. -/
theorem uniform_cachedDirectionalComparisons_le [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) (heights : DistinctVertexHeights edges.toList)
    (q d : Point K) (nonhorizontal : d.y ≠ 0)
    (clear : ∃ δ : K, 0 < δ ∧
      ∀ ε, 0 < ε → ε < δ → ∀ s ∈ edges, ¬ s.OnSegment (q.advance d ε))
    (start : Nat) (fits : start ≤ edges.card)
    (annotate : List (Segment K) → List (Insertion K))
    (valid : ∀ order : List (Segment K), order.Perm edges.toList →
      (annotate order.reverse).map (·.edge) = order.reverse ∧ Insertion.CorrectFlags [] (annotate order.reverse)) :
    (∀ order ∈ edges.toList.permutations,
      (cachedComparisons q (Node.tieAlong d) start (annotate order.reverse)).isSome) ∧
      ((edges.toList.permutations.map (fun order =>
        (cachedComparisons q (Node.tieAlong d) start (annotate order.reverse)).getD 0)).sum : ℚ) /
          edges.card.factorial ≤ 12 * (harmonic edges.card - harmonic start) := by
  obtain ⟨r, hr, rayOff⟩ := short_ray_off_all_prefixes edges q d nonhorizontal clear
  have pathIn (m : LinkedMap K) (past : List (Segment K)) (subset : ∀ s ∈ past, s ∈ edges)
      (good : m.CorrectPrefix past) : ∃ id count, m.history.SearchPath q (Node.tieAlong d) 0 id count := by
    have off (ε : K) (hε : 0 < ε) (small : ε < r) : ¬ OnMapBoundary past (q.advance d ε) := by
      intro bad
      exact rayOff ε hε small past.toFinset (fun s h => subset s (List.mem_toFinset.mp h))
        ((onMapBoundary_congr (fun s => by simp) _).mp bad)
    obtain ⟨id, cell, a, live, pos, enters⟩ := good.realizes_map.exists_cell_on_ray q d hr off
    have found := TrapezoidMap.Locates.locateAlong_of_ray good.locates nonhorizontal pos
      (fun ε hε small => ⟨cell, live, enters ε hε small⟩)
    obtain ⟨count, path⟩ := TrapezoidMap.SearchPath.of_walk found
    exact ⟨id, count, path⟩
  have stable (order : List (Segment K)) (mem : order ∈ edges.toList.permutations) :
      ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
        cachedComparisons (q.advance d ε) Node.tieUp start (annotate order.reverse) =
          cachedComparisons q (Node.tieAlong d) start (annotate order.reverse) := by
    have perm := List.mem_permutations.mp mem
    obtain ⟨matching, flags⟩ := valid order perm
    let commands := annotate order.reverse
    let front := commands.take start
    let tail := commands.drop start
    have subset (s : Segment K) (hs : s ∈ order) : s ∈ edges.toList := perm.mem_iff.mp hs
    obtain ⟨m, n, ranOld, ranNew, base, newGood, keeps⟩ := build_annotated_split perm nc heights matching flags start
    change (empty : LinkedMap K).insertAll front = some m at ranOld
    change m.insertAll tail = some n at ranNew
    have inOld (s : Segment K) (hs : s ∈ ((front.map (·.edge)).reverse)) : s ∈ edges := by
      apply Finset.mem_toList.mp
      apply subset
      rw [← List.reverse_reverse order, ← matching]
      exact List.mem_reverse.mpr ((List.take_sublist start commands).map (·.edge) |>.subset (List.mem_reverse.mp hs))
    obtain ⟨_, _, oldPath⟩ := pathIn m _ inOld base
    obtain ⟨_, _, newPath⟩ := pathIn n order (fun s hs => Finset.mem_toList.mp (subset s hs)) newGood
    obtain ⟨_, suffix, _⟩ := oldPath.suffix_of_refinement keeps newPath
    obtain ⟨a, ha, oldRay⟩ := oldPath.eventually_up nonhorizontal
    obtain ⟨b, hb, suffixRay⟩ := suffix.eventually_up nonhorizontal
    refine ⟨min a b, lt_min ha hb, fun ε he small => ?_⟩
    have fitOld := oldPath.fits base.historyForward (Node.tieAlong_child d)
    have fitNew := suffix.fits newGood.historyForward (Node.tieAlong_child d)
    have timedOld := oldPath.walkCount_eq (fuel := m.history.nodes.size) (by omega)
    have timedNew := suffix.walkCount_eq (fuel := n.history.nodes.size) (by omega)
    have timedOldNear := (oldRay ε he (lt_min_iff.mp small).1).walkCount_eq (fuel := m.history.nodes.size) (by omega)
    have timedNewNear := (suffixRay ε he (lt_min_iff.mp small).2).walkCount_eq (fuel := n.history.nodes.size) (by omega)
    change cachedComparisons (q.advance d ε) Node.tieUp start commands =
      cachedComparisons q (Node.tieAlong d) start commands
    simp [cachedComparisons, ← show front = commands.take start from rfl,
      ← show tail = commands.drop start from rfl, ranOld, ranNew, timedOld, timedNew, timedOldNear, timedNewNear, Option.bind]
  obtain ⟨δ, hδ, all⟩ := uniformly_short edges.toList.permutations
    (fun order ε => cachedComparisons (q.advance d ε) Node.tieUp start (annotate order.reverse) =
      cachedComparisons q (Node.tieAlong d) start (annotate order.reverse)) stable
  obtain ⟨ε, he, small⟩ := exists_between (lt_min hr hδ)
  have both := lt_min_iff.mp small
  have result := uniform_cachedSearchComparisons_le edges nc heights (q.advance d ε)
    (rayOff ε he both.1) start fits annotate valid
  refine ⟨fun order mem => all ε he both.2 order mem ▸ result.1 order mem, ?_⟩
  have mapped := List.map_congr_left (fun order mem => congrArg (·.getD 0) (all ε he both.2 order mem))
  rw [← mapped]
  exact result.2

/-- Upper-tie point search has the harmonic expectation at any query off
the closed input edges, including points on horizontal extension heights. -/
theorem uniform_rootSearchComparisons_off_segments_le [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) (heights : DistinctVertexHeights edges.toList)
    (q : Point K) (off : ∀ s ∈ edges, ¬ s.OnSegment q)
    (annotate : List (Segment K) → List (Insertion K))
    (valid : ∀ order : List (Segment K), order.Perm edges.toList →
      (annotate order.reverse).map (·.edge) = order.reverse ∧ Insertion.CorrectFlags [] (annotate order.reverse)) :
    (∀ order ∈ edges.toList.permutations, (rootSearchComparisons q (annotate order.reverse)).isSome) ∧
      ((edges.toList.permutations.map (fun order =>
        (rootSearchComparisons q (annotate order.reverse)).getD 0)).sum : ℚ) / edges.card.factorial ≤
          12 * harmonic edges.card := by
  let d : Point K := ⟨0, 1⟩
  have measured := uniform_rootDirectionalComparisons_le edges nc heights q d one_ne_zero
    (short_ray_off_segments edges q d off) annotate valid
  have agree (order : List (Segment K)) (mem : order ∈ edges.toList.permutations) :
      rootSearchComparisons q (annotate order.reverse) =
        rootDirectionalComparisons q d (annotate order.reverse) := by
    have perm := List.mem_permutations.mp mem
    obtain ⟨matching, flags⟩ := valid order perm
    obtain ⟨m, ran, correct⟩ := build_annotated_order perm nc heights matching flags
    have available (s : Segment K) (mem : s ∈ order) : ¬ s.OnSegment q :=
      off s (Finset.mem_toList.mp (perm.mem_iff.mp mem))
    obtain ⟨id, c, found, _, _⟩ := correct.weakLocates q available
    obtain ⟨count, path⟩ := TrapezoidMap.SearchPath.of_walk found
    have fits : count < m.history.nodes.size := by
      simpa using path.fits correct.historyForward Node.tieUp_child
    have root := path.walkCount_eq fits
    have ray := path.as_upward.walkCount_eq fits
    simp [rootSearchComparisons, rootDirectionalComparisons, ran, root, d, ray]
  refine ⟨fun order mem => (agree order mem).symm ▸ measured.1 order mem, ?_⟩
  rw [List.map_congr_left (fun order mem => congrArg (·.getD 0) (agree order mem))]
  exact measured.2

/-- The endpoint-search part of inserting one fixed next edge after building
the preceding history in the supplied order. -/
def rootEndpointComparisons (s : Segment K) (upperNew : Bool) (commands : List (Insertion K)) : Option Nat :=
  (LinkedMap.empty.insertAll commands).bind fun m => m.insertionEndpointComparisons s upperNew

omit [IsStrictOrderedRing K] in
private theorem rootDirectionalPath {q d : Point K} {commands : List (Insertion K)} {m : LinkedMap K}
    (built : (empty : LinkedMap K).insertAll commands = some m)
    (success : (rootDirectionalComparisons q d commands).isSome) :
    ∃ id count, m.history.SearchPath q (Node.tieAlong d) 0 id count ∧
      rootDirectionalComparisons q d commands = some count := by
  cases measured : m.history.walkCount q (Node.tieAlong d) 0 m.history.nodes.size with
  | none => simp [rootDirectionalComparisons, built, measured] at success
  | some result =>
    exact ⟨result.1, result.2, TrapezoidMap.SearchPath.of_walkCount (by simpa using measured),
      by simp [rootDirectionalComparisons, built, measured]⟩

/-- Condition on the preceding edge set and the next edge, allowing the
order among the predecessors to be uniform. This charges the actual lower
endpoint search after the possible upper wall split. -/
theorem uniform_rootEndpointComparisons_le [DecidableEq (Segment K)]
    (edges : Finset (Segment K)) (next : Segment K) (absent : next ∉ edges)
    (nc : NonCrossingPrefix (next :: edges.toList))
    (heights : DistinctVertexHeights (next :: edges.toList))
    {upperNew : Bool} (fresh : upperNew = true ↔ ¬ IsVertex edges.toList next.upper)
    (annotate : List (Segment K) → List (Insertion K))
    (valid : ∀ order : List (Segment K), order.Perm edges.toList →
      (annotate order.reverse).map (·.edge) = order.reverse ∧ Insertion.CorrectFlags [] (annotate order.reverse)) :
    (∀ order ∈ edges.toList.permutations, (rootEndpointComparisons next upperNew (annotate order.reverse)).isSome) ∧
      ((edges.toList.permutations.map (fun order =>
        (rootEndpointComparisons next upperNew (annotate order.reverse)).getD 0)).sum : ℚ) / edges.card.factorial ≤
          24 * harmonic edges.card + 1 := by
  let down : Point K := ⟨-next.direction.x, -next.direction.y⟩
  have vertical : 0 < next.direction.y := sub_pos.mpr next.lower_lt_upper
  have cross (t : Segment K) (mem : t ∈ edges) : next.NonCrossing t :=
    nc _ (by simp) _ (List.mem_cons_of_mem _ (Finset.mem_toList.mpr mem)) (fun h => absent (h.symm ▸ mem))
  have smaller (t : Segment K) (mem : t ∈ edges.toList) : t ∈ next :: edges.toList :=
    List.mem_cons_of_mem _ mem
  have oldNC := nc.mono smaller
  have oldHeights := heights.mono smaller
  obtain ⟨clearLo, clearHi⟩ := next.outgoing_rays_clear edges cross
  have upper := uniform_rootDirectionalComparisons_le edges oldNC oldHeights next.upper down
    (neg_ne_zero.mpr vertical.ne') ⟨1, zero_lt_one, clearHi⟩ annotate valid
  have lower := uniform_rootDirectionalComparisons_le edges oldNC oldHeights next.lower next.direction
    vertical.ne' ⟨1, zero_lt_one, clearLo⟩ annotate valid
  let ready (order : List (Segment K)) := annotate order.reverse
  let high (order : List (Segment K)) := (rootDirectionalComparisons next.upper down (ready order)).getD 0
  let low (order : List (Segment K)) := (rootDirectionalComparisons next.lower next.direction (ready order)).getD 0
  let measure (order : List (Segment K)) := rootEndpointComparisons next upperNew (ready order)
  have measured (order : List (Segment K)) (mem : order ∈ edges.toList.permutations) :
      ∃ c, measure order = some c ∧ c ≤ high order + low order + 1 := by
    have perm := List.mem_permutations.mp mem
    obtain ⟨matching, flags⟩ := valid order perm
    obtain ⟨m, ran, correct⟩ := build_annotated_order perm oldNC oldHeights matching flags
    obtain ⟨_, u, upPath, major⟩ := rootDirectionalPath ran (upper.1 order mem)
    obtain ⟨_, l, loPath, minor⟩ := rootDirectionalPath ran (lower.1 order mem)
    have flag : upperNew = true ↔ ¬ IsVertex order next.upper := by
      rw [fresh]
      simp only [IsVertex, perm.mem_iff]
    have included (t : Segment K) (mem : t ∈ next :: order) : t ∈ next :: edges.toList := by
      simpa only [List.mem_cons, perm.mem_iff] using mem
    obtain ⟨c, found, bound⟩ := insertionEndpointComparisons_le correct (nc.mono included)
      (heights.mono included) flag upPath loPath
    exact ⟨c, by simp [measure, ready, rootEndpointComparisons, ran, found],
      by simpa [high, low, ready, major, minor] using bound⟩
  refine ⟨fun order mem => ?_, ?_⟩
  · obtain ⟨_, done, _⟩ := measured order mem
    change (measure order).isSome
    simp [done]
  let orders := edges.toList.permutations
  have compare (ls : List (List (Segment K))) (included : ∀ o ∈ ls, o ∈ orders) :
      (ls.map fun o => (measure o).getD 0).sum ≤ (ls.map fun o => high o + low o + 1).sum := by
    induction ls with
    | nil => rfl
    | cons head rest ih =>
      obtain ⟨_, ran, bound⟩ := measured head (included head (by simp))
      exact Nat.add_le_add (by simpa [ran] using bound) (ih (fun o h => included o (by simp [h])))
  have positive : (0 : ℚ) < edges.card.factorial := by exact_mod_cast Nat.factorial_pos _
  apply (div_le_iff₀ positive).mpr
  apply ((Nat.cast_le (α := ℚ)).mpr (compare orders (fun _ h => h))).trans
  rw [List.sum_map_add, List.sum_map_add]
  have one : (orders.map fun _ => 1).sum = edges.card.factorial := by simp [orders, List.length_permutations]
  rw [one]
  simp only [Nat.cast_add]
  have hi : ((orders.map high).sum : ℚ) ≤ 12 * harmonic edges.card * edges.card.factorial :=
    (div_le_iff₀ positive).mp upper.2
  have lo : ((orders.map low).sum : ℚ) ≤ 12 * harmonic edges.card * edges.card.factorial :=
    (div_le_iff₀ positive).mp lower.2
  apply (add_le_add (add_le_add hi lo) (le_refl _)).trans
  apply le_of_eq
  ring

/-- Replay the two phase hints, then count the actual endpoint searches,
including the search after the optional upper wall split. -/
def cachedEndpointComparisons (s : Segment K) (upperNew : Bool) (start : Nat)
    (commands : List (Insertion K)) : Option Nat := do
  let old ← (empty : LinkedMap K).insertAll (commands.take start)
  let upper ← old.history.locateAlongFrom 0 s.upper ⟨-s.direction.x, -s.direction.y⟩
  let lower ← old.history.locateAlongFrom 0 s.lower s.direction
  let current ← old.insertAll (commands.drop start)
  current.insertionEndpointComparisonsFrom s upper lower upperNew

omit [IsStrictOrderedRing K] in
private theorem cachedDirectionalPath {q d : Point K} {commands : List (Insertion K)} {start : Nat}
    {old current : LinkedMap K} (ranOld : (empty : LinkedMap K).insertAll (commands.take start) = some old)
    (ranNew : old.insertAll (commands.drop start) = some current)
    (oldForward : old.history.Forward) (currentForward : current.history.Forward)
    (keeps : ∀ (id : CellId) (node : Node K), old.history.nodes[id]? = some node →
       match node with | .sink _ => True | _ => current.history.nodes[id]? = some node)
    (success : (cachedComparisons q (Node.tieAlong d) start commands).isSome) :
    ∃ hint id count, old.history.locateAlongFrom 0 q d = some hint ∧
      current.history.SearchPath q (Node.tieAlong d) hint id count ∧
      current.history.locateAlongFrom hint q d = current.history.locateAlongFrom 0 q d ∧
      cachedComparisons q (Node.tieAlong d) start commands = some count := by
  cases before : old.history.walkCount q (Node.tieAlong d) 0 old.history.nodes.size with
  | none => simp [cachedComparisons, ranOld, before, Option.bind] at success
  | some oldCount =>
    obtain ⟨hint, initial⟩ := oldCount
    cases after : current.history.walkCount q (Node.tieAlong d) hint current.history.nodes.size with
    | none => simp [cachedComparisons, ranOld, before, ranNew, after, Option.bind] at success
    | some newCount =>
      obtain ⟨id, count⟩ := newCount
      have fromOld := TrapezoidMap.SearchPath.of_walkCount before
      have measured := TrapezoidMap.SearchPath.of_walkCount after
      have fromRoot := fromOld.append_refinement keeps measured
      have oldFits := fromOld.fits oldForward (Node.tieAlong_child d)
      have newFits := measured.fits currentForward (Node.tieAlong_child d)
      have rootFits := fromRoot.fits currentForward (Node.tieAlong_child d)
      refine ⟨hint, id, count, fromOld.walk (by omega), measured, ?_, ?_⟩
      · exact (measured.walk (by omega)).trans (fromRoot.walk (by omega)).symm
      · simp [cachedComparisons, ranOld, before, ranNew, after, Option.bind]

/-- Conditional on the predecessor set, the two endpoint rays are fixed
by the next edge. Their saved-node searches together use at most
`24 * (harmonic m - harmonic r) + 1` expected decisions. -/
theorem uniform_cachedEndpointComparisons_le [DecidableEq (Segment K)]
    (edges : Finset (Segment K)) (next : Segment K) (absent : next ∉ edges)
    (nc : NonCrossingPrefix (next :: edges.toList))
    (heights : DistinctVertexHeights (next :: edges.toList))
    {upperNew : Bool} (fresh : upperNew = true ↔ ¬ IsVertex edges.toList next.upper)
    (start : Nat) (fits : start ≤ edges.card) (annotate : List (Segment K) → List (Insertion K))
    (valid : ∀ order : List (Segment K), order.Perm edges.toList →
      (annotate order.reverse).map (·.edge) = order.reverse ∧ Insertion.CorrectFlags [] (annotate order.reverse)) :
    (∀ order ∈ edges.toList.permutations, (cachedEndpointComparisons next upperNew start (annotate order.reverse)).isSome) ∧
      ((edges.toList.permutations.map (fun order =>
        (cachedEndpointComparisons next upperNew start (annotate order.reverse)).getD 0)).sum : ℚ) / edges.card.factorial ≤
          24 * (harmonic edges.card - harmonic start) + 1 := by
  let down : Point K := ⟨-next.direction.x, -next.direction.y⟩
  have vertical : 0 < next.direction.y := sub_pos.mpr next.lower_lt_upper
  have cross (t : Segment K) (mem : t ∈ edges) : next.NonCrossing t :=
    nc _ (by simp) _ (List.mem_cons_of_mem _ (Finset.mem_toList.mpr mem)) (fun h => absent (h.symm ▸ mem))
  have smaller (t : Segment K) (mem : t ∈ edges.toList) : t ∈ next :: edges.toList := List.mem_cons_of_mem _ mem
  have oldNC := nc.mono smaller
  have oldHeights := heights.mono smaller
  obtain ⟨clearLo, clearHi⟩ := next.outgoing_rays_clear edges cross
  have upper := uniform_cachedDirectionalComparisons_le edges oldNC oldHeights next.upper down
    (neg_ne_zero.mpr vertical.ne') ⟨1, zero_lt_one, clearHi⟩ start fits annotate valid
  have lower := uniform_cachedDirectionalComparisons_le edges oldNC oldHeights next.lower next.direction
    vertical.ne' ⟨1, zero_lt_one, clearLo⟩ start fits annotate valid
  let orders := edges.toList.permutations
  let ready (order : List (Segment K)) := annotate order.reverse
  let high (order : List (Segment K)) := (cachedComparisons next.upper (Node.tieAlong down) start (ready order)).getD 0
  let low (order : List (Segment K)) := (cachedComparisons next.lower (Node.tieAlong next.direction) start (ready order)).getD 0
  let measure (order : List (Segment K)) := cachedEndpointComparisons next upperNew start (ready order)
  have measured (order : List (Segment K)) (mem : order ∈ orders) :
      ∃ c, measure order = some c ∧ c ≤ high order + low order + 1 := by
    have perm := List.mem_permutations.mp mem
    obtain ⟨matching, flags⟩ := valid order perm
    obtain ⟨m, n, ranOld, ranNew, before, after, keeps⟩ := build_annotated_split perm oldNC oldHeights matching flags start
    obtain ⟨_, _, u, upperHint, upPath, upAnswer, major⟩ := cachedDirectionalPath ranOld ranNew before.historyForward
      after.historyForward keeps (upper.1 order mem)
    obtain ⟨_, _, l, lowerHint, loPath, _, minor⟩ := cachedDirectionalPath ranOld ranNew before.historyForward
      after.historyForward keeps (lower.1 order mem)
    have flag : upperNew = true ↔ ¬ IsVertex order next.upper := by
      rw [fresh]
      simp only [IsVertex, perm.mem_iff]
    have included (t : Segment K) (h : t ∈ next :: order) : t ∈ next :: edges.toList := by
      simpa only [List.mem_cons, perm.mem_iff] using h
    obtain ⟨c, found, bound⟩ := insertionEndpointComparisonsFrom_le after (nc.mono included)
      (heights.mono included) flag upAnswer upPath loPath
    exact ⟨c, by simp [measure, ready, cachedEndpointComparisons, ranOld, ranNew, upperHint, lowerHint, found, down, Option.bind],
      by simpa [high, low, ready, major, minor] using bound⟩
  refine ⟨?_, ?_⟩
  · intro order mem
    obtain ⟨_, done, _⟩ := measured order mem
    change (measure order).isSome
    simp [done]
  · have compare := List.sum_le_sum (l := orders) (f := fun order => (measure order).getD 0)
      (g := fun order => high order + low order + 1) (fun order mem => by
        obtain ⟨_, ran, bound⟩ := measured order mem
        simpa [ran] using bound)
    have positive : (0 : ℚ) < edges.card.factorial := by exact_mod_cast Nat.factorial_pos _
    apply (div_le_iff₀ positive).mpr
    apply ((Nat.cast_le (α := ℚ)).mpr compare).trans
    rw [List.sum_map_add, List.sum_map_add]
    have one : (orders.map fun _ => 1).sum = edges.card.factorial := by simp [orders, List.length_permutations]
    rw [one]
    simp only [Nat.cast_add]
    have hi := (div_le_iff₀ positive).mp upper.2
    have lo := (div_le_iff₀ positive).mp lower.2
    apply (add_le_add (add_le_add hi lo) (le_refl _)).trans
    apply le_of_eq
    ring

end LinkedMap
end Seidel
