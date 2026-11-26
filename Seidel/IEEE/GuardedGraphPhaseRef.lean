import Seidel.IEEE.GuardedGraphRefreshRef

namespace Seidel.IEEE.Binary64.GuardedMap

open private Seen seen_mark family_heights from Seidel.IEEE.GuardedGraphRef

/-- Exact root-search commands for an insertion prefix stored newest first.
The commands run oldest first, with fresh-wall flags computed geometrically. -/
noncomputable def graphRootCommands {ι : Type} (edge : ι → Segment ℝ) :
    List ι → List (Insertion ℝ)
  | [] => []
  | i :: old => by
    classical
    exact graphRootCommands edge old ++
      [⟨edge i, decide (¬ IsVertex (old.map edge) (edge i).upper),
        decide (¬ IsVertex (old.map edge) (edge i).lower)⟩]

private structure PrefixState {p : Polygon ℝ} [g : p.EdgeFamily] (st : State)
    (ref : p.IndexedMap) (old : List p.Index) : Prop where
  represents : Represents st.map ref
  verified : ref.VerifiedWith g.edge
  correct : ref.map.CorrectPrefix (old.map g.edge)
  root : LinkedMap.empty.insertAll (graphRootCommands g.edge old) = some ref.map
  distinct : old.Nodup
  seen : Seen (p := p) st.seen (old.map g.edge)
  size : st.inserted.size = p.vertices.size
  marked (i : p.Index) : st.inserted[i.val]?.getD false = true ↔ i ∈ old

variable {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)

private theorem cached_step [g : ready.polygon.EdgeFamily] {edges : Array Edge}
    (ids : FamilyIds ready.polygon edges) (nc : ∀ i j, i ≠ j → (g.edge i).NonCrossing (g.edge j))
    {st out : State} {ref : ready.polygon.IndexedMap} {old : List ready.polygon.Index}
    (base : PrefixState st ref old) {cache : GraphHints} (cached : GraphHintsValid ref cache)
    {word : Nat} (ran : insertCachedGraph s edges cache st word = some out) :
    ∃ (i : ready.polygon.Index) (r : ready.polygon.IndexedMap),
      i.val = word ∧ PrefixState out r (i :: old) ∧ GraphHintsValid r cache := by
  classical
  obtain ⟨⟨up, down⟩, readHints, step⟩ := Option.bind_eq_some_iff.mp ran
  change insertGraph st s edges word up down = some out at step
  unfold insertGraph at step
  split at step
  · contradiction
  · rename_i notMarked
    obtain ⟨ends, read, next⟩ := Option.bind_eq_some_iff.mp step
    let i : ready.polygon.Index := ⟨word, ids.size ▸ (Array.getElem?_eq_some_iff.mp read).1⟩
    have same : ends = familyWords (p := ready.polygon) i := Option.some.inj (read.symm.trans (ids.read i))
    rw [same] at next
    obtain ⟨m, added, done⟩ := Option.bind_eq_some_iff.mp next
    cases done
    have fresh : i ∉ old := fun h => notMarked ((base.marked i).mpr h)
    have freshEdge : g.edge i ∉ old.map g.edge := by
      rintro h
      obtain ⟨j, mem, eq⟩ := List.mem_map.mp h
      exact fresh (g.edge_injective eq ▸ mem)
    have nc' : NonCrossingPrefix ((i :: old).map g.edge) := by
      intro a ha b hb h
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
      exact nc j k (fun eq => h (congrArg g.edge eq))
    have flag (j : ready.polygon.Index) :
        (!st.seen[j.val]?.getD false) = true ↔ ¬ IsVertex (old.map g.edge) (ready.polygon.vertex j) := by
      rw [← base.seen.2 j]
      cases st.seen[j.val]?.getD false <;> decide
    have upper := flag (g.endpointIds i).2
    have lower := flag (g.endpointIds i).1
    rw [(g.endpointIds_geometry i).2] at upper
    rw [(g.endpointIds_geometry i).1] at lower
    have hints := cached i readHints
    obtain ⟨r, rep, ver, good, root, keep⟩ := insertFrom_family_cached_correct ready
      base.correct base.represents base.verified ids i freshEdge nc' (family_heights (i :: old))
      upper lower hints.1 hints.2 added
    refine ⟨i, r, rfl, ⟨rep, ver, good, ?_, List.nodup_cons.mpr ⟨fresh, base.distinct⟩,
      seen_mark base.seen i, by simp [base.size], ?_⟩, ?_⟩
    · have hi : decide (¬ IsVertex (old.map g.edge) (g.edge i).upper) =
          !st.seen[(g.endpointIds i).2.val]?.getD false :=
        Bool.eq_iff_iff.mpr (by simpa using upper.symm)
      have lo : decide (¬ IsVertex (old.map g.edge) (g.edge i).lower) =
          !st.seen[(g.endpointIds i).1.val]?.getD false :=
        Bool.eq_iff_iff.mpr (by simpa using lower.symm)
      simp only [graphRootCommands, LinkedMap.insertAll_append, base.root,
        LinkedMap.insertAll, hi, lo, root, bind, Option.bind]
    · intro j
      have fit : i.val < st.inserted.size := base.size.symm ▸ i.isLt
      by_cases eq : i = j
      · subst j
        change (st.inserted.setIfInBounds i.val true)[i.val]?.getD false = true ↔ i ∈ i :: old
        simp [fit]
      · have diff : word ≠ j.val := fun h => eq (Fin.ext h)
        simpa [Array.getElem?_setIfInBounds, diff, Ne.symm eq] using base.marked j
    · intro j a b hj
      exact ⟨keep (cached j hj).1, keep (cached j hj).2⟩

private theorem cached_chunk [g : ready.polygon.EdgeFamily] {edges : Array Edge}
    (ids : FamilyIds ready.polygon edges) (nc : ∀ i j, i ≠ j → (g.edge i).NonCrossing (g.edge j))
    (order : List Nat) {st out : State} {ref : ready.polygon.IndexedMap} {old : List ready.polygon.Index}
    (base : PrefixState st ref old) {cache : GraphHints} (cached : GraphHintsValid ref cache)
    (ran : order.foldlM (insertCachedGraph s edges cache) st = some out) :
    ∃ (done : List ready.polygon.Index) (r : ready.polygon.IndexedMap),
      done.map Fin.val = order.reverse ++ old.map Fin.val ∧ PrefixState out r done ∧ GraphHintsValid r cache := by
  induction order generalizing st ref old with
  | nil => cases ran; exact ⟨old, ref, rfl, base, cached⟩
  | cons w ws ih =>
    obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨i, r, eq, next, cached'⟩ := cached_step ready ids nc base cached step
    obtain ⟨done, final, words, good, hints⟩ := ih next cached' rest
    exact ⟨done, final, by simpa [List.reverse_cons, List.append_assoc, eq] using words, good, hints⟩

private theorem cached_phases [g : ready.polygon.EdgeFamily] {edges : Array Edge}
    (ids : FamilyIds ready.polygon edges) (nc : ∀ i j, i ≠ j → (g.edge i).NonCrossing (g.edge j))
    {successor : Array Nat} {rings : List RingBlock}
    (refresh : ∀ {st ref old prior fresh}, PrefixState (p := ready.polygon) st ref old →
      GraphHintsValid ref prior → refreshGraph s successor edges st rings prior = some fresh →
      GraphHintsValid ref fresh)
    (schedule order : List Nat) {st : State} {ref : ready.polygon.IndexedMap} {old : List ready.polygon.Index}
    (base : PrefixState st ref old) {cache : GraphHints} (cached : GraphHintsValid ref cache)
    {map : GuardedMap} (ran : graphPhases s successor edges rings schedule order st cache = some map) :
    ∃ (done : List ready.polygon.Index) (final : State) (r : ready.polygon.IndexedMap),
      done.map Fin.val = order.reverse ++ old.map Fin.val ∧ final.map = map ∧ PrefixState final r done := by
  induction schedule generalizing order st ref old cache with
  | nil =>
    cases order with
    | nil => cases ran; exact ⟨old, st, ref, rfl, rfl, base⟩
    | cons => cases ran
  | cons count rest ih =>
    rw [graphPhases] at ran
    obtain ⟨next, inserted, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨done, r, words, advanced, prior⟩ := cached_chunk ready ids nc _ base cached inserted
    have parts : (order.drop count).reverse ++ (order.take count).reverse = order.reverse := by
      rw [← List.reverse_append, List.take_append_drop]
    cases rest with
    | nil =>
      change (if (order.drop count).isEmpty then some next.map else none) = some map at tail
      split at tail
      · rename_i empty
        cases tail
        have dropped : order.drop count = [] := List.isEmpty_iff.mp empty
        rw [dropped, List.reverse_nil, List.nil_append] at parts
        exact ⟨done, next, r, by rwa [parts] at words, rfl, advanced⟩
      · contradiction
    | cons count' rest' =>
      obtain ⟨nextCache, refreshed, run⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨all, final, last, allWords, endMap, endState⟩ :=
        ih _ advanced (refresh advanced prior refreshed) run
      exact ⟨all, final, last, by rwa [words, ← List.append_assoc, parts] at allWords, endMap, endState⟩

private theorem initial_state [g : ready.polygon.EdgeFamily] :
    PrefixState (emptyGraph s.points.size) (Polygon.IndexedMap.empty ready.polygon) [] := by
  have size : s.points.size = ready.polygon.vertices.size := by simp [ready.points]
  have v : (Polygon.IndexedMap.empty ready.polygon).VerifiedWith g.edge := by
    refine ⟨rfl, ?_⟩
    intro id c live
    obtain ⟨rfl, rfl⟩ := TrapezoidMap.empty_cell_cases live
    exact ⟨{}, rfl, rfl⟩
  have fit (i : ready.polygon.Index) : i.val < s.points.size := size.symm ▸ i.isLt
  exact ⟨represents_empty ready.polygon, v, LinkedMap.empty_endpointStage, rfl, by simp,
    ⟨by simp [emptyGraph, size], fun i => by simp [emptyGraph, IsVertex, fit i]⟩,
    by simp [emptyGraph, size], fun i => by simp [emptyGraph, fit i]⟩

private theorem initial_hints [g : ready.polygon.EdgeFamily] :
    GraphHintsValid (Polygon.IndexedMap.empty ready.polygon) (initialGraphHints s.points.size) := by
  intro i up down pair
  have fit : i.val < s.points.size := by simpa [ready.points] using i.isLt
  simp only [initialGraphHints, Array.getElem?_replicate, fit, ite_true, Option.join_some,
    Option.some.injEq, Prod.mk.injEq] at pair
  obtain ⟨rfl, rfl⟩ := pair
  exact ⟨Polygon.IndexedMap.DirectionalHint.now (by rfl), Polygon.IndexedMap.DirectionalHint.now (by rfl)⟩

/-- A successful phase controller accepts each support exactly once. Its final
map is the exact result of inserting those supports using root searches. -/
theorem buildGraphPhased_complete {successor : Array Nat}
    (t : SuccessorSpec ready.polygon successor) {rings : List RingBlock}
    (layout : GraphLayout ready.polygon successor rings)
    (nc : ∀ i j, i ≠ j → (t.segment i).NonCrossing (t.segment j))
    {order : List Nat} {map : GuardedMap} {edges : Array Edge}
    (ran : buildGraphPhased s successor rings order = some (map, edges)) :
    ∃ (indexed : List ready.polygon.Index) (ref : ready.polygon.IndexedMap),
      indexed.map Fin.val = order ∧ indexed.Perm (List.finRange ready.polygon.vertices.size) ∧
      Represents map ref ∧ ref.VerifiedWith t.segment ∧ ref.map.CorrectPrefix (indexed.reverse.map t.segment) ∧
      LinkedMap.empty.insertAll (graphRootCommands t.segment indexed.reverse) = some ref.map ∧
      @FamilyIds ready.polygon t.family edges := by
  let : ready.polygon.EdgeFamily := t.family
  simp only [buildGraphPhased] at ran
  split at ran
  · contradiction
  · rename_i size
    obtain ⟨es, built, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨m, phases, result⟩ := Option.bind_eq_some_iff.mp rest
    cases result
    have ids := graphEdges_refines ready t built
    obtain ⟨done, final, ref, words, mapEq, good⟩ := cached_phases (g := t.family) ready ids nc
      (fun base prior op => refreshGraph_valid ready t layout ids base.represents base.verified
        base.correct nc base.marked base.seen.2 prior op)
      _ _ (initial_state ready) (initial_hints ready) phases
    have words : done.map Fin.val = order.reverse := by simpa using words
    have orderEq : done.reverse.map Fin.val = order := by simp [List.map_reverse, words]
    have length : done.reverse.length = ready.polygon.vertices.size := by
      have len : order.length = s.points.size := by
        simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr size)).1
      calc
        done.reverse.length = (done.reverse.map Fin.val).length := (List.length_map ..).symm
        _ = s.points.size := orderEq ▸ len
        _ = ready.polygon.vertices.size := by simp [ready.points]
    have distinct : done.reverse.Nodup := by simpa using good.distinct
    have perm : done.reverse.Perm (List.finRange _) :=
      (List.subperm_of_subset distinct (fun i _ => List.mem_finRange i)).perm_of_length_le
        (by simp [length])
    refine ⟨done.reverse, ref, orderEq, perm, mapEq ▸ good.represents, good.verified, ?_, ?_, ids⟩
    · simpa using good.correct
    · simpa using good.root

end Seidel.IEEE.Binary64.GuardedMap
