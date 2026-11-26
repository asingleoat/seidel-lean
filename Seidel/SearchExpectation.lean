import Seidel.SearchUpdates
import Seidel.WeightedOrder

namespace Seidel.LinkedMap

open scoped BigOperators

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A charge for the last insertion into a fixed unordered prefix.
The charge bounds all histories and successful search paths for that step. -/
def LastEdgeSearchBound [DecidableEq (Segment K)] (q : Point K) (edges : Finset (Segment K))
    (charge : Segment K → Nat) : Prop :=
  ∀ {s : Segment K}, s ∈ edges → ∀ {old : List (Segment K)}, old.Perm (edges.erase s).toList →
  ∀ {m n : LinkedMap K}, m.CorrectPrefix old →
  ∀ {u l : Bool}, (u = true ↔ ¬ IsVertex old s.upper) → (l = true ↔ ¬ IsVertex old s.lower) →
  m.insert s u l = some n →
  ∀ {leaf target before after : Nat},
  m.history.SearchPath q Node.tieUp 0 leaf before →
  n.history.SearchPath q Node.tieUp 0 target after →
  before ≤ after ∧ after ≤ before + charge s

/-- For a fixed unordered prefix and a query off its boundary, at most
four specific edges can increase the path length when inserted last.
The bound is independent of the histories realizing those edge sets. -/
theorem query_last_edge_candidates [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) (heights : DistinctVertexHeights edges.toList)
    (q : Point K) (off : ¬ OnMapBoundary edges.toList q) :
    ∃ witnesses : Finset (Segment K), witnesses ⊆ edges ∧ witnesses.card ≤ 4 ∧
      LastEdgeSearchBound q edges (fun s => if s ∈ witnesses then 3 else 0) := by
  classical
  have reverseIn (s : Segment K) (mem : s ∈ edges.toList.reverse) : s ∈ edges.toList :=
    List.mem_reverse.mp mem
  obtain ⟨_, _, all⟩ := all_orders_correct edges.toList.reverse
    (by simpa using edges.nodup_toList) (nc.mono reverseIn) (heights.mono reverseIn)
  obtain ⟨reference, _, valid⟩ := all edges.toList.reverse.length
  rw [List.take_length, List.reverse_reverse] at valid
  obtain ⟨id, cell, live, inside⟩ := valid.realizes_map.covers q off
  have bounds := valid.bounds live
  have provenance : cell.BoundsFrom edges.toList (IsVertex edges.toList) :=
    bounds.mono_vertices (fun _ h => by simpa using h)
  obtain ⟨witnesses, small, covers, keptOf⟩ := Trapezoid.exists_four_definers provenance
  refine ⟨witnesses, fun s mem => Finset.mem_toList.mp (covers s mem), small, ?_⟩
  intro s member old perm m n beforeValid u l upperFlag lowerFlag ran leaf target before after oldPath newPath
  have oldIn (t : Segment K) (mem : t ∈ old) : t ∈ edges.toList :=
    Finset.mem_toList.mpr (Finset.mem_erase.mp (Finset.mem_toList.mp (perm.mem_iff.mp mem))).2
  have insertedIn (t : Segment K) (mem : t ∈ s :: old) : t ∈ edges.toList := by
    rcases List.mem_cons.mp mem with rfl | oldMem
    · exact Finset.mem_toList.mpr member
    · exact oldIn t oldMem
  have fresh : s ∉ old := fun h =>
    (Finset.mem_erase.mp (Finset.mem_toList.mp (perm.mem_iff.mp h))).1 rfl
  obtain ⟨increases, atMostThree, noIncrease⟩ := insert_comparisons beforeValid fresh (nc.mono insertedIn)
    (heights.mono insertedIn) upperFlag lowerFlag ran Node.tieUp_child oldPath newPath
  refine ⟨increases, ?_⟩
  by_cases relevant : s ∈ witnesses
  · simpa [relevant] using atMostThree
  · have smaller (e : Segment K) (mem : e ∈ witnesses) : e ∈ old :=
      perm.mem_iff.mpr (Finset.mem_toList.mpr
        (Finset.mem_erase.mpr ⟨fun same => relevant (same ▸ mem), Finset.mem_toList.mp (covers e mem)⟩))
    obtain ⟨oldId, oldCell, oldLive, same⟩ := TrapezoidMap.cell_survives_deletion valid.realizes_map
      beforeValid.realizes_map nc heights oldIn live provenance (keptOf old smaller)
    have found := beforeValid.locates (show m.history.Contains oldId q from ⟨oldCell, oldLive, (same q).mp inside⟩)
    obtain ⟨_, reached⟩ := TrapezoidMap.SearchPath.of_walk found
    have atLeaf := (oldPath.unique reached).1
    subst oldId
    have unchanged := noIncrease oldCell oldLive (fun p hp struck =>
      valid.realizes_map.interiorOff live ((same p).mpr hp) (Or.inl ⟨s, Finset.mem_toList.mpr member, struck⟩))
    simp [relevant, unchanged]

private theorem exists_search_charge [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) (heights : DistinctVertexHeights edges.toList)
    (q : Point K) (off : ∀ s ⊆ edges, ¬ OnMapBoundary s.toList q) :
    ∃ charge : Finset (Segment K) → Segment K → Nat,
      (∀ s ⊆ edges, ∑ e ∈ s, charge s e ≤ 12) ∧
      ∀ s ⊆ edges, LastEdgeSearchBound q s (charge s) := by
  classical
  have witness (s : Finset (Segment K)) (within : s ⊆ edges) :=
    query_last_edge_candidates s
      (nc.mono (fun e mem => Finset.mem_toList.mpr (within (Finset.mem_toList.mp mem))))
      (heights.mono (fun e mem => Finset.mem_toList.mpr (within (Finset.mem_toList.mp mem))))
      q (off s within)
  let chosen (s : Finset (Segment K)) := if h : s ⊆ edges then Classical.choose (witness s h) else ∅
  have spec (s : Finset (Segment K)) (within : s ⊆ edges) :
      chosen s ⊆ s ∧ (chosen s).card ≤ 4 ∧
        LastEdgeSearchBound q s (fun e => if e ∈ chosen s then 3 else 0) := by
    simpa only [chosen, dite_eq_left within] using Classical.choose_spec (witness s within)
  refine ⟨fun s e => if e ∈ chosen s then 3 else 0, ?_, fun s sub => (spec s sub).2.2⟩
  intro s sub
  obtain ⟨included, bound, _⟩ := spec s sub
  have filter : s.filter (fun e => e ∈ chosen s) = chosen s := by
    ext e
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨included h, h⟩⟩
  rw [← Finset.sum_filter, filter]
  have size : ∑ _e ∈ chosen s, (3 : Nat) = 3 * (chosen s).card := by simp [Nat.mul_comm]
  omega

private theorem insertAll_search_charges [DecidableEq (Segment K)] {input : Finset (Segment K)} {q : Point K}
    {charge : Finset (Segment K) → Segment K → Nat}
    (charges : ∀ s ⊆ input, LastEdgeSearchBound q s (charge s))
    (offEdges : ∀ e ∈ input, ¬ e.OnSegment q)
    {m : LinkedMap K} {old : List (Segment K)} {commands : List (Insertion K)}
    (base : m.CorrectPrefix old) (flags : Insertion.CorrectFlags old commands)
    (distinct : ((commands.map (·.edge)).reverse ++ old).Nodup)
    (nc : NonCrossingPrefix ((commands.map (·.edge)).reverse ++ old))
    (heights : DistinctVertexHeights ((commands.map (·.edge)).reverse ++ old))
    (included : ∀ s ∈ (commands.map (·.edge)).reverse ++ old, s ∈ input)
    {leaf count : Nat} (root : m.history.SearchPath q Node.tieUp 0 leaf count) :
    ∃ n last cost, m.insertAll commands = some n ∧
      n.CorrectPrefix ((commands.map (·.edge)).reverse ++ old) ∧
      n.history.SearchPath q Node.tieUp 0 last cost ∧
      cost + reverseCharges charge old ≤ count + reverseCharges charge ((commands.map (·.edge)).reverse ++ old) := by
  induction commands generalizing m old leaf count with
  | nil => exact ⟨m, leaf, count, rfl, base, root, le_rfl⟩
  | cons cmd rest ih =>
    have concat : (((cmd :: rest).map (·.edge)).reverse ++ old) =
        (rest.map (·.edge)).reverse ++ cmd.edge :: old := by simp [List.reverse_cons, List.append_assoc]
    rw [concat] at distinct nc heights included ⊢
    have prefixDistinct := distinct.of_append_right
    have enters (s : Segment K) (mem : s ∈ cmd.edge :: old) :
        s ∈ (rest.map (·.edge)).reverse ++ cmd.edge :: old := List.mem_append_right _ mem
    obtain ⟨next, ran, correct⟩ := insert_correct base (List.nodup_cons.mp prefixDistinct).1
      (nc.mono enters) (heights.mono enters) flags.1 flags.2.1
    obtain ⟨nextLeaf, _, found, _, _⟩ := correct.weakLocates q (fun s h => offEdges s (included s (enters s h)))
    obtain ⟨nextCount, nextPath⟩ := TrapezoidMap.SearchPath.of_walk found
    let prefixSet := (cmd.edge :: old).toFinset
    have sub : prefixSet ⊆ input := fun _ h => included _ (enters _ (List.mem_toFinset.mp h))
    have order : (cmd.edge :: old).Perm prefixSet.toList := (List.toFinset_toList prefixDistinct).symm
    obtain ⟨member, tailOrder⟩ := reverseOrder_cons_iff.mp order
    have step := (charges prefixSet sub member tailOrder base flags.1 flags.2.1 ran root nextPath).2
    obtain ⟨endMap, last, cost, executed, valid, path, charged⟩ :=
      ih correct flags.2.2 distinct nc heights included nextPath
    refine ⟨endMap, last, cost, by simp [insertAll, ran, executed, Option.bind], valid, path, ?_⟩
    rw [reverseCharges] at charged
    change nextCount ≤ count + charge (cmd.edge :: old).toFinset cmd.edge at step
    omega

/-- Count internal decisions in an upper-tie query after the executable
root-based construction. The successful-run theorem guarantees a value
for admissible orders and the queries in its hypotheses. -/
def rootSearchComparisons (q : Point K) (commands : List (Insertion K)) : Option Nat :=
  (LinkedMap.empty.insertAll commands).bind fun m =>
    (m.history.walkCount q Node.tieUp 0 m.history.nodes.size).map Prod.snd

/-- Measure a search from a saved sink after the remaining insertions.
The replay obtains the reference sink at the earlier rank. -/
def cachedComparisons (q : Point K) (tie : Node K → Option Nat) (start : Nat)
    (commands : List (Insertion K)) : Option Nat := do
  let old ← (empty : LinkedMap K).insertAll (commands.take start)
  let (id, _) ← old.history.walkCount q tie 0 old.history.nodes.size
  let current ← old.insertAll (commands.drop start)
  let (_, count) ← current.history.walkCount q tie id current.history.nodes.size
  return count

/-- Backward search accounting restricted to the ranks between saving
the sink and using it gives exactly the harmonic interval as budget. -/
theorem uniform_cachedSearchComparisons_le [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) (heights : DistinctVertexHeights edges.toList)
    (q : Point K) (off : ∀ s ⊆ edges, ¬ OnMapBoundary s.toList q) (start : Nat) (fits : start ≤ edges.card)
    (annotate : List (Segment K) → List (Insertion K))
    (valid : ∀ order : List (Segment K), order.Perm edges.toList →
      (annotate order.reverse).map (·.edge) = order.reverse ∧ Insertion.CorrectFlags [] (annotate order.reverse)) :
    (∀ order ∈ edges.toList.permutations, (cachedComparisons q Node.tieUp start (annotate order.reverse)).isSome) ∧
      ((edges.toList.permutations.map (fun order =>
        (cachedComparisons q Node.tieUp start (annotate order.reverse)).getD 0)).sum : ℚ) / edges.card.factorial ≤
          12 * (harmonic edges.card - harmonic start) := by
  obtain ⟨charge, budget, charges⟩ := exists_search_charge edges nc heights q off
  have measured (order : List (Segment K)) (mem : order ∈ edges.toList.permutations) :
      ∃ count, cachedComparisons q Node.tieUp start (annotate order.reverse) = some count ∧
        count ≤ reverseCharges (chargeAfterRank start charge) order := by
    have perm := List.mem_permutations.mp mem
    obtain ⟨matching, flags⟩ := valid order perm
    let commands := annotate order.reverse
    let front := commands.take start
    let tail := commands.drop start
    let old := (front.map (·.edge)).reverse
    let recent := (tail.map (·.edge)).reverse
    have assembled : recent ++ old = order := by
      change (tail.map (·.edge)).reverse ++ (front.map (·.edge)).reverse = order
      rw [← List.reverse_append, ← List.map_append]
      simp [front, tail, commands, matching]
    have size : old.length = start := by
      have length : commands.length = edges.card := by
        simpa [commands, perm.length_eq] using congrArg List.length matching
      simp [old, front, length, Nat.min_eq_left fits]
    have nd : (recent ++ old).Nodup := assembled.symm ▸ perm.nodup_iff.mpr edges.nodup_toList
    have included (s : Segment K) (h : s ∈ recent ++ old) : s ∈ edges.toList := by
      exact perm.mem_iff.mp (assembled ▸ h)
    have oldIncluded (s : Segment K) (mem : s ∈ old ++ []) : s ∈ edges.toList :=
      included s (List.mem_append_right _ (by simpa using mem))
    have offEdges (s : Segment K) (mem : s ∈ edges) : ¬ s.OnSegment q :=
      fun hit => off edges (Finset.Subset.refl _) (Or.inl ⟨s, Finset.mem_toList.mpr mem, hit⟩)
    have root : (empty : LinkedMap K).history.SearchPath q Node.tieUp 0 0 0 := .done rfl
    obtain ⟨m, id, before, ranOld, oldStage, oldPath, _⟩ :=
      insertAll_search_charges charges offEdges (empty_endpointStage (K := K))
        (commands := front) (Insertion.correctFlags_take flags start) (by simpa [old] using nd.of_append_right)
        (nc.mono oldIncluded) (heights.mono oldIncluded) (fun s h => Finset.mem_toList.mp (oldIncluded s h)) root
    have nextFlags : Insertion.CorrectFlags old tail := by
      simpa [old, front, tail] using Insertion.correctFlags_drop flags start
    have base : m.CorrectPrefix old := by simpa using oldStage
    obtain ⟨n, _, after, ranNew, newStage, newPath, counted⟩ :=
      insertAll_search_charges charges offEdges base nextFlags nd
        (nc.mono included) (heights.mono included) (fun s h => Finset.mem_toList.mp (included s h)) oldPath
    have preserves := insertAll_preserves_decisions base nextFlags nd (nc.mono included) (heights.mono included) ranNew
    have oldFits := oldPath.fits oldStage.historyForward Node.tieUp_child
    have newFits := newPath.fits newStage.historyForward Node.tieUp_child
    have oldCount := oldPath.walkCount_eq (by omega : before < m.history.nodes.size)
    have newCount := newPath.walkCount_eq (by omega : after < n.history.nodes.size)
    have suffix := TrapezoidMap.walkCount_cached preserves newStage.historyForward Node.tieUp_child oldCount newCount
    have ran : cachedComparisons q Node.tieUp start commands = some (after - before) := by
      simp [cachedComparisons, ← show front = commands.take start from rfl,
        ← show tail = commands.drop start from rfl, ranOld, ranNew, oldCount, suffix.2, Option.bind]
    change after + reverseCharges charge old ≤ before + reverseCharges charge (recent ++ old) at counted
    rw [reverseCharges_afterRank_append charge recent old nd, size, assembled] at counted
    exact ⟨after - before, ran, by omega⟩
  refine ⟨fun order mem => by obtain ⟨_, ran, _⟩ := measured order mem; simp [ran], ?_⟩
  have comparison := List.sum_le_sum (l := edges.toList.permutations)
    (f := fun order => (cachedComparisons q Node.tieUp start (annotate order.reverse)).getD 0)
    (g := reverseCharges (chargeAfterRank start charge)) (fun order mem => by
      obtain ⟨_, ran, bound⟩ := measured order mem
      simpa [ran] using bound)
  have positive : (0 : ℚ) < edges.card.factorial := by exact_mod_cast Nat.factorial_pos edges.card
  apply (div_le_iff₀ positive).mpr
  have weighted := sum_reverseCharges_le_rankBudget edges (chargeAfterRank start charge)
    (fun rank => if start < rank then 12 else 0) (fun s sub => by
      by_cases lt : start < s.card <;> simp [chargeAfterRank, lt, budget s sub])
  rw [rankBudget_after_const 12 start edges.card fits] at weighted
  exact (Nat.cast_le.mpr comparison).trans weighted

/-- For a fixed input and query avoiding the boundary of every prefix,
the executable DAG uses at most `12 H_n` decisions in expectation.
The mean is over all permutations of the fixed input. -/
theorem uniform_rootSearchComparisons_le [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) (heights : DistinctVertexHeights edges.toList)
    (q : Point K) (off : ∀ s ⊆ edges, ¬ OnMapBoundary s.toList q)
    (annotate : List (Segment K) → List (Insertion K))
    (valid : ∀ order : List (Segment K), order.Perm edges.toList →
      (annotate order.reverse).map (·.edge) = order.reverse ∧ Insertion.CorrectFlags [] (annotate order.reverse)) :
    (∀ order ∈ edges.toList.permutations, (rootSearchComparisons q (annotate order.reverse)).isSome) ∧
      ((edges.toList.permutations.map (fun order =>
        (rootSearchComparisons q (annotate order.reverse)).getD 0)).sum : ℚ) / edges.card.factorial ≤
          12 * harmonic edges.card := by
  obtain ⟨charge, budget, charges⟩ := exists_search_charge edges nc heights q off
  have costs (order : List (Segment K)) (mem : order ∈ edges.toList.permutations) :
      ∃ count, rootSearchComparisons q (annotate order.reverse) = some count ∧ count ≤ reverseCharges charge order := by
    have perm := List.mem_permutations.mp mem
    obtain ⟨matching, flags⟩ := valid order perm
    have same : ((annotate order.reverse).map (·.edge)).reverse ++ [] = order := by simp [matching]
    have distinct : order.Nodup := perm.nodup_iff.mpr edges.nodup_toList
    have subset (s : Segment K) (h : s ∈ order) : s ∈ edges.toList := perm.mem_iff.mp h
    have root : (empty : LinkedMap K).history.SearchPath q Node.tieUp 0 0 0 := .done rfl
    have offEdges (s : Segment K) (mem : s ∈ edges) : ¬ s.OnSegment q :=
      fun hit => off edges (Finset.Subset.refl _) (Or.inl ⟨s, Finset.mem_toList.mpr mem, hit⟩)
    obtain ⟨m, _, count, ran, correct, path, cost⟩ :=
      insertAll_search_charges charges offEdges (empty_endpointStage (K := K)) flags
        (same.symm ▸ distinct) (same.symm ▸ nc.mono subset) (same.symm ▸ heights.mono subset)
        (same.symm ▸ fun s h => Finset.mem_toList.mp (subset s h)) root
    have fits := path.fits correct.historyForward Node.tieUp_child
    have measured := path.walkCount_eq (by simpa using fits : count < m.history.nodes.size)
    rw [same] at cost
    exact ⟨count, by simp [rootSearchComparisons, ran, measured], by simpa [reverseCharges] using cost⟩
  constructor
  · intro order mem
    obtain ⟨_, ran, _⟩ := costs order mem
    simp [ran]
  have compare (orders : List (List (Segment K))) (within : ∀ o ∈ orders, o ∈ edges.toList.permutations) :
      (orders.map (fun o => (rootSearchComparisons q (annotate o.reverse)).getD 0)).sum ≤
      (orders.map (reverseCharges charge)).sum := by
    induction orders with
    | nil => rfl
    | cons o rest ih =>
      obtain ⟨_, ran, bound⟩ := costs o (within _ (by simp))
      exact Nat.add_le_add (by simpa [ran] using bound) (ih (fun r hr => within r (by simp [hr])))
  have denominator : (0 : ℚ) < edges.card.factorial := by exact_mod_cast Nat.factorial_pos edges.card
  apply (div_le_iff₀ denominator).mpr
  have weighted := sum_reverseCharges_le_rankBudget edges charge (fun _ => 12) budget
  rw [rankBudget_const] at weighted
  exact ((Nat.cast_le (α := ℚ)).mpr (compare _ (fun _ h => h))).trans weighted

end Seidel.LinkedMap
