import Seidel.EndpointCost
import Seidel.PhasedBuild

namespace Seidel.Polygon

open scoped BigOperators
open LinkedMap (CorrectAnnotator cachedEndpointStepMeasure cachedEndpointComparisons phaseEndpointStepCost)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (P : Polygon K)

/-- Observe one actual phased endpoint search by reconstructing the two
indexed maps used by the phase. At `start` the real cyclic pass prepares
the hints; at `rank` the next insertion uses exactly those hints. -/
def phaseEndpointAt (start rank : Nat) (order : List P.Index) : Option Nat := do
  let i ← order[rank]?
  let ins ← (P.annotate order)[rank]?
  let phasePrefix := order.take start
  let fixed ← P.trapezoidateIndexed phasePrefix
  let cache ← fixed.cachePhase phasePrefix.reverse
  let hint ← cache.at i
  let current ← P.trapezoidateIndexed (order.take rank)
  current.map.insertionEndpointComparisonsFrom (P.edge i) hint.upper hint.lower ins.upperNew

omit [Field K] [IsStrictOrderedRing K] in
private theorem edgeAt_missing {order : List P.Index} (distinct : (order.map P.edge).Nodup) {rank : Nat} {i : P.Index}
    (iAt : order[rank]? = some i) : P.edge i ∉ (order.take rank).map P.edge := by
  have all : ((order.take rank).map P.edge ++ (order.drop rank).map P.edge).Nodup := by
    rwa [← List.map_append, List.take_append_drop]
  have dropHead : (order.drop rank).head? = some i := by simpa only [List.head?_drop] using iAt
  have inside : P.edge i ∈ (order.drop rank).map P.edge :=
    List.mem_map.mpr ⟨i, List.mem_of_head? dropHead, rfl⟩
  intro bad
  exact (List.nodup_append.mp all).2.2 _ bad _ inside rfl

/-- The geometric replay used by the expectation proof charges the search
using the same hint IDs as the executable boundary cache at that rank. -/
theorem phaseEndpointAt_eq_replay (simple : P.Simple) {order : List P.Index}
    (perm : (order.map P.edge).Perm P.edges) {start rank : Nat} (earlier : start ≤ rank) {i : P.Index}
    (iAt : order[rank]? = some i) {annotate : List (Segment K) → List (Insertion K)}
    (valid : CorrectAnnotator P.edges.toFinset annotate) :
    P.phaseEndpointAt start rank order =
      cachedEndpointStepMeasure annotate start (P.edge i) (((order.take rank).map P.edge).reverse) := by
  let placed := order.take rank
  let phasePrefix := order.take start
  let commands := P.annotate placed
  have decompose : placed.take start = phasePrefix := by simp [placed, phasePrefix, List.take_take, Nat.min_eq_left earlier]
  obtain ⟨fixed, fixedBuilt, fixedRaw, fixedVerified, fixedGood⟩ := P.trapezoidateIndexed_prefix_correct simple perm start
  obtain ⟨current, currentBuilt, currentRaw, _, _⟩ := P.trapezoidateIndexed_prefix_correct simple perm rank
  change P.trapezoidateIndexed phasePrefix = some fixed at fixedBuilt
  change P.trapezoidateIndexed placed = some current at currentBuilt
  have fixedCorrect : fixed.map.CorrectPrefix (phasePrefix.reverse.map P.edge) := by
    simpa [phasePrefix, List.map_reverse] using fixedGood
  have fixedInitial (empty : phasePrefix.reverse = []) : fixed = IndexedMap.empty P := by
    rewrite [List.reverse_eq_nil_iff.mp empty] at fixedBuilt
    exact (Option.some.inj fixedBuilt).symm
  obtain ⟨cache, cached, _, hints, _, _⟩ := IndexedMap.cachePhase_correct fixedVerified simple fixedCorrect fixedInitial
  have allDistinct : (order.map P.edge).Nodup := perm.nodup_iff.mpr P.edges_nodup
  have notPlaced : P.edge i ∉ placed.map P.edge := P.edgeAt_missing allDistinct iAt
  have absent : i ∉ phasePrefix.reverse := by
    intro bad
    apply notPlaced
    apply List.mem_map.mpr
    rw [← decompose] at bad
    exact ⟨i, (List.take_sublist start placed).subset (List.mem_reverse.mp bad), rfl⟩
  obtain ⟨hint, stored, near⟩ := hints i absent
  have part : (placed.map P.edge).Sublist (order.map P.edge) := (List.take_sublist rank order).map P.edge
  obtain ⟨matchReplay, flagsReplay⟩ := valid (placed.map P.edge) (part.nodup allDistinct)
    (fun s mem => List.mem_toFinset.mpr (perm.mem_iff.mp (part.subset mem)))
  obtain ⟨matchCommands, flagsCommands⟩ := P.annotate_spec placed
  have replayIsActual : annotate (placed.map P.edge) = commands :=
    Insertion.correctFlags_unique (matchReplay.trans matchCommands.symm) flagsReplay flagsCommands
  have rawOld : (LinkedMap.empty : LinkedMap K).insertAll (commands.take start) = some fixed.map := by
    unfold commands
    rw [P.annotate_take, decompose]
    exact fixedRaw
  have rawWhole : (LinkedMap.empty : LinkedMap K).insertAll commands = some current.map := currentRaw
  have rawRest : fixed.map.insertAll (commands.drop start) = some current.map := by
    rw [← List.take_append_drop start commands, LinkedMap.insertAll_append, rawOld, Option.bind_some] at rawWhole
    exact rawWhole
  obtain ⟨matched, allFlags⟩ := P.annotate_spec order
  have size : (P.annotate order).length = order.length := by simpa using congrArg List.length matched
  have idx := (List.getElem?_eq_some_iff.mp iAt).1
  have haveIns : rank < (P.annotate order).length := by rwa [size]
  let ins := (P.annotate order)[rank]
  have insAt : (P.annotate order)[rank]? = some ins := List.getElem?_eq_getElem haveIns
  have edge : ins.edge = P.edge i := by
    have same := congrArg (fun (l : List (Segment K)) => l[rank]?) matched
    simpa only [List.getElem?_map, insAt, iAt, Option.map_some, Option.some.injEq] using same
  have flag : ins.upperNew = true ↔ ¬ IsVertex (placed.map P.edge).reverse (P.edge i).upper := by
    have tail := Insertion.correctFlags_drop allFlags rank
    have cmdHead : ((P.annotate order).drop rank).head? = some ins := by simpa only [List.head?_drop] using insAt
    obtain ⟨rest, cut⟩ := List.head?_eq_some_iff.mp cmdHead
    rw [List.map_take, matched, cut] at tail
    simpa only [edge, List.append_nil, ← List.map_take, placed] using tail.1
  classical
  have upperFlag : decide (¬ IsVertex (placed.map P.edge).reverse (P.edge i).upper) = ins.upperNew :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans flag.symm)
  have oldUpper := near.1
  have oldLower := near.2
  change fixed.map.history.locateAlongFrom 0 (P.edge i).upper
    ⟨-(P.edge i).direction.x, -(P.edge i).direction.y⟩ = some hint.upper at oldUpper
  change fixed.map.history.locateAlongFrom 0 (P.edge i).lower (P.edge i).direction = some hint.lower at oldLower
  change P.phaseEndpointAt start rank order = cachedEndpointStepMeasure annotate start (P.edge i) (placed.map P.edge).reverse
  simp only [phaseEndpointAt, iAt, insAt, ← show phasePrefix = order.take start from rfl,
    ← show placed = order.take rank from rfl, fixedBuilt, currentBuilt, cached, stored, bind, Option.bind,
    cachedEndpointStepMeasure, upperFlag, List.reverse_reverse, replayIsActual, cachedEndpointComparisons,
    rawOld, rawRest, oldUpper, oldLower]

/-- Sum the observed endpoint choices in one phase interval. -/
def phaseEndpointCount (start finish : Nat) (order : List P.Index) : Nat :=
  ∑ rank ∈ Finset.Ico start finish, (P.phaseEndpointAt start rank order).getD 0

theorem phaseEndpointCount_eq_charges (simple : P.Simple) {order : List P.Index}
    (perm : (order.map P.edge).Perm P.edges) (start finish : Nat) (fits : finish ≤ order.length)
    {annotate : List (Segment K) → List (Insertion K)} (valid : CorrectAnnotator P.edges.toFinset annotate) :
    P.phaseEndpointCount start finish order =
      reverseStepCost (phaseEndpointStepCost annotate start finish) (order.map P.edge).reverse := by
  unfold phaseEndpointCount
  rw [reverseStepCost_byRank, List.length_map]
  have range : (Finset.range order.length).filter (fun r => start ≤ r ∧ r < finish) = Finset.Ico start finish := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← range, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro rank mem
  have within := Finset.mem_range.mp mem
  let i := order[rank]
  have looked : order[rank]? = some i := List.getElem?_eq_getElem within
  have len : ((order.map P.edge).take rank).reverse.length = rank := by simp [within.le]
  by_cases active : start ≤ rank ∧ rank < finish
  · have exactCost := P.phaseEndpointAt_eq_replay simple perm active.1 looked valid
    simp [List.getElem?_map, looked, phaseEndpointStepCost, len, active, exactCost, List.map_take]
  · simp [List.getElem?_map, looked, phaseEndpointStepCost, len, active]

noncomputable def specificationAnnotate (order : List (Segment K)) : List (Insertion K) :=
  Classical.choose (Insertion.exists_correctFlags [] order)

omit [Field K] [IsStrictOrderedRing K] in
theorem specificationAnnotate_correct (input : Finset (Segment K)) :
    CorrectAnnotator input specificationAnnotate := by
  intro order _ _
  exact Classical.choose_spec (Insertion.exists_correctFlags [] order)

/-- Every in-range observation of a scheduled endpoint search succeeds. -/
theorem phaseEndpointAt_isSome (simple : P.Simple) {order : List P.Index}
    (perm : (order.map P.edge).Perm P.edges) {start rank : Nat} (earlier : start ≤ rank)
    (within : rank < order.length) : (P.phaseEndpointAt start rank order).isSome := by
  let i := order[rank]
  have iAt : order[rank]? = some i := List.getElem?_eq_getElem within
  let past := ((order.take rank).map P.edge).reverse
  let preceding := past.toFinset
  let input := P.edges.toFinset
  have sorted := perm.nodup_iff.mpr P.edges_nodup
  have part := ((List.take_sublist rank order).map P.edge).nodup sorted
  have pastDistinct : past.Nodup := List.nodup_reverse.mpr part
  have listing : past.Perm preceding.toList := (List.toFinset_toList pastDistinct).symm
  have pSize : preceding.card = rank := by
    rw [List.toFinset_card_of_nodup pastDistinct]
    simp [past, within.le]
  have absent : P.edge i ∉ preceding := by
    simpa only [preceding, List.mem_toFinset, past, List.mem_reverse] using P.edgeAt_missing sorted iAt
  have inc : preceding ⊆ input := by
    intro s mem
    exact List.mem_toFinset.mpr (perm.mem_iff.mp (((List.take_sublist rank order).map P.edge).subset
      (List.mem_reverse.mp (List.mem_toFinset.mp mem))))
  have all (s : Segment K) (mem : s ∈ P.edge i :: preceding.toList) : s ∈ P.edges := by
    rcases List.mem_cons.mp mem with rfl | inPast
    · exact List.mem_ofFn.mpr ⟨i, rfl⟩
    · exact List.mem_toFinset.mp (inc (Finset.mem_toList.mp inPast))
  have fixed := LinkedMap.fixed_predecessor_cached_bound (specificationAnnotate_correct input) inc absent
    ((P.noncrossing_edges simple).mono all) (P.distinct_edge_heights.mono all) start (pSize.symm ▸ earlier)
  obtain ⟨value, ran⟩ := fixed.1 past (List.mem_permutations.mpr listing)
  rw [P.phaseEndpointAt_eq_replay simple perm earlier iAt (specificationAnnotate_correct input), ran]
  rfl

/-- Uniform edge orders, with all queries chosen by the next inserted edge,
have the harmonic interval bound for the executable cache and evaluator. -/
theorem uniform_phaseEndpointCount_le (simple : P.Simple) (start finish : Nat) (fits : finish ≤ P.vertices.size) :
    let orders := (List.finRange P.vertices.size).permutations
    ((orders.map (P.phaseEndpointCount start finish)).sum : ℚ) / P.vertices.size.factorial ≤
      phaseEndpointBudget start finish := by
  let orders := (List.finRange P.vertices.size).permutations
  let input := P.edges.toFinset
  have annotated := specificationAnnotate_correct input
  have inputPerm : P.edges.Perm input.toList := by
    apply (List.perm_ext_iff_of_nodup P.edges_nodup input.nodup_toList).mpr
    intro s
    simp [input]
  have card : input.card = P.vertices.size := by
    change P.edges.toFinset.card = _
    rw [List.toFinset_card_of_nodup P.edges_nodup]
    simp [edges]
  have distribution : (orders.map (List.map P.edge)).Perm input.toList.permutations := by
    simpa only [orders, List.map_permutations, ← List.ofFn_eq_map, edges] using inputPerm.permutations
  have reversed := (distribution.map List.reverse).trans (permutations_reversed _ input.nodup_toList)
  have each (o : List P.Index) (mem : o ∈ orders) :
      P.phaseEndpointCount start finish o =
        reverseStepCost (phaseEndpointStepCost specificationAnnotate start finish) (o.map P.edge).reverse := by
    have chosen := List.mem_permutations.mp mem
    have perm : (o.map P.edge).Perm P.edges := by simpa only [edges, List.ofFn_eq_map] using chosen.map P.edge
    have size : o.length = P.vertices.size := by simpa using chosen.length_eq
    exact P.phaseEndpointCount_eq_charges simple perm start finish (size.symm ▸ fits) annotated
  have mapped := List.map_congr_left (l := orders) each
  have sumEq := (reversed.map (reverseStepCost (phaseEndpointStepCost specificationAnnotate start finish))).sum_eq
  rw [List.map_map, List.map_map, Function.comp_def, Function.comp_def] at sumEq
  change (((orders.map (P.phaseEndpointCount start finish)).sum : ℕ) : ℚ) / _ ≤ _
  rw [mapped, sumEq, ← card]
  exact LinkedMap.uniform_phaseEndpointStepCosts_le input
    ((P.noncrossing_edges simple).mono (fun _ => inputPerm.mem_iff.mpr))
    (P.distinct_edge_heights.mono (fun _ => inputPerm.mem_iff.mpr))
    specificationAnnotate annotated start finish (card.symm ▸ fits)

/-- Endpoint decision total for a complete schedule, as measured at its
actual insertion ranks. -/
def phasedEndpointCount (schedule : List Nat) (order : List P.Index) : Nat :=
  ((phaseIntervals 0 schedule).map (fun p => P.phaseEndpointCount p.1 p.2 order)).sum

theorem uniform_phasedEndpointCount_le (simple : P.Simple) (schedule : List Nat) (fits : schedule.sum ≤ P.vertices.size) :
    let orders := (List.finRange P.vertices.size).permutations
    ((orders.map (P.phasedEndpointCount schedule)).sum : ℚ) / P.vertices.size.factorial ≤
      ((phaseIntervals 0 schedule).map (fun p => phaseEndpointBudget p.1 p.2)).sum := by
  let orders := (List.finRange P.vertices.size).permutations
  have sumBounds (phases : List (Nat × Nat)) (inRange : ∀ p ∈ phases, p.2 ≤ P.vertices.size) :
      ((orders.map (fun o => (phases.map (fun p => P.phaseEndpointCount p.1 p.2 o)).sum)).sum : ℚ) /
          P.vertices.size.factorial ≤ (phases.map (fun p => phaseEndpointBudget p.1 p.2)).sum := by
    induction phases with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, List.sum_map_add, Nat.cast_add, add_div]
      exact add_le_add (P.uniform_phaseEndpointCount_le simple p.1 p.2 (inRange p List.mem_cons_self))
        (ih (fun q mem => inRange q (List.mem_cons_of_mem _ mem)))
  exact sumBounds _ (fun p mem => ((phaseIntervals_between 0 schedule p mem).2.2).trans (by simpa using fits))

/-- The actual cached endpoint decisions under the computed logarithmic
schedule have an explicit `n log* n` expectation bound. -/
theorem uniform_logarithmicEndpointCount_le (simple : P.Simple) :
    let orders := (List.finRange P.vertices.size).permutations
    ((orders.map (P.phasedEndpointCount (logarithmicPhaseSizes P.vertices.size))).sum : ℚ) /
      P.vertices.size.factorial ≤ (73 * (P.vertices.size : ℚ)) * (logStar2 P.vertices.size + 1 : Nat) :=
  (P.uniform_phasedEndpointCount_le simple _ (logarithmicPhaseSizes_sum _).le).trans
    (logarithmicPhaseSizes_total_budget _)

end Seidel.Polygon
