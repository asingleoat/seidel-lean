import Seidel.PhaseEndpointCost
import Seidel.PhaseTraceCost
import Seidel.HistoryCost
import Seidel.ThreadCost
import Seidel.RandomizedBuild
import Seidel.StorageWork

namespace Seidel.Polygon

open LinkedMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (P : Polygon K)

omit [Field K] [IsStrictOrderedRing K] in
private theorem edgeSet_card : P.edges.toFinset.card = P.vertices.size := by
  rw [List.toFinset_card_of_nodup P.edges_nodup]
  simp [edges]

omit [Field K] [IsStrictOrderedRing K] in
private theorem edgeSet_perm : P.edges.Perm P.edges.toFinset.toList :=
  (List.perm_ext_iff_of_nodup P.edges_nodup (Finset.nodup_toList _)).mpr (by simp)

omit [Field K] [IsStrictOrderedRing K] in
private theorem indexedAnnotations_sum (charge : List (Insertion K) → Nat) :
    (((List.finRange P.vertices.size).permutations).map (fun o => charge (P.annotate o))).sum =
      ((P.edges.toFinset.toList.permutations).map (fun o => charge (specificationAnnotate o.reverse))).sum := by
  let orders := (List.finRange P.vertices.size).permutations
  have first : (orders.map (List.map P.edge)).Perm P.edges.toFinset.toList.permutations := by
    simpa only [orders, List.map_permutations, ← List.ofFn_eq_map, edges] using P.edgeSet_perm.permutations
  have uniform := (first.map List.reverse).trans (permutations_reversed _ (Finset.nodup_toList _))
  have values : orders.map (fun o => charge (P.annotate o)) =
      orders.map (fun o => charge (specificationAnnotate (o.map P.edge))) := by
    apply List.map_congr_left
    intro order mem
    obtain ⟨same, valid⟩ := P.annotate_spec order
    obtain ⟨sameSpec, validSpec⟩ := specificationAnnotate_correct P.edges.toFinset (order.map P.edge)
      (by
        have distinct := (List.mem_permutations.mp mem).nodup_iff.mpr (List.nodup_finRange _)
        exact distinct.map P.edge_injective)
      (fun s h => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    rw [Insertion.correctFlags_unique (same.trans sameSpec.symm) valid validSpec]
  have sums := (uniform.map (fun o => charge (specificationAnnotate o.reverse))).sum_eq
  rw [List.map_map, List.map_map, Function.comp_def, Function.comp_def] at sums
  rw [values]
  simpa only [List.reverse_reverse] using sums

/-- Total threading rows in the common indexed insertion sequence. -/
def constructionRows (order : List P.Index) : Nat :=
  (((empty : LinkedMap K).insertAllWithThreadCount (P.annotate order)).map Prod.snd).getD 0

/-- Number of allocated history slots after building the indicated prefix. -/
def constructionSlots (order : List P.Index) : Nat := rootHistorySlots (P.annotate order)

theorem uniform_constructionRows_le (simple : P.Simple) :
    let orders := (List.finRange P.vertices.size).permutations
    ((orders.map P.constructionRows).sum : ℚ) / P.vertices.size.factorial ≤ 5 * (P.vertices.size : ℚ) := by
  let input := P.edges.toFinset
  have nc := (P.noncrossing_edges simple).mono (fun _ => P.edgeSet_perm.mem_iff.mpr)
  have height := P.distinct_edge_heights.mono (fun _ => P.edgeSet_perm.mem_iff.mpr)
  have bound := (uniform_forwardThreadCount_le input nc height specificationAnnotate (specificationAnnotate_correct input)).2
  let cost (commands : List (Insertion K)) := (((empty : LinkedMap K).insertAllWithThreadCount commands).map Prod.snd).getD 0
  change (((((List.finRange P.vertices.size).permutations.map (fun o => cost (P.annotate o))).sum : ℕ) : ℚ) / _) ≤ _
  rw [P.indexedAnnotations_sum cost, ← P.edgeSet_card]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using bound

theorem uniform_constructionSlots_le (simple : P.Simple) :
    let orders := (List.finRange P.vertices.size).permutations
    ((orders.map P.constructionSlots).sum : ℚ) / P.vertices.size.factorial ≤ 1 + 14 * (P.vertices.size : ℚ) := by
  let input := P.edges.toFinset
  have nc := (P.noncrossing_edges simple).mono (fun _ => P.edgeSet_perm.mem_iff.mpr)
  have height := P.distinct_edge_heights.mono (fun _ => P.edgeSet_perm.mem_iff.mpr)
  have valid (order : List (Segment K)) (perm : order.Perm input.toList) :=
    specificationAnnotate_correct input order.reverse (List.nodup_reverse.mpr (perm.nodup_iff.mpr input.nodup_toList))
      (fun s hs => Finset.mem_toList.mp (perm.mem_iff.mp (List.mem_reverse.mp hs)))
  have bound := sum_uniform_rootHistorySlots_le input nc height specificationAnnotate valid
  change (((((List.finRange P.vertices.size).permutations.map (fun o => rootHistorySlots (P.annotate o))).sum : ℕ) : ℚ) / _) ≤ _
  rw [P.indexedAnnotations_sum rootHistorySlots, ← P.edgeSet_card]
  have positive : (0 : ℚ) < input.card.factorial := by exact_mod_cast Nat.factorial_pos _
  apply (div_le_iff₀ positive).mpr
  exact_mod_cast bound

private theorem constructionSlots_take_le (simple : P.Simple) {order : List P.Index}
    (perm : (order.map P.edge).Perm P.edges) (rank : Nat) : P.constructionSlots (order.take rank) ≤ P.constructionSlots order := by
  obtain ⟨old, prefixRun, _⟩ := P.trapezoidate_prefix_correct simple perm rank
  obtain ⟨full, fullRun, _⟩ := P.trapezoidate_prefix_correct simple perm order.length
  rw [List.take_length] at fullRun
  let commands := P.annotate order
  have oldRun : (empty : LinkedMap K).insertAll (commands.take rank) = some old := by
    simp only [commands, P.annotate_take]
    exact prefixRun
  have entire : (empty : LinkedMap K).insertAll commands = some full := fullRun
  have remaining : old.insertAll (commands.drop rank) = some full := by
    rw [← List.take_append_drop rank commands, insertAll_append, oldRun, Option.bind_some] at entire
    exact entire
  simp only [constructionSlots, rootHistorySlots]
  change ((P.trapezoidate (order.take rank)).map _).getD _ ≤ ((P.trapezoidate order).map _).getD _
  rw [prefixRun, fullRun, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some]
  exact insertAll_nodes_mono remaining

/-- Read-only tracing rows across all cache refreshes. -/
def phasedTraceRows (schedule : List Nat) (order : List P.Index) : Nat :=
  ((phaseIntervals 0 schedule).map (fun p => (P.phaseTraceRows p.1 order).getD 0)).sum

/-- History slots available to the cache-building scan across all phases.
The initial empty-cache shortcut can only decrease this count. -/
def phasedScanSlots (schedule : List Nat) (order : List P.Index) : Nat :=
  ((phaseIntervals 0 schedule).map (fun p => P.constructionSlots (order.take p.1))).sum

omit [Field K] [IsStrictOrderedRing K] in
private theorem mean_observed_sum_le (orders : List (List P.Index)) (phases : List (Nat × Nat))
    (charge : Nat × Nat → List P.Index → Nat) (cap : ℚ)
    (each : ∀ p ∈ phases, ((orders.map (charge p)).sum : ℚ) / P.vertices.size.factorial ≤ cap) :
    ((orders.map (fun o => (phases.map fun p => charge p o).sum)).sum : ℚ) / P.vertices.size.factorial ≤
      cap * phases.length := by
  induction phases with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, Nat.cast_add, add_div, List.length_cons,
      Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact (add_le_add (each p List.mem_cons_self) (ih fun q mem => each q (List.mem_cons_of_mem _ mem))).trans_eq (add_comm _ _)

theorem uniform_phasedTraceRows_le (simple : P.Simple) (schedule : List Nat) (fits : schedule.sum ≤ P.vertices.size) :
    let orders := (List.finRange P.vertices.size).permutations
    ((orders.map (P.phasedTraceRows schedule)).sum : ℚ) / P.vertices.size.factorial ≤
      (5 * (P.vertices.size : ℚ)) * schedule.length := by
  let orders := (List.finRange P.vertices.size).permutations
  have positive : (0 : ℚ) < P.vertices.size.factorial := by exact_mod_cast Nat.factorial_pos _
  have each (p : Nat × Nat) (mem : p ∈ phaseIntervals 0 schedule) :
      ((orders.map (fun o => (P.phaseTraceRows p.1 o).getD 0)).sum : ℚ) / P.vertices.size.factorial ≤
        5 * (P.vertices.size : ℚ) := by
    obtain ⟨_, smaller, ends⟩ := phaseIntervals_between 0 schedule p mem
    have validRank : p.1 ≤ P.vertices.size := smaller.trans (ends.trans (by simpa using fits))
    apply (div_le_iff₀ positive).mpr
    have b := (P.sum_uniform_phaseTraceRows_le simple validRank).2
    exact_mod_cast b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  change ((orders.map (fun o => ((phaseIntervals 0 schedule).map (fun p => (P.phaseTraceRows p.1 o).getD 0)).sum)).sum : ℚ) / _ ≤ _
  simpa only [phaseIntervals_length] using P.mean_observed_sum_le orders (phaseIntervals 0 schedule)
    (fun p o => (P.phaseTraceRows p.1 o).getD 0) (5 * (P.vertices.size : ℚ)) each

theorem uniform_phasedScanSlots_le (simple : P.Simple) (schedule : List Nat) :
    let orders := (List.finRange P.vertices.size).permutations
    ((orders.map (P.phasedScanSlots schedule)).sum : ℚ) / P.vertices.size.factorial ≤
      (1 + 14 * (P.vertices.size : ℚ)) * schedule.length := by
  let orders := (List.finRange P.vertices.size).permutations
  have each (p : Nat × Nat) (_ : p ∈ phaseIntervals 0 schedule) :
      ((orders.map (fun o => P.constructionSlots (o.take p.1))).sum : ℚ) / P.vertices.size.factorial ≤
        1 + 14 * (P.vertices.size : ℚ) := by
    have compared := List.sum_le_sum (l := orders) (f := fun o => P.constructionSlots (o.take p.1))
      (g := P.constructionSlots) (fun o mem => by
        have perm : (o.map P.edge).Perm P.edges := by
          simpa only [edges, List.ofFn_eq_map] using (List.mem_permutations.mp mem).map P.edge
        exact P.constructionSlots_take_le simple perm p.1)
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr compared) (by positivity)).trans (P.uniform_constructionSlots_le simple)
  change ((orders.map (fun o => ((phaseIntervals 0 schedule).map (fun p => P.constructionSlots (o.take p.1))).sum)).sum : ℚ) / _ ≤ _
  simpa only [phaseIntervals_length] using P.mean_observed_sum_le orders (phaseIntervals 0 schedule)
    (fun p o => P.constructionSlots (o.take p.1)) (1 + 14 * (P.vertices.size : ℚ)) each

/-- Fixed costs for source-level word/field RAM operations. `phaseEdge`
covers indexed phase setup and one boundary scan per phase. `edgeSetup`
covers input setup, bounded random draws, fresh walls, and linear final
work. `finalSlot` covers scanning the final indexed table. -/
structure WorkCoefficients where
  decision : Nat
  insertionRow : Nat
  traceRow : Nat
  scanSlot : Nat
  phaseEdge : Nat
  edgeSetup : Nat
  finalSlot : Nat

/-- Weighted operation charges under the computed logarithmic schedule. -/
def logarithmicWork (w : WorkCoefficients) (order : List P.Index) : Nat :=
  let n := P.vertices.size
  let schedule := logarithmicPhaseSizes n
  w.decision * P.phasedEndpointCount schedule order + w.insertionRow * P.constructionRows order +
    w.traceRow * P.phasedTraceRows schedule order + w.scanSlot * P.phasedScanSlots schedule order +
    w.phaseEdge * (n * schedule.length) + w.edgeSetup * (n + 1) + w.finalSlot * P.constructionSlots order

/-- Finite mean over the complete uniform permutation ensemble. -/
def uniformMean (f : List P.Index → Nat) : ℚ :=
  (((List.finRange P.vertices.size).permutations.map f).sum : ℚ) / P.vertices.size.factorial

omit [Field K] [IsStrictOrderedRing K] in
theorem uniformMean_add (f g : List P.Index → Nat) :
    P.uniformMean (fun order => f order + g order) = P.uniformMean f + P.uniformMean g := by
  simp [uniformMean, List.sum_map_add, add_div]

omit [Field K] [IsStrictOrderedRing K] in
theorem uniformMean_scale (k : Nat) (f : List P.Index → Nat) :
    P.uniformMean (fun order => k * f order) = (k : ℚ) * P.uniformMean f := by
  have sum (xs : List (List P.Index)) : (xs.map (fun order => k * f order)).sum = k * (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons h t ih => simp [ih, Nat.mul_add]
  simp [uniformMean, sum, mul_div_assoc]

omit [Field K] [IsStrictOrderedRing K] in
theorem uniformMean_constant (k : Nat) : P.uniformMean (fun _ => k) = (k : ℚ) := by
  unfold uniformMean
  let orders := (List.finRange P.vertices.size).permutations
  have count : orders.length = P.vertices.size.factorial := by simp [orders, List.length_permutations]
  change (((orders.map (Function.const _ k)).sum : ℕ) : ℚ) / _ = _
  rw [List.map_const, List.sum_replicate, count, nsmul_eq_mul]
  push_cast
  have positive : (0 : ℚ) < P.vertices.size.factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

omit [Field K] [IsStrictOrderedRing K] in
theorem uniformMean_le_of_le {f g : List P.Index → Nat}
    (bound : ∀ order ∈ (List.finRange P.vertices.size).permutations, f order ≤ g order) :
    P.uniformMean f ≤ P.uniformMean g :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (List.sum_le_sum bound)) (by positivity)

/-- Explicit fixed-input mean bound for the source-level charges of the
logarithmic construction, including table extraction and linear final work. -/
theorem uniform_logarithmicWork_le (simple : P.Simple) (w : WorkCoefficients) :
    P.uniformMean (P.logarithmicWork w) ≤
      let n : ℚ := P.vertices.size
      let p : ℚ := (logStar2 P.vertices.size + 1 : Nat)
      w.decision * (73 * n * p) + w.insertionRow * (5 * n) +
        w.traceRow * (5 * n * p) + w.scanSlot * ((1 + 14 * n) * p) +
        w.phaseEdge * (n * p) + w.edgeSetup * (n + 1) + w.finalSlot * (1 + 14 * n) := by
  let schedule := logarithmicPhaseSizes P.vertices.size
  have fits : schedule.sum ≤ P.vertices.size := (logarithmicPhaseSizes_sum _).le
  have pos : 0 < P.vertices.size := by have h := P.atLeastThree; omega
  have length : schedule.length = logStar2 P.vertices.size + 1 := logarithmicPhaseSizes_length pos
  have endpoint := P.uniform_logarithmicEndpointCount_le simple
  have rows := P.uniform_constructionRows_le simple
  have trace := P.uniform_phasedTraceRows_le simple schedule fits
  have scan := P.uniform_phasedScanSlots_le simple schedule
  have slots := P.uniform_constructionSlots_le simple
  rw [length] at trace scan
  simp only [Nat.cast_add, Nat.cast_one] at endpoint trace scan
  change P.uniformMean (fun o => w.decision * P.phasedEndpointCount schedule o + w.insertionRow * P.constructionRows o +
    w.traceRow * P.phasedTraceRows schedule o + w.scanSlot * P.phasedScanSlots schedule o +
    w.phaseEdge * (P.vertices.size * schedule.length) + w.edgeSetup * (P.vertices.size + 1) + w.finalSlot * P.constructionSlots o) ≤ _
  simp only [uniformMean_add, uniformMean_scale, uniformMean_constant, length, Nat.cast_add, Nat.cast_one]
  gcongr <;> assumption

omit [Field K] [IsStrictOrderedRing K] in
/-- Charging the outcomes of the executable bounded-draw shuffle gives
the uniform mean used in the construction analysis. -/
theorem drawEdgeOrder_mean (charge : List P.Index → Nat) :
    (((P.drawEdgeOrder (fun k => List.finRange (k + 2))).map charge).sum : ℚ) / P.vertices.size.factorial =
      P.uniformMean charge := by
  rw [(P.drawEdgeOrder_uniform.map charge).sum_eq, uniformMean]

/-- Constant in the expected `n log* n` bound for fixed operation costs. -/
def WorkCoefficients.linearConstant (w : WorkCoefficients) : Nat :=
  73 * w.decision + 5 * w.insertionRow + 5 * w.traceRow + 14 * w.scanSlot +
    w.phaseEdge + w.edgeSetup + 14 * w.finalSlot

/-- The measured source-level charges of the randomized logarithmic
construction are bounded by a fixed multiple of `(n+1)(1+log₂* n)`.
The mean is taken over the outcomes of the same bounded-draw sampler. -/
theorem randomized_logarithmicWork_le (simple : P.Simple) (w : WorkCoefficients) :
    (((P.drawEdgeOrder (fun k => List.finRange (k + 2))).map (P.logarithmicWork w)).sum : ℚ) /
      P.vertices.size.factorial ≤
      (w.linearConstant : ℚ) * (P.vertices.size + 1 : Nat) * (logStar2 P.vertices.size + 1 : Nat) := by
  rw [P.drawEdgeOrder_mean]
  apply (P.uniform_logarithmicWork_le simple w).trans
  let n : ℚ := P.vertices.size
  let p : ℚ := (logStar2 P.vertices.size + 1 : Nat)
  let cap := (n + 1) * p
  have npos : 0 ≤ n := by unfold n; positivity
  have pOne : 1 ≤ p := by unfold p; exact_mod_cast (Nat.le_add_left 1 (logStar2 P.vertices.size))
  have ppos : 0 ≤ p := zero_le_one.trans pOne
  have capN : n ≤ cap := by
    unfold cap
    calc n ≤ n + 1 := by linarith
      _ ≤ (n + 1) * p := le_mul_of_one_le_right (by positivity) pOne
  have capSetup : n + 1 ≤ cap := by
    unfold cap
    exact le_mul_of_one_le_right (by positivity) pOne
  have onePhase : n * p ≤ cap := mul_le_mul_of_nonneg_right (by linarith) ppos
  have history : 1 + 14 * n ≤ 14 * (n + 1) := by linarith
  have historyPhase := mul_le_mul_of_nonneg_right history ppos
  have historyOnce := history.trans (mul_le_mul_of_nonneg_left capSetup (by norm_num : (0 : ℚ) ≤ 14))
  change (w.decision : ℚ) * (73 * n * p) + w.insertionRow * (5 * n) + w.traceRow * (5 * n * p) +
    w.scanSlot * ((1 + 14 * n) * p) + w.phaseEdge * (n * p) + w.edgeSetup * (n + 1) + w.finalSlot * (1 + 14 * n) ≤ _
  calc
    _ ≤ (w.decision : ℚ) * (73 * cap) + w.insertionRow * (5 * cap) + w.traceRow * (5 * cap) +
          w.scanSlot * (14 * cap) + w.phaseEdge * cap + w.edgeSetup * cap + w.finalSlot * (14 * cap) := by
        have a : 73 * n * p ≤ 73 * cap := by linarith [mul_le_mul_of_nonneg_left onePhase (by norm_num : (0 : ℚ) ≤ 73)]
        have b : 5 * n * p ≤ 5 * cap := by linarith [mul_le_mul_of_nonneg_left onePhase (by norm_num : (0 : ℚ) ≤ 5)]
        have c : (1 + 14 * n) * p ≤ 14 * cap := by simpa only [cap, mul_assoc] using historyPhase
        gcongr
    _ = _ := by
      simp only [WorkCoefficients.linearConstant, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      unfold cap n p
      push_cast
      ring

/-- Observe the maximum stored map size over the complete insertion order. -/
def peakStoredRecords (order : List P.Index) : Nat :=
  (List.range (order.length + 1)).foldl (fun peak rank =>
    max peak (((P.trapezoidateIndexed (order.take rank)).map IndexedMap.storedRecords).getD 0)) 0

private theorem peakStoredRecords_le (simple : P.Simple) {order : List P.Index}
    (perm : (order.map P.edge).Perm P.edges) : P.peakStoredRecords order ≤ 7 * P.constructionSlots order := by
  let cap := 7 * P.constructionSlots order
  let slots (rank : Nat) := ((P.trapezoidateIndexed (order.take rank)).map IndexedMap.storedRecords).getD 0
  have one (rank : Nat) : slots rank ≤ cap := by
    obtain ⟨m, ran, raw, bound⟩ := IndexedMap.prefix_storedRecords_le P simple perm rank
    have allocated : P.constructionSlots (order.take rank) = m.map.history.nodes.size := by
      simp only [constructionSlots, rootHistorySlots]
      change ((P.trapezoidate (order.take rank)).map _).getD _ = _
      rw [raw, Option.map_some, Option.getD_some]
    simp only [slots, ran, Option.map_some, Option.getD_some]
    exact bound.trans (by rw [← allocated]; exact Nat.mul_le_mul_left 7 (P.constructionSlots_take_le simple perm rank))
  have maximum (ranks : List Nat) (seed : Nat) (fits : seed ≤ cap) :
      ranks.foldl (fun peak rank => max peak (slots rank)) seed ≤ cap := by
    induction ranks generalizing seed with
    | nil => exact fits
    | cons i rest ih => exact ih _ (max_le fits (one i))
  exact maximum _ 0 (Nat.zero_le _)

/-- The peak stored indexed map uses linear space in expectation over
the executable bounded-draw shuffle. -/
theorem randomized_peakStoredRecords_le (simple : P.Simple) :
    (((P.drawEdgeOrder (fun k => List.finRange (k + 2))).map P.peakStoredRecords).sum : ℚ) /
      P.vertices.size.factorial ≤ 7 * (1 + 14 * (P.vertices.size : ℚ)) := by
  rw [P.drawEdgeOrder_mean]
  let orders := (List.finRange P.vertices.size).permutations
  have sums := List.sum_le_sum (l := orders) (f := P.peakStoredRecords)
    (g := fun o => 7 * P.constructionSlots o) fun o mem => by
      have admissible : (o.map P.edge).Perm P.edges := by
        simpa only [edges, List.ofFn_eq_map] using (List.mem_permutations.mp mem).map P.edge
      exact P.peakStoredRecords_le simple admissible
  have compare : P.uniformMean P.peakStoredRecords ≤ P.uniformMean (fun o => 7 * P.constructionSlots o) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr sums) (by positivity)
  refine compare.trans ?_
  rw [uniformMean_scale]
  exact mul_le_mul_of_nonneg_left (P.uniform_constructionSlots_le simple) (by norm_num)

end Seidel.Polygon
