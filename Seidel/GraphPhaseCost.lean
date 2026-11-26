import Seidel.GraphPhaseSchedule
import Seidel.Shuffle
import Seidel.ReadOnlyThread
import Seidel.ThreadCost
import Seidel.HistoryCost
import Seidel.PrefixDistribution
import Seidel.LogBounds

namespace Seidel

open scoped BigOperators

/-- Measure one distinguished insertion's predecessors in reverse-order coordinates. -/
def beforeEdge {α : Type} [DecidableEq α] (edge : α) (charge : List α → Nat) : List α → Nat
  | [] => 0
  | e :: rest => if e = edge then charge rest else beforeEdge edge charge rest

/-- Conditioning on the unordered predecessors of one *fixed* edge preserves
their uniform relative order. The bound may use any common upper bound on
the conditional means, independently of the distinguished edge's rank. -/
theorem mean_beforeEdge_le {α : Type} [DecidableEq α] (input : Finset α) (edge : α)
    (charge : List α → Nat) (cap : ℚ)
    (conditional : ∀ s ⊆ input, edge ∉ s →
      ((s.toList.permutations.map charge).sum : ℚ) ≤ cap * s.card.factorial)
    (member : edge ∈ input) :
    ((input.toList.permutations.map (beforeEdge edge charge)).sum : ℚ) / input.card.factorial ≤ cap := by
  apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos input.card : (0 : ℚ) < input.card.factorial)).mpr
  have bound (s : Finset α) (inside : s ⊆ input) (present : edge ∈ s) :
      ((s.toList.permutations.map (beforeEdge edge charge)).sum : ℚ) ≤ cap * s.card.factorial := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have nonempty : s.Nonempty := ⟨_, present⟩
      rw [sum_reverseOrders_by_last s nonempty, Nat.cast_sum]
      have each (e : α) (h : e ∈ s) :
          (((s.erase e).toList.permutations.map (fun o => beforeEdge edge charge (e :: o))).sum : ℚ) ≤
            cap * (s.card - 1).factorial := by
        rw [← Finset.card_erase_of_mem h]
        by_cases same : e = edge
        · subst e
          simpa [beforeEdge] using conditional (s.erase edge) ((Finset.erase_subset _ _).trans inside) (Finset.notMem_erase _ _)
        · simpa [beforeEdge, same] using ih (s.erase e) (Finset.erase_ssubset h)
            ((Finset.erase_subset _ _).trans inside) (Finset.mem_erase.mpr ⟨Ne.symm same, present⟩)
      apply (Finset.sum_le_sum each).trans_eq
      have size : s.card - 1 + 1 = s.card := by have := nonempty.card_pos; omega
      have fact := Nat.factorial_succ (s.card - 1)
      rw [size] at fact
      rw [Finset.sum_const, nsmul_eq_mul, fact, Nat.cast_mul]
      ring
  exact bound input (Finset.Subset.refl _) member

namespace LinkedMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The first directed boundary edge identifies both the fixed query and
the last prefix on which the ring can ever require an independent seed. -/
structure RingSeed (K : Type) [LT K] where
  edge : Segment K
  direction : SweepDir

def RingSeed.origin (seed : RingSeed K) : Point K :=
  seed.direction.start seed.edge

def RingSeed.ray (seed : RingSeed K) : Point K :=
  seed.direction.vector seed.edge

def seedRootCost (seed : RingSeed K) (annotate : List (Segment K) → List (Insertion K))
    (reversePrefix : List (Segment K)) : Nat :=
  (rootDirectionalComparisons seed.origin seed.ray (annotate reversePrefix.reverse)).getD 0

omit [Field K] [IsStrictOrderedRing K] in
private theorem annotates_subset {input s : Finset (Segment K)} {annotate : List (Segment K) → List (Insertion K)}
    (valid : CorrectAnnotator input annotate) (inside : s ⊆ input) {order : List (Segment K)} (perm : order.Perm s.toList) :
    (annotate order.reverse).map (·.edge) = order.reverse ∧ Insertion.CorrectFlags [] (annotate order.reverse) :=
  valid _ (by simpa using perm.nodup_iff.mpr s.nodup_toList)
    (fun _ mem => inside (Finset.mem_toList.mp (perm.mem_iff.mp (List.mem_reverse.mp mem))))

private theorem fixedSeedSearch (input : Finset (Segment K)) (nc : NonCrossingPrefix input.toList)
    (heights : DistinctVertexHeights input.toList) (seed : RingSeed K) (member : seed.edge ∈ input)
    {annotate : List (Segment K) → List (Insertion K)} (valid : CorrectAnnotator input annotate)
    (s : Finset (Segment K)) (inside : s ⊆ input) (absent : seed.edge ∉ s) :
    (∀ order ∈ s.toList.permutations,
      (rootDirectionalComparisons seed.origin seed.ray (annotate order.reverse)).isSome) ∧
      ((s.toList.permutations.map (seedRootCost seed annotate)).sum : ℚ) / s.card.factorial ≤ 12 * harmonic s.card := by
  have subset (e : Segment K) (h : e ∈ s.toList) := Finset.mem_toList.mpr (inside (Finset.mem_toList.mp h))
  have cross (e : Segment K) (h : e ∈ s) : seed.edge.NonCrossing e :=
    nc _ (Finset.mem_toList.mpr member) _ (Finset.mem_toList.mpr (inside h)) (fun eq => absent (eq ▸ h))
  obtain ⟨lo, hi⟩ := seed.edge.outgoing_rays_clear s cross
  have nonzero := seed.direction.nonhorizontal seed.edge
  have clear : ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ∀ t ∈ s, ¬ t.OnSegment (seed.origin.advance seed.ray ε) := by
    refine ⟨1, zero_lt_one, ?_⟩
    cases b : seed.direction
    · simpa [RingSeed.ray, RingSeed.origin, b, SweepDir.start, SweepDir.vector] using lo
    · simpa [RingSeed.ray, RingSeed.origin, b, SweepDir.start, SweepDir.vector] using hi
  exact uniform_rootDirectionalComparisons_le s (nc.mono subset) (heights.mono subset)
    seed.origin seed.ray nonzero clear annotate (fun _ p => annotates_subset valid inside p)


/-- Replay just the history searches for one ring. Each size advances the
construction by that many insertions and resumes the same directed query
at its saved sink. Omitting the remaining chunks models the first time
any edge of the ring is inserted. -/
def seedRefreshDecisions (seed : RingSeed K) (m : LinkedMap K) (hint : CellId)
    (commands : List (Insertion K)) : List Nat → Option Nat
  | [] => some 0
  | size :: rest => do
    let next ← m.insertAll (commands.take size)
    let (leaf, decisions) ← next.history.walkCount seed.origin (Node.tieAlong seed.ray) hint next.history.nodes.size
    let later ← seedRefreshDecisions seed next leaf (commands.drop size) rest
    return decisions + later

/-- Every decision actually visited during refresh extends the previous
root path. The phases can be chosen after seeing the order, and need not
consume all the commands preceding the ring's distinguished edge. -/
theorem seedRefreshDecisions_le {seed : RingSeed K} {m final : LinkedMap K} {old : List (Segment K)}
    {commands : List (Insertion K)} {hint target base total : Nat} (sizes : List Nat)
    (good : m.CorrectPrefix old) (flags : Insertion.CorrectFlags old commands)
    (distinct : ((commands.map (·.edge)).reverse ++ old).Nodup)
    (nc : NonCrossingPrefix ((commands.map (·.edge)).reverse ++ old))
    (heights : DistinctVertexHeights ((commands.map (·.edge)).reverse ++ old))
    (free : ∀ e ∈ (commands.map (·.edge)).reverse ++ old, seed.edge.NonCrossing e)
    (ran : m.insertAll commands = some final)
    (previous : m.history.SearchPath seed.origin (Node.tieAlong seed.ray) 0 hint base)
    (lastPath : final.history.SearchPath seed.origin (Node.tieAlong seed.ray) 0 target total) :
    ∃ count, seedRefreshDecisions seed m hint commands sizes = some count ∧ base + count ≤ total := by
  induction sizes generalizing m old commands hint base with
  | nil =>
    obtain ⟨extra, _, count⟩ := previous.suffix_of_refinement
      (insertAll_preserves_decisions good flags distinct nc heights ran) lastPath
    exact ⟨0, rfl, by omega⟩
  | cons size rest ih =>
    let front := commands.take size
    let tail := commands.drop size
    let added := (front.map (·.edge)).reverse ++ old
    have whole : (commands.map (·.edge)).reverse ++ old = (tail.map (·.edge)).reverse ++ added := by
      conv_lhs => rw [← List.take_append_drop size commands, List.map_append, List.reverse_append, List.append_assoc]
    have sub (s : Segment K) (mem : s ∈ added) : s ∈ (commands.map (·.edge)).reverse ++ old :=
      whole.symm ▸ List.mem_append_right _ mem
    obtain ⟨next, built, nextGood⟩ := insertAll_prefix_correct good flags distinct nc heights size
    change m.insertAll front = some next at built
    have finish : next.insertAll tail = some final := by
      rw [← List.take_append_drop size commands, insertAll_append, built, Option.bind_some] at ran
      exact ran
    have keeps := insertAll_preserves_decisions good (Insertion.correctFlags_take flags size)
      ((whole ▸ distinct).of_append_right) (nc.mono sub) (heights.mono sub) built
    obtain ⟨leaf, found⟩ := seed.direction.directional_start_exists nextGood (fun e h => free e (sub e h))
    obtain ⟨distance, root⟩ := TrapezoidMap.SearchPath.of_walk found
    obtain ⟨count, suffix, distanceEq⟩ := previous.suffix_of_refinement keeps root
    have fits := suffix.fits nextGood.historyForward (Node.tieAlong_child seed.ray)
    have searched := suffix.walkCount_eq (fuel := next.history.nodes.size) (by omega)
    obtain ⟨later, measured, bound⟩ := ih nextGood (Insertion.correctFlags_drop flags size)
      (whole ▸ distinct) (whole ▸ nc) (whole ▸ heights) (whole ▸ free) finish root
    refine ⟨count + later, ?_, by omega⟩
    change m.insertAll (commands.take size) = some next at built
    simp [seedRefreshDecisions, built, searched, measured, Option.bind]

/-- Counter for the saved-node searches at the selected phase boundaries
during the portion of the order before the seed edge is inserted. -/
def seedCharge (annotate : List (Segment K) → List (Insertion K)) (seed : RingSeed K)
    (sizes : List (Segment K) → List Nat) (past : List (Segment K)) : Nat :=
  (seedRefreshDecisions seed empty 0 (annotate past.reverse) (sizes past)).getD 0

/-- The number and placement of refreshes may depend on the predecessors.
No independence between the ring's first insertion and the DAG is needed. -/
theorem uniform_seedCharge_le (input : Finset (Segment K)) (nc : NonCrossingPrefix input.toList)
    (heights : DistinctVertexHeights input.toList) (seed : RingSeed K) (member : seed.edge ∈ input)
    {annotate : List (Segment K) → List (Insertion K)} (valid : CorrectAnnotator input annotate)
    (sizes : List (Segment K) → List Nat) :
    ((input.toList.permutations.map (beforeEdge seed.edge (seedCharge annotate seed sizes))).sum : ℚ) /
      input.card.factorial ≤ 12 * harmonic input.card := by
  apply mean_beforeEdge_le _ _ _ _ _ member
  intro s inside absent
  have search := fixedSeedSearch input nc heights seed member valid s inside absent
  have compare := List.sum_le_sum (l := s.toList.permutations)
    (f := seedCharge annotate seed sizes) (g := seedRootCost seed annotate) fun order h => by
      have perm := List.mem_permutations.mp h
      obtain ⟨matching, flags⟩ := annotates_subset valid inside perm
      have same : ((annotate order.reverse).map (·.edge)).reverse ++ [] = order := by simp [matching]
      have incl (e : Segment K) (h : e ∈ order) := Finset.mem_toList.mpr (inside (Finset.mem_toList.mp (perm.mem_iff.mp h)))
      have unique := same.symm ▸ perm.nodup_iff.mpr s.nodup_toList
      have admissible := same.symm ▸ nc.mono incl
      have levels := same.symm ▸ heights.mono incl
      obtain ⟨final, built, _⟩ := insertAll_correct empty_endpointStage flags unique admissible levels
      have success := search.1 order h
      cases found : final.history.walkCount seed.origin (Node.tieAlong seed.ray) 0 final.history.nodes.size with
      | none => simp [rootDirectionalComparisons, built, found] at success
      | some pair =>
        obtain ⟨leaf, total⟩ := pair
        have free (e : Segment K) (he : e ∈ order) := nc _ (Finset.mem_toList.mpr member) _ (incl _ he)
          (fun eq => absent (eq ▸ Finset.mem_toList.mp (perm.mem_iff.mp he)))
        have initial : (empty : LinkedMap K).history.SearchPath seed.origin (Node.tieAlong seed.ray) 0 0 0 := .done rfl
        obtain ⟨count, measure, bound⟩ := seedRefreshDecisions_le (sizes order) empty_endpointStage flags
          unique admissible levels (same.symm ▸ free) built initial (TrapezoidMap.SearchPath.of_walkCount found)
        simpa [seedCharge, seedRootCost, measure, rootDirectionalComparisons, built, found] using bound
  have larger : harmonic s.card ≤ harmonic input.card := by
    apply (show Monotone harmonic from ?_) (Finset.card_le_card inside)
    apply monotone_nat_of_le_succ
    intro n
    rw [harmonic_succ]
    exact le_add_of_nonneg_right (by positivity)
  have expectation := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos s.card : (0 : ℚ) < s.card.factorial)).mp
    (search.2.trans (mul_le_mul_of_nonneg_left larger (by norm_num)))
  exact (Nat.cast_le.mpr compare).trans expectation

/-- Phase increments actually requiring a seed search. A phase ending
at the first inserted ring edge already has a wall anchor. -/
def untouchedSeedPhases (n : Nat) (ring : Finset (Segment K)) (reversePrefix : List (Segment K)) : List Nat :=
  let untouched := (reversePrefix.reverse.takeWhile (fun e => decide (e ∉ ring))).length
  ((phaseIntervals 0 (graphPhaseSizes n)).takeWhile (fun p => decide (p.2 ≤ untouched))).map
    (fun p => p.2 - p.1)

/-- Uniform mean of a charge, with input orders enumerated backwards to
expose each insertion's predecessor list. -/
noncomputable def graphMean {α : Type} [DecidableEq α] (input : Finset α) (charge : List α → Nat) : ℚ :=
  ((input.toList.permutations.map charge).sum : ℚ) / input.card.factorial

private theorem mean_add {α : Type} [DecidableEq α] (input : Finset α) (a b : List α → Nat) :
    graphMean input (fun o => a o + b o) = graphMean input a + graphMean input b := by
  simp [graphMean, List.sum_map_add, add_div]

private theorem mean_constant {α : Type} [DecidableEq α] (input : Finset α) (c : Nat) :
    graphMean input (fun _ => c) = c := by
  change (((input.toList.permutations.map (Function.const _ c)).sum : ℕ) : ℚ) / _ = _
  rw [List.map_const, List.sum_replicate, List.length_permutations, Finset.length_toList]
  simp [Nat.factorial_ne_zero]

private theorem mean_list {α β : Type} [DecidableEq α] (input : Finset α) (xs : List β)
    (charge : β → List α → Nat) (cap : ℚ)
    (each : ∀ x ∈ xs, graphMean input (charge x) ≤ cap) :
    graphMean input (fun o => (xs.map (fun x => charge x o)).sum) ≤ cap * xs.length := by
  induction xs with
  | nil => simp [mean_constant]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, mean_add, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact (add_le_add (each x List.mem_cons_self) (ih (fun y hy => each _ (List.mem_cons_of_mem _ hy)))).trans_eq
      (add_comm ..)

private theorem mean_reverse {α : Type} [DecidableEq α] (input : Finset α) (charge : List α → Nat) :
    graphMean input (fun o => charge o.reverse) = graphMean input charge := by
  have same := ((permutations_reversed input.toList input.nodup_toList).map charge).sum_eq
  simp only [List.map_map, Function.comp_def] at same
  simp only [graphMean, same]

/-- A trace visits the initial cell and one row per crossed wall on each
missing edge. Ring decomposition only determines the starting cells. -/
noncomputable def graphTraceCharge (input : Finset (Segment K)) (rank : Nat) (forward : List (Segment K)) : Nat :=
  let old := (forward.take rank).toFinset
  ∑ s ∈ input \ old, ((deletionCrossings (Insert.insert s old) s).card + 1)

/-- A graph refresh may obtain its starts from a wall, a preceding edge, or
a saved seed. Once the directed starts are known, the exact per-cell counter
of every traversal is bounded by the same charge for the unordered prefix. -/
theorem graphTraceRows_le (input : Finset (Segment K)) (rank : Nat) (forward : List (Segment K))
    (dir : Segment K → SweepDir) (start : Segment K → CellId) (m : LinkedMap K)
    (good : m.CorrectPrefix (forward.take rank).reverse) (nc : NonCrossingPrefix input.toList)
    (heights : DistinctVertexHeights input.toList) (listing : forward.Perm input.toList)
    (located : ∀ s ∈ input \ (forward.take rank).toFinset,
      m.history.locateAlongFrom 0 ((dir s).start s) ((dir s).vector s) = some (start s)) :
    (∑ s ∈ input \ (forward.take rank).toFinset,
      (((dir s).readOnlyThread m s (start s)).map Prod.snd).getD 0) ≤ graphTraceCharge input rank forward := by
  let past := (forward.take rank).reverse
  let chosen := (forward.take rank).toFinset
  have inside (e : Segment K) (h : e ∈ past) := listing.mem_iff.mp ((List.take_sublist rank forward).subset (List.mem_reverse.mp h))
  apply Finset.sum_le_sum
  intro s missing
  obtain ⟨mem, absent⟩ := Finset.mem_sdiff.mp missing
  have clear (e : Segment K) (h : e ∈ past) := nc _ (Finset.mem_toList.mpr mem) _ (inside e h)
    (fun eq => absent (List.mem_toFinset.mpr (eq ▸ List.mem_reverse.mp h)))
  let walls := deletionCrossings (Insert.insert s chosen) s
  have cover (p : Point K) (cross : CrossesExtension past s p) : p ∈ walls := by
    apply (mem_deletionCrossings_insert absent p).mpr
    change CrossesExtension chosen.toList s p
    have same (e : Segment K) : e ∈ chosen.toList ↔ e ∈ past := by simp [chosen, past]
    simpa only [CrossesExtension, IsVertex, same, onExtension_congr same] using cross
  obtain ⟨_, rows, ran, _, _, bound⟩ :=
    (dir s).readOnlyThread_correct good clear (heights.mono inside) (located s missing) walls cover
  simpa [ran] using bound

omit [IsStrictOrderedRing K] in
/-- Direct connection from the replayed rank charge to the insertion's two
executable saved-node searches. Both hints refer to the fixed phase map.
The lower query is counted on the map after optional upper-wall insertion. -/
theorem cachedEndpointStepMeasure_eq_from (annotate : List (Segment K) → List (Insertion K))
    (start : Nat) (s : Segment K) (past : List (Segment K)) {fixed current : LinkedMap K} {upper lower : CellId}
    (phase : (empty : LinkedMap K).insertAll ((annotate past.reverse).take start) = some fixed)
    (advanced : fixed.insertAll ((annotate past.reverse).drop start) = some current)
    (up : fixed.history.locateAlongFrom 0 s.upper ⟨-s.direction.x, -s.direction.y⟩ = some upper)
    (down : fixed.history.locateAlongFrom 0 s.lower s.direction = some lower) {newUpper : Bool}
    (flag : newUpper = true ↔ ¬ IsVertex past s.upper) :
    cachedEndpointStepMeasure annotate start s past =
      current.insertionEndpointComparisonsFrom s upper lower newUpper := by
  classical
  have same : decide (¬ IsVertex past s.upper) = newUpper := Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans flag.symm)
  simp [cachedEndpointStepMeasure, cachedEndpointComparisons, phase, advanced, up, down, same, Option.bind]

def graphInsertionRows (annotate : List (Segment K) → List (Insertion K)) (reverseOrder : List (Segment K)) : Nat :=
  (((empty : LinkedMap K).insertAllWithThreadCount (annotate reverseOrder.reverse)).map Prod.snd).getD 0

/-- A phase pays for cached endpoint decisions, traced rows, one scan of
allocated history slots and a linear pass over the boundary. The full map
size dominates each prefix scan by `insertAll_nodes_mono`. -/
noncomputable def graphPhaseCharge (input : Finset (Segment K)) (annotate : List (Segment K) → List (Insertion K))
    (phase : Nat × Nat) (o : List (Segment K)) : Nat :=
  reverseStepCost (phaseEndpointStepCost annotate phase.1 phase.2) o +
    graphTraceCharge input phase.1 o.reverse + rootHistorySlots (annotate o.reverse) + input.card

/-- Work charged to the multi-ring map. Every ring's fixed seed is charged
only for its successful visits to DAG decisions before its first anchor.
Trace and history scan charges conservatively include the initial phase. -/
noncomputable def graphMapWork {ι : Type} (input : Finset (Segment K)) (annotate : List (Segment K) → List (Insertion K))
    (rings : List ι) (seed : ι → RingSeed K) (sizes : ι → List (Segment K) → List Nat) (o : List (Segment K)) : Nat :=
  ((phaseIntervals 0 (graphPhaseSizes input.card)).map (fun p => graphPhaseCharge input annotate p o)).sum +
    graphInsertionRows annotate o + rootHistorySlots (annotate o.reverse) + (input.card + 1) +
    (rings.map (fun r => beforeEdge (seed r).edge (seedCharge annotate (seed r) (sizes r)) o)).sum

/-- Expected graph map work for a uniform global edge permutation.
All constants are explicit. The logarithmic term is paid once per ring
regardless of how many phase boundaries it survives without an anchor. -/
theorem uniform_graphMapWork_le {ι : Type} (input : Finset (Segment K)) (nc : NonCrossingPrefix input.toList)
    (heights : DistinctVertexHeights input.toList) (annotate : List (Segment K) → List (Insertion K))
    (valid : CorrectAnnotator input annotate) (rings : List ι) (seed : ι → RingSeed K) (member : ∀ r ∈ rings, (seed r).edge ∈ input)
    (sizes : ι → List (Segment K) → List Nat) :
    graphMean input (graphMapWork input annotate rings seed sizes) ≤
      140 * (input.card + 1 : ℚ) * (logStar2 input.card + 1 : Nat) + 12 * harmonic input.card * rings.length := by
  let phases := phaseIntervals 0 (graphPhaseSizes input.card)
  have slots : graphMean input (fun o => rootHistorySlots (annotate o.reverse)) ≤ 1 + 14 * (input.card : ℚ) := by
    apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos input.card : (0 : ℚ) < input.card.factorial)).mpr
    exact_mod_cast sum_uniform_rootHistorySlots_le input nc heights annotate
      (fun _ p => annotates_subset valid (Finset.Subset.refl _) p)
  have rows : graphMean input (graphInsertionRows annotate) ≤ 5 * (input.card : ℚ) := by
    unfold graphMean graphInsertionRows
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (uniform_forwardThreadCount_le input nc heights annotate valid).2
  have perPhase (p : Nat × Nat) (hp : p ∈ phases) :
      graphMean input (graphPhaseCharge input annotate p) ≤ 119 * (input.card + 1 : ℚ) := by
    have positions := phaseIntervals_between 0 (graphPhaseSizes input.card) p hp
    rw [graphPhaseSizes_sum, Nat.zero_add] at positions
    have endpoint := (uniform_phaseEndpointStepCosts_le input nc heights annotate valid p.1 p.2 positions.2.2).trans
      (graphPhaseSizes_budget input.card p hp)
    change graphMean input _ ≤ _ at endpoint
    have traces : graphMean input (fun o => graphTraceCharge input p.1 o.reverse) ≤ 5 * (input.card : ℚ) := by
      rw [mean_reverse]
      apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos input.card : (0 : ℚ) < input.card.factorial)).mpr
      exact_mod_cast (sum_uniform_phase_row_charge_le input nc (positions.2.1.trans positions.2.2)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (Nat.sub_le ..)))
    unfold graphPhaseCharge
    simp only [mean_add, mean_constant]
    push_cast at endpoint
    linarith
  have phase := mean_list input phases (graphPhaseCharge input annotate) _ perPhase
  have ringBound := mean_list input rings (fun r => beforeEdge (seed r).edge (seedCharge annotate (seed r) (sizes r)))
    _ (fun r h => uniform_seedCharge_le input nc heights (seed r) (member _ h) valid _)
  have length : phases.length ≤ logStar2 input.card + 1 := by
    rw [show phases.length = (graphPhaseSizes input.card).length from phaseIntervals_length ..]
    exact graphPhaseSizes_length_le _
  have phaseBound := phase.trans (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℚ)).mpr length) (by positivity))
  unfold graphMapWork
  simp only [mean_add, mean_constant]
  have fixed : 5 * (input.card : ℚ) + (1 + 14 * input.card) + (input.card + 1) ≤
      21 * (input.card + 1 : ℚ) * (logStar2 input.card + 1 : Nat) := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (Nat.le_add_left 1 (logStar2 input.card))))
    linarith
  have bound := add_le_add (add_le_add (add_le_add (add_le_add phaseBound rows) slots) (le_refl ((input.card + 1 : Nat) : ℚ))) ringBound
  dsimp only [phases] at bound
  push_cast at fixed bound ⊢
  linarith

theorem uniform_graphMapWork_log_le {ι : Type} (input : Finset (Segment K)) (nc : NonCrossingPrefix input.toList)
    (heights : DistinctVertexHeights input.toList) (annotate : List (Segment K) → List (Insertion K))
    (valid : CorrectAnnotator input annotate) (rings : List ι) (seed : ι → RingSeed K) (member : ∀ r ∈ rings, (seed r).edge ∈ input)
    (sizes : ι → List (Segment K) → List Nat) :
    (graphMean input (graphMapWork input annotate rings seed sizes) : ℝ) ≤
      140 * (input.card + 1 : ℝ) * (logStar2 input.card + 1 : Nat) +
      12 * (1 + Real.log input.card) * rings.length := by
  have bound := Rat.cast_le (K := ℝ) |>.mpr (uniform_graphMapWork_le input nc heights annotate valid rings seed member sizes)
  push_cast at bound ⊢
  exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by norm_num)) (by positivity)))

omit [Field K] [IsStrictOrderedRing K] in
/-- The Fisher–Yates used by the guarded builder shuffles edge IDs. Mapping
those IDs to distinct geometric edges and reversing to predecessor coordinates
preserves the uniform mean of every charge. -/
theorem graphMean_draw {α : Type} [DecidableEq α] (ids : Array α) (unique : ids.toList.Nodup)
    (edge : α → Segment K) (input : Finset (Segment K)) (listing : (ids.toList.map edge).Perm input.toList)
    (charge : List (Segment K) → Nat) :
    (((Shuffle.generate (fun i => List.finRange (i + 2)) ids).map
      (fun order => charge (order.toList.map edge).reverse)).sum : ℚ) / input.card.factorial = graphMean input charge := by
  have mapped := (Shuffle.generate_uniform ids unique).map (List.map edge)
  rw [List.map_permutations] at mapped
  have uniform := ((mapped.trans listing.permutations).map List.reverse).trans
    (permutations_reversed input.toList input.nodup_toList)
  have sums := (uniform.map charge).sum_eq
  simp only [List.map_map, Function.comp_def] at sums
  simp only [graphMean, sums]

end LinkedMap
end Seidel
