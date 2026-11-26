import Seidel.SearchRays
import Seidel.PhaseSchedule

namespace Seidel.LinkedMap

open scoped BigOperators

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A correct annotator returns the given edge order with the fresh
endpoint flags used by the executable insertion routine. -/
def CorrectAnnotator (input : Finset (Segment K)) (annotate : List (Segment K) → List (Insertion K)) : Prop :=
  ∀ order : List (Segment K), order.Nodup → (∀ s ∈ order, s ∈ input) →
    (annotate order).map (·.edge) = order ∧ Insertion.CorrectFlags [] (annotate order)

/-- Execute construction and measure endpoint searches along the same
sequence of updates, starting at the root for every search. -/
def insertAllWithEndpointCost (m : LinkedMap K) : List (Insertion K) → Option (LinkedMap K × Nat)
  | [] => some (m, 0)
  | cmd :: rest => do
    let count ← m.insertionEndpointComparisons cmd.edge cmd.upperNew
    let next ← m.insert cmd.edge cmd.upperNew cmd.lowerNew
    let (finished, suffix) ← next.insertAllWithEndpointCost rest
    return (finished, count + suffix)

/-- Measure a last step by replaying the predecessor history. -/
noncomputable def endpointStepMeasure (annotate : List (Segment K) → List (Insertion K))
    (edge : Segment K) (predecessors : List (Segment K)) : Option Nat := by
  classical
  exact rootEndpointComparisons edge (decide (¬ IsVertex predecessors edge.upper))
    (annotate predecessors.reverse)

noncomputable def endpointStepCost (annotate : List (Segment K) → List (Insertion K))
    (edge : Segment K) (predecessors : List (Segment K)) : Nat :=
  (endpointStepMeasure annotate edge predecessors).getD 0

omit [Field K] [IsStrictOrderedRing K] in
private theorem annotation_for_subset {input subset : Finset (Segment K)}
    {annotate : List (Segment K) → List (Insertion K)}
    (valid : CorrectAnnotator input annotate) (included : subset ⊆ input) :
    ∀ order : List (Segment K), order.Perm subset.toList →
      (annotate order.reverse).map (·.edge) = order.reverse ∧ Insertion.CorrectFlags [] (annotate order.reverse) := by
  intro order perm
  apply valid
  · simpa using perm.nodup_iff.mpr subset.nodup_toList
  · intro s mem
    exact included (Finset.mem_toList.mp (perm.mem_iff.mp (List.mem_reverse.mp mem)))

private theorem fixed_predecessor_endpoint_bound [DecidableEq (Segment K)] {input preceding : Finset (Segment K)}
    {annotate : List (Segment K) → List (Insertion K)} (valid : CorrectAnnotator input annotate)
    (included : preceding ⊆ input) {s : Segment K} (fresh : s ∉ preceding)
    (nc : NonCrossingPrefix (s :: preceding.toList)) (heights : DistinctVertexHeights (s :: preceding.toList)) :
    (∀ order ∈ preceding.toList.permutations, ∃ value, endpointStepMeasure annotate s order = some value) ∧
    ((preceding.toList.permutations.map (endpointStepCost annotate s)).sum : ℚ) ≤
      (24 * harmonic preceding.card + 1) * preceding.card.factorial := by
  classical
  let flag := decide (¬ IsVertex preceding.toList s.upper)
  have actual := uniform_rootEndpointComparisons_le preceding s fresh nc heights
    (show flag = true ↔ ¬ IsVertex preceding.toList s.upper from decide_eq_true_iff)
    annotate (annotation_for_subset valid included)
  have equivalent (order : List (Segment K)) (mem : order ∈ preceding.toList.permutations) :
      IsVertex order s.upper ↔ IsVertex preceding.toList s.upper := by
    simp only [IsVertex, (List.mem_permutations.mp mem).mem_iff]
  have sameFlag (order : List (Segment K)) (mem : order ∈ preceding.toList.permutations) :
      decide (¬ IsVertex order s.upper) = flag := by
    simp [flag, equivalent order mem]
  refine ⟨fun order mem => ?_, ?_⟩
  · rw [endpointStepMeasure, sameFlag order mem]
    have existsValue := actual.1 order mem
    exact Option.isSome_iff_exists.mp existsValue
  have same : preceding.toList.permutations.map (endpointStepCost annotate s) =
      preceding.toList.permutations.map
        (fun order => (rootEndpointComparisons s flag (annotate order.reverse)).getD 0) := by
    apply List.map_congr_left
    intro order mem
    rw [endpointStepCost, endpointStepMeasure, sameFlag order mem]
  rw [same]
  have positive : (0 : ℚ) < preceding.card.factorial := by exact_mod_cast Nat.factorial_pos _
  exact (div_le_iff₀ positive).mp actual.2

/-- The accumulated endpoint-search budget has the harmonic sum over
all preceding sizes. Conditioning permits the next edge and its endpoint
queries to depend on the permutation. -/
theorem uniform_rootEndpointStepCosts_le [DecidableEq (Segment K)] (input : Finset (Segment K))
    (nc : NonCrossingPrefix input.toList) (heights : DistinctVertexHeights input.toList)
    (annotate : List (Segment K) → List (Insertion K)) (valid : CorrectAnnotator input annotate) :
    ((input.toList.permutations.map (reverseStepCost (endpointStepCost annotate))).sum : ℚ) /
      input.card.factorial ≤ ∑ i ∈ Finset.range input.card, (24 * harmonic i + 1) := by
  have positive : (0 : ℚ) < input.card.factorial := by exact_mod_cast Nat.factorial_pos _
  apply (div_le_iff₀ positive).mpr
  apply sum_reverseStepCost_le
  intro subset included next mem
  let preceding := subset.erase next
  have allIn (s : Segment K) (hs : s ∈ next :: preceding.toList) : s ∈ input.toList := by
    apply Finset.mem_toList.mpr
    rcases List.mem_cons.mp hs with rfl | old
    · exact included mem
    · exact included (Finset.mem_erase.mp (Finset.mem_toList.mp old)).2
  have bound := (fixed_predecessor_endpoint_bound valid
    (fun _ hs => included (Finset.mem_erase.mp hs).2) (Finset.notMem_erase next subset)
    (nc.mono allIn) (heights.mono allIn)).2
  simpa [preceding, Finset.card_erase_of_mem mem] using bound

/-- Replay the searched phase rank in a predecessor history. The flag
remains the flag for the current insertion, after all these predecessors. -/
noncomputable def cachedEndpointStepMeasure (annotate : List (Segment K) → List (Insertion K))
    (start : Nat) (edge : Segment K) (predecessors : List (Segment K)) : Option Nat := by
  classical
  exact cachedEndpointComparisons edge (decide (¬ IsVertex predecessors edge.upper)) start
    (annotate predecessors.reverse)

/-- A fixed predecessor set yields successful replay measurements and the conditional bound. -/
theorem fixed_predecessor_cached_bound [DecidableEq (Segment K)] {input preceding : Finset (Segment K)}
    {annotate : List (Segment K) → List (Insertion K)} (valid : CorrectAnnotator input annotate)
    (included : preceding ⊆ input) {s : Segment K} (fresh : s ∉ preceding)
    (nc : NonCrossingPrefix (s :: preceding.toList)) (heights : DistinctVertexHeights (s :: preceding.toList))
    (start : Nat) (fits : start ≤ preceding.card) :
    (∀ order ∈ preceding.toList.permutations, ∃ value, cachedEndpointStepMeasure annotate start s order = some value) ∧
    ((preceding.toList.permutations.map (fun order => (cachedEndpointStepMeasure annotate start s order).getD 0)).sum : ℚ) ≤
      (24 * (harmonic preceding.card - harmonic start) + 1) * preceding.card.factorial := by
  classical
  let flag := decide (¬ IsVertex preceding.toList s.upper)
  have actual := uniform_cachedEndpointComparisons_le preceding s fresh nc heights
    (show flag = true ↔ ¬ IsVertex preceding.toList s.upper from decide_eq_true_iff)
    start fits annotate (annotation_for_subset valid included)
  have equivalent (order : List (Segment K)) (mem : order ∈ preceding.toList.permutations) :
      IsVertex order s.upper ↔ IsVertex preceding.toList s.upper := by
    simp only [IsVertex, (List.mem_permutations.mp mem).mem_iff]
  have sameFlag (order : List (Segment K)) (mem : order ∈ preceding.toList.permutations) :
      decide (¬ IsVertex order s.upper) = flag := by simp [flag, equivalent order mem]
  refine ⟨fun order mem => ?_, ?_⟩
  · rw [cachedEndpointStepMeasure, sameFlag order mem]
    exact Option.isSome_iff_exists.mp (actual.1 order mem)
  have same : (preceding.toList.permutations.map (fun order => (cachedEndpointStepMeasure annotate start s order).getD 0)) =
      preceding.toList.permutations.map
        (fun order => (cachedEndpointComparisons s flag start (annotate order.reverse)).getD 0) := by
    apply List.map_congr_left
    intro order mem
    rw [cachedEndpointStepMeasure, sameFlag order mem]
  rw [same]
  have positive : (0 : ℚ) < preceding.card.factorial := by exact_mod_cast Nat.factorial_pos _
  exact (div_le_iff₀ positive).mp actual.2

/-- Step charge within a phase. Steps outside its predecessor-count
interval contribute zero to this phase. -/
noncomputable def phaseEndpointStepCost (annotate : List (Segment K) → List (Insertion K))
    (start finish : Nat) (s : Segment K) (predecessors : List (Segment K)) : Nat :=
  if start ≤ predecessors.length ∧ predecessors.length < finish then
    (cachedEndpointStepMeasure annotate start s predecessors).getD 0
  else 0

/-- An entire phase satisfies the harmonic interval budget over full edge
permutations, even though its endpoint queries depend on the next edge. -/
theorem uniform_phaseEndpointStepCosts_le [DecidableEq (Segment K)] (input : Finset (Segment K))
    (nc : NonCrossingPrefix input.toList) (heights : DistinctVertexHeights input.toList)
    (annotate : List (Segment K) → List (Insertion K)) (valid : CorrectAnnotator input annotate)
    (start finish : Nat) (fits : finish ≤ input.card) :
    ((input.toList.permutations.map (reverseStepCost (phaseEndpointStepCost annotate start finish))).sum : ℚ) /
      input.card.factorial ≤ phaseEndpointBudget start finish := by
  have positive : (0 : ℚ) < input.card.factorial := by exact_mod_cast Nat.factorial_pos _
  apply (div_le_iff₀ positive).mpr
  let limit (count : Nat) := if start ≤ count ∧ count < finish then 24 * (harmonic count - harmonic start) + 1 else 0
  have sumLimit : (∑ i ∈ Finset.range input.card, limit i) = phaseEndpointBudget start finish := by
    change (∑ i ∈ Finset.range input.card,
        if start ≤ i ∧ i < finish then 24 * (harmonic i - harmonic start) + 1 else 0) = _
    rw [← Finset.sum_filter, phaseEndpointBudget]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← sumLimit]
  apply sum_reverseStepCost_le
  intro subset included next mem
  let preceding := subset.erase next
  have card : preceding.card = subset.card - 1 := Finset.card_erase_of_mem mem
  have allIn (s : Segment K) (hs : s ∈ next :: preceding.toList) : s ∈ input.toList := by
    apply Finset.mem_toList.mpr
    rcases List.mem_cons.mp hs with rfl | old
    · exact included mem
    · exact included (Finset.mem_erase.mp (Finset.mem_toList.mp old)).2
  change (((preceding.toList.permutations.map (phaseEndpointStepCost annotate start finish next)).sum : ℕ) : ℚ) ≤
    limit (subset.card - 1) * (subset.card - 1).factorial
  rw [← card]
  have length (order : List (Segment K)) (member : order ∈ preceding.toList.permutations) : order.length = preceding.card := by
    simpa using (List.mem_permutations.mp member).length_eq
  by_cases active : start ≤ preceding.card ∧ preceding.card < finish
  · have bound := (fixed_predecessor_cached_bound valid
      (fun _ hs => included (Finset.mem_erase.mp hs).2) (Finset.notMem_erase next subset)
      (nc.mono allIn) (heights.mono allIn) start active.1).2
    have sumEq := List.map_congr_left (f := phaseEndpointStepCost annotate start finish next)
      (g := fun order => (cachedEndpointStepMeasure annotate start next order).getD 0)
      (l := preceding.toList.permutations) (fun order member => by simp [phaseEndpointStepCost, length order member, active])
    simpa only [limit, ite_eq_left active, sumEq] using bound
  · have sumEq := List.map_congr_left (f := phaseEndpointStepCost annotate start finish next)
      (g := fun _ => 0) (l := preceding.toList.permutations) (fun order member => by
        simp [phaseEndpointStepCost, length order member, active])
    simp [limit, active, sumEq]

omit [Field K] [IsStrictOrderedRing K] in
private theorem correctFlags_snoc {old : List (Segment K)} {prefixCommands : List (Insertion K)}
    {last : Insertion K} (valid : Insertion.CorrectFlags old (prefixCommands ++ [last])) :
    Insertion.CorrectFlags old prefixCommands ∧
      Insertion.CorrectFlags ((prefixCommands.map (·.edge)).reverse ++ old) [last] := by
  induction prefixCommands generalizing old with
  | nil => exact ⟨trivial, valid⟩
  | cons first rest ih =>
    obtain ⟨pref, fin⟩ := ih valid.2.2
    exact ⟨⟨valid.1, valid.2.1, pref⟩, by simpa [List.reverse_cons, List.append_assoc] using fin⟩

omit [Field K] [IsStrictOrderedRing K] in
theorem _root_.Seidel.Insertion.correctFlags_unique {old : List (Segment K)}
    {a b : List (Insertion K)} (same : a.map (·.edge) = b.map (·.edge))
    (first : Insertion.CorrectFlags old a) (second : Insertion.CorrectFlags old b) : a = b := by
  induction a generalizing b old with
  | nil => simpa using same
  | cons ca ra ih =>
    cases b with
    | nil => simp at same
    | cons cb rb =>
      obtain ⟨sameEdge, sameTail⟩ := List.cons.inj same
      change ca.edge = cb.edge at sameEdge
      have high : ca.upperNew = cb.upperNew := Bool.eq_iff_iff.mpr (first.1.trans (sameEdge ▸ second.1).symm)
      have low : ca.lowerNew = cb.lowerNew := Bool.eq_iff_iff.mpr (first.2.1.trans (sameEdge ▸ second.2.1).symm)
      have head : ca = cb := by cases ca; cases cb; simp_all
      subst cb
      exact congrArg (ca :: ·) (ih sameTail first.2.2 second.2.2)

omit [IsStrictOrderedRing K] in
private theorem construction_snoc {m previous final : LinkedMap K} {commands : List (Insertion K)}
    {cmd : Insertion K} {before step : Nat}
    (built : m.insertAll commands = some previous)
    (counted : m.insertAllWithEndpointCost commands = some (previous, before))
    (ran : previous.insert cmd.edge cmd.upperNew cmd.lowerNew = some final)
    (measured : previous.insertionEndpointComparisons cmd.edge cmd.upperNew = some step) :
    m.insertAll (commands ++ [cmd]) = some final ∧
      m.insertAllWithEndpointCost (commands ++ [cmd]) = some (final, before + step) := by
  induction commands generalizing m before with
  | nil =>
    have eq : m = previous := Option.some.inj built
    subst m
    have zero : before = 0 := (congrArg Prod.snd (Option.some.inj counted)).symm
    subst before
    simp [insertAll, insertAllWithEndpointCost, ran, measured, Option.bind]
  | cons first rest ih =>
    cases opened : m.insert first.edge first.upperNew first.lowerNew with
    | none => simp [insertAll, opened, Option.bind] at built
    | some next =>
      cases cost : m.insertionEndpointComparisons first.edge first.upperNew with
      | none => simp [insertAllWithEndpointCost, cost, Option.bind] at counted
      | some c =>
        cases measuredRest : next.insertAllWithEndpointCost rest with
        | none => simp [insertAllWithEndpointCost, opened, cost, measuredRest, Option.bind] at counted
        | some res =>
          obtain ⟨target, tailCost⟩ := res
          have eq : (target, c + tailCost) = (previous, before) := by
            simpa [insertAllWithEndpointCost, cost, opened, measuredRest, Option.bind] using counted
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
          have pureTail : next.insertAll rest = some target := by simpa [insertAll, opened, Option.bind] using built
          obtain ⟨builtTail, countedTail⟩ := ih pureTail measuredRest
          simp [insertAll, insertAllWithEndpointCost, opened, builtTail, countedTail, cost, Option.bind, Nat.add_assoc]

/-- The backwards expression agrees with the single forward run of the
executable builder and counts exactly its endpoint searches. -/
theorem reverseStepCost_eq_forwardEndpointCost [DecidableEq (Segment K)] {input : Finset (Segment K)}
    (nc : NonCrossingPrefix input.toList) (heights : DistinctVertexHeights input.toList)
    {annotate : List (Segment K) → List (Insertion K)} (valid : CorrectAnnotator input annotate)
    (order : List (Segment K)) (distinct : order.Nodup) (included : ∀ s ∈ order, s ∈ input) :
    ∃ m, (empty : LinkedMap K).insertAll (annotate order.reverse) = some m ∧ m.CorrectPrefix order ∧
      (empty : LinkedMap K).insertAllWithEndpointCost (annotate order.reverse) =
        some (m, reverseStepCost (endpointStepCost annotate) order) := by
  classical
  induction order with
  | nil =>
    have matching := (valid [] (by simp) (by simp)).1
    have emptyAnn : annotate [] = [] := by simpa using matching
    exact ⟨empty, by simp [emptyAnn, insertAll], empty_endpointStage,
      by simp [emptyAnn, insertAllWithEndpointCost, reverseStepCost]⟩
  | cons s rest ih =>
    have restDistinct := (List.nodup_cons.mp distinct).2
    have restIn (t : Segment K) (mem : t ∈ rest) : t ∈ input := included t (List.mem_cons_of_mem _ mem)
    obtain ⟨m, built, correct, counted⟩ := ih restDistinct restIn
    obtain ⟨matching, flags⟩ := valid (s :: rest).reverse (List.nodup_reverse.mpr distinct)
      (fun t h => included t (List.mem_reverse.mp h))
    cases reversed : (annotate (s :: rest).reverse).reverse with
    | nil =>
      have impossible := congrArg (List.map (·.edge)) reversed
      rw [List.map_reverse, matching, List.reverse_reverse] at impossible
      cases impossible
    | cons cmd revPrefix =>
      have split : annotate (s :: rest).reverse = revPrefix.reverse ++ [cmd] := by
        simpa [List.reverse_cons] using congrArg List.reverse reversed
      have projected := congrArg (List.map (·.edge)) reversed
      rw [List.map_reverse, matching, List.reverse_reverse] at projected
      obtain ⟨sameEdge, sameTail⟩ := List.cons.inj projected
      change s = cmd.edge at sameEdge
      have prefixMatching : revPrefix.reverse.map (·.edge) = rest.reverse := by
        rw [List.map_reverse, sameTail]
      have cutFlags := correctFlags_snoc (old := []) (prefixCommands := revPrefix.reverse) (last := cmd) (split ▸ flags)
      obtain ⟨matchingRest, restFlags⟩ := valid rest.reverse (by simpa using restDistinct)
        (fun t h => restIn t (List.mem_reverse.mp h))
      have equal : revPrefix.reverse = annotate rest.reverse :=
        Insertion.correctFlags_unique (prefixMatching.trans matchingRest.symm) cutFlags.1 restFlags
      have lastFlags : Insertion.CorrectFlags rest [cmd] := by simpa [prefixMatching] using cutFlags.2
      let preceding := rest.toFinset
      have subset : preceding ⊆ input := fun _ h => restIn _ (List.mem_toFinset.mp h)
      have fresh : s ∉ preceding := fun h => (List.nodup_cons.mp distinct).1 (List.mem_toFinset.mp h)
      have wholly (t : Segment K) (mem : t ∈ s :: preceding.toList) : t ∈ input.toList := by
        apply Finset.mem_toList.mpr
        rcases List.mem_cons.mp mem with rfl | h
        · exact included _ (by simp)
        · exact subset (Finset.mem_toList.mp h)
      have perms : rest ∈ preceding.toList.permutations :=
        List.mem_permutations.mpr (List.toFinset_toList restDistinct).symm
      obtain ⟨each, _⟩ := fixed_predecessor_endpoint_bound valid subset fresh (nc.mono wholly) (heights.mono wholly)
      obtain ⟨step, stepMeasure⟩ := each rest perms
      have flag : decide (¬ IsVertex rest s.upper) = cmd.upperNew :=
        Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (sameEdge.symm ▸ lastFlags.1).symm)
      have value : endpointStepCost annotate s rest = step := by simp [endpointStepCost, stepMeasure]
      have stepRun : m.insertionEndpointComparisons cmd.edge cmd.upperNew = some step := by
        rw [endpointStepMeasure, flag, rootEndpointComparisons, built, sameEdge] at stepMeasure
        exact stepMeasure
      have inInput (t : Segment K) (mem : t ∈ s :: rest) : t ∈ input.toList :=
        Finset.mem_toList.mpr (included t mem)
      obtain ⟨n, ran, nextCorrect⟩ := insert_correct correct (List.nodup_cons.mp distinct).1
        (nc.mono inInput) (heights.mono inInput) (sameEdge.symm ▸ lastFlags.1) (sameEdge.symm ▸ lastFlags.2.1)
      have runs := construction_snoc built counted (sameEdge ▸ ran) stepRun
      refine ⟨n, ?_, nextCorrect, ?_⟩
      · rw [split, equal]
        exact runs.1
      · rw [split, equal, reverseStepCost, value, Nat.add_comm]
        exact runs.2

/-- The total endpoint-search decisions of actual root-based construction,
averaged over all permutations of a fixed input. -/
theorem uniform_forwardEndpointCost_le [DecidableEq (Segment K)] (input : Finset (Segment K))
    (nc : NonCrossingPrefix input.toList) (heights : DistinctVertexHeights input.toList)
    (annotate : List (Segment K) → List (Insertion K)) (valid : CorrectAnnotator input annotate) :
    let measured := fun order : List (Segment K) =>
      ((empty : LinkedMap K).insertAllWithEndpointCost (annotate order.reverse)).map Prod.snd
    (∀ order ∈ input.toList.permutations, (measured order).isSome) ∧
      ((input.toList.permutations.map (fun order => (measured order).getD 0)).sum : ℚ) /
        input.card.factorial ≤ ∑ i ∈ Finset.range input.card, (24 * harmonic i + 1) := by
  let measured := fun order : List (Segment K) =>
    ((empty : LinkedMap K).insertAllWithEndpointCost (annotate order.reverse)).map Prod.snd
  change (∀ order ∈ input.toList.permutations, (measured order).isSome) ∧
    ((input.toList.permutations.map (fun order => (measured order).getD 0)).sum : ℚ) /
      input.card.factorial ≤ ∑ i ∈ Finset.range input.card, (24 * harmonic i + 1)
  have exactCost (order : List (Segment K)) (mem : order ∈ input.toList.permutations) :
      measured order = some (reverseStepCost (endpointStepCost annotate) order) := by
    have perm := List.mem_permutations.mp mem
    obtain ⟨_, _, _, proved⟩ := reverseStepCost_eq_forwardEndpointCost nc heights valid order
      (perm.nodup_iff.mpr input.nodup_toList) (fun s h => Finset.mem_toList.mp (perm.mem_iff.mp h))
    simp [measured, proved]
  refine ⟨fun order mem => by simp [exactCost order mem], ?_⟩
  have same : input.toList.permutations.map (fun order => (measured order).getD 0) =
      input.toList.permutations.map (reverseStepCost (endpointStepCost annotate)) := by
    apply List.map_congr_left
    intro order mem
    simp [exactCost order mem]
  rw [same]
  exact uniform_rootEndpointStepCosts_le input nc heights annotate valid

end Seidel.LinkedMap
