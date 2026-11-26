import Seidel.BackwardCrossings
import Seidel.EndpointCost

namespace Seidel.LinkedMap

open scoped BigOperators

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Run the root-based insertion and retain the record count of its actual
thread. The cut receives the counted list. -/
def insertWithThreadCount (m : LinkedMap K) (s : Segment K) (upperNew lowerNew : Bool) :
    Option (LinkedMap K × Nat) := do
  let upper ← m.prepareUpper s 0 upperNew
  let (prepared, entry) ← upper.prepareLower s 0 lowerNew
  let rows ← prepared.findThreadFrom s entry
  return (prepared.cutThread s rows, rows.length)

/-- The measured thread consists of the initial cell plus one row for each
old extension crossed. Both executions return the same updated map. -/
theorem insertWithThreadCount_eq [DecidableEq (Segment K)] {m : LinkedMap K}
    {edges : List (Segment K)} {prefixSet : Finset (Segment K)} {s : Segment K}
    (old : edges.Perm (prefixSet.erase s).toList) (base : m.CorrectPrefix edges)
    (newEdge : s ∉ edges) (nc : NonCrossingPrefix (s :: edges))
    (heights : DistinctVertexHeights (s :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges s.upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges s.lower) :
    ∃ n, m.insert s upperNew lowerNew = some n ∧ n.CorrectPrefix (s :: edges) ∧
      m.insertWithThreadCount s upperNew lowerNew = some (n, (deletionCrossings prefixSet s).card + 1) := by
  have disjoint (t : Segment K) (mem : t ∈ edges) : s.NonCrossing t :=
    nc _ (by simp) _ (by simp [mem]) (fun eq => newEdge (eq.symm ▸ mem))
  obtain ⟨upper, foundUpper, upperStage⟩ := prepareUpper_spec base nc heights upperFlag
  obtain ⟨prepared, entry, c, y, foundLower, stage, live, bottom, strict, inside⟩ :=
    prepareLower_spec upperStage nc disjoint heights lowerFlag
  obtain ⟨rows, traced⟩ := findThreadFrom_succeeds_of_geometry stage.prepared disjoint heights strict
    ⟨c, live, inside⟩
  have valid : prepared.Threaded edges s rows :=
    ⟨stage.prepared, stage.locates, nc.mono (fun _ h => List.mem_cons_of_mem _ h), disjoint,
      heights, entry, c, y, live, bottom, strict, inside, traced⟩
  have count := findThreadFrom_deletionCrossings old stage.prepared disjoint heights live bottom strict inside traced
  exact ⟨prepared.cutThread s rows,
    by simp [insert, insertFrom, foundUpper, foundLower, traced, Option.bind],
    valid.cut_correctPrefix stage,
    by simp [insertWithThreadCount, foundUpper, foundLower, traced, count, Option.bind]⟩

def insertAllWithThreadCount (m : LinkedMap K) : List (Insertion K) → Option (LinkedMap K × Nat)
  | [] => some (m, 0)
  | cmd :: rest => do
    let (next, steps) ← m.insertWithThreadCount cmd.edge cmd.upperNew cmd.lowerNew
    let (built, tail) ← next.insertAllWithThreadCount rest
    return (built, steps + tail)

omit [IsStrictOrderedRing K] in
theorem insertAllWithThreadCount_append {m mid n : LinkedMap K} {front rest : List (Insertion K)} {a b : Nat}
    (first : m.insertAllWithThreadCount front = some (mid, a))
    (second : mid.insertAllWithThreadCount rest = some (n, b)) :
    m.insertAllWithThreadCount (front ++ rest) = some (n, a + b) := by
  induction front generalizing m a with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj first)
    simpa using second
  | cons ins tail ih =>
    cases ran : m.insertWithThreadCount ins.edge ins.upperNew ins.lowerNew with
    | none => simp [insertAllWithThreadCount, ran, Option.bind] at first
    | some paid =>
      obtain ⟨next, steps⟩ := paid
      cases suffix : next.insertAllWithThreadCount tail with
      | none => simp [insertAllWithThreadCount, ran, suffix, Option.bind] at first
      | some built =>
        obtain ⟨actual, count⟩ := built
        have eq : (actual, steps + count) = (mid, a) := Option.some.inj
          (by simpa [insertAllWithThreadCount, ran, suffix, Option.bind] using first)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        have work := ih suffix
        simp [insertAllWithThreadCount, ran, work, Option.bind, Nat.add_assoc]

noncomputable def threadRowCharge [DecidableEq (Segment K)] (edges : Finset (Segment K)) (edge : Segment K) :
    Nat := (deletionCrossings edges edge).card + 1

theorem insertAllWithThreadCount_eq [DecidableEq (Segment K)] {m : LinkedMap K}
    {edges : List (Segment K)} {commands : List (Insertion K)}
    (base : m.CorrectPrefix edges) (flags : Insertion.CorrectFlags edges commands)
    (distinct : ((commands.map (·.edge)).reverse ++ edges).Nodup)
    (nc : NonCrossingPrefix ((commands.map (·.edge)).reverse ++ edges))
    (heights : DistinctVertexHeights ((commands.map (·.edge)).reverse ++ edges)) :
    ∃ n count, m.insertAll commands = some n ∧ m.insertAllWithThreadCount commands = some (n, count) ∧
      count + reverseCharges threadRowCharge edges =
        reverseCharges threadRowCharge ((commands.map (·.edge)).reverse ++ edges) := by
  induction commands generalizing m edges with
  | nil => exact ⟨m, 0, rfl, rfl, by simp⟩
  | cons cmd rest ih =>
    have concat : (((cmd :: rest).map (·.edge)).reverse ++ edges) =
        (rest.map (·.edge)).reverse ++ cmd.edge :: edges := by simp [List.reverse_cons, List.append_assoc]
    rw [concat] at distinct nc heights ⊢
    have prefixDistinct := distinct.of_append_right
    have included (s : Segment K) (mem : s ∈ cmd.edge :: edges) :
        s ∈ (rest.map (·.edge)).reverse ++ cmd.edge :: edges := List.mem_append_right _ mem
    have perm := (List.toFinset_toList prefixDistinct).symm
    obtain ⟨_, before⟩ := reverseOrder_cons_iff.mp perm
    obtain ⟨next, ran, correct, counted⟩ := insertWithThreadCount_eq before base (List.nodup_cons.mp prefixDistinct).1
      (nc.mono included) (heights.mono included) flags.1 flags.2.1
    obtain ⟨result, steps, executed, measured, eq⟩ := ih correct flags.2.2 distinct nc heights
    refine ⟨result, threadRowCharge (cmd.edge :: edges).toFinset cmd.edge + steps,
      by simp [insertAll, ran, executed, Option.bind],
      by simp [insertAllWithThreadCount, counted, measured, threadRowCharge, Option.bind], ?_⟩
    rw [← eq, reverseCharges]
    omega

/-- In a uniform permutation of any fixed admissible input, the actual
forward construction processes at most five thread rows per edge in
expectation. The cost is measured in the same construction that returns
the final map. -/
theorem uniform_forwardThreadCount_le [DecidableEq (Segment K)] (input : Finset (Segment K))
    (nc : NonCrossingPrefix input.toList) (heights : DistinctVertexHeights input.toList)
    (annotate : List (Segment K) → List (Insertion K)) (valid : CorrectAnnotator input annotate) :
    let measure (order : List (Segment K)) :=
      ((empty : LinkedMap K).insertAllWithThreadCount (annotate order.reverse)).map Prod.snd
    (∀ order ∈ input.toList.permutations, (measure order).isSome) ∧
      ((input.toList.permutations.map (fun order => (measure order).getD 0)).sum : ℚ) /
        input.card.factorial ≤ (5 * input.card : Nat) := by
  let measure (order : List (Segment K)) :=
    ((empty : LinkedMap K).insertAllWithThreadCount (annotate order.reverse)).map Prod.snd
  have exactCost (order : List (Segment K)) (mem : order ∈ input.toList.permutations) :
      measure order = some (reverseCharges threadRowCharge order) := by
    have perm := List.mem_permutations.mp mem
    have distinct := perm.nodup_iff.mpr input.nodup_toList
    obtain ⟨matching, flags⟩ := valid order.reverse (List.nodup_reverse.mpr distinct)
      (fun e he => Finset.mem_toList.mp (perm.mem_iff.mp (List.mem_reverse.mp he)))
    have same : ((annotate order.reverse).map (·.edge)).reverse ++ [] = order := by simp [matching]
    have included (e : Segment K) (mem : e ∈ order) : e ∈ input.toList := perm.mem_iff.mp mem
    obtain ⟨_, _, _, measured, cost⟩ := insertAllWithThreadCount_eq (empty_endpointStage (K := K)) flags
      (same.symm ▸ distinct) (same.symm ▸ nc.mono included) (same.symm ▸ heights.mono included)
    change measure order = _
    simp only [measure, measured, Option.map_some]
    simpa [same, reverseCharges] using cost
  change (∀ order ∈ input.toList.permutations, (measure order).isSome) ∧ _
  refine ⟨fun order mem => by simp [exactCost order mem], ?_⟩
  have eq : input.toList.permutations.map (fun order => (measure order).getD 0) =
      input.toList.permutations.map (reverseCharges threadRowCharge) :=
    List.map_congr_left (fun order mem => by simp [exactCost order mem])
  rw [eq]
  have positive : (0 : ℚ) < input.card.factorial := by exact_mod_cast Nat.factorial_pos _
  apply (div_le_iff₀ positive).mpr
  rw [← Nat.cast_mul, Nat.cast_le]
  exact sum_uniform_threadRows_le input nc

end Seidel.LinkedMap
