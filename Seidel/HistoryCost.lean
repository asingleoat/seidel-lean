import Seidel.UniformOrder
import Seidel.Build

namespace Seidel.LinkedMap

open scoped BigOperators

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Field K] [IsStrictOrderedRing K] in
private theorem openWall_nodes_size {m n : LinkedMap K} {id : CellId} {p : Point K}
    (opened : m.openWall id p = some n) : n.history.nodes.size = m.history.nodes.size + 2 := by
  cases live : m.history.cell? id with
  | none => simp [openWall, live, Option.bind] at opened
  | some cell =>
    cases links : m.links[id]? with
    | none => simp [openWall, live, links, Option.bind] at opened
    | some neighbors =>
      by_cases aligned : m.links.size = m.history.nodes.size
      · simp [openWall, live, links, aligned, Option.bind] at opened
        subst n
        simp [TrapezoidMap.split, Nat.add_assoc]
      · simp [openWall, live, links, aligned, Option.bind] at opened

omit [IsStrictOrderedRing K] in
private theorem prepareUpper_nodes_le {m n : LinkedMap K} {s : Segment K} {start : CellId} {fresh : Bool}
    (opened : m.prepareUpper s start fresh = some n) :
    m.history.nodes.size ≤ n.history.nodes.size ∧ n.history.nodes.size ≤ m.history.nodes.size + 2 := by
  cases fresh with
  | false =>
    have eq : m = n := Option.some.inj opened
    subst n
    omega
  | true =>
    change (_ >>= fun id => m.openWall id s.upper) = some n at opened
    obtain ⟨_, _, changed⟩ := Option.bind_eq_some_iff.mp opened
    rw [openWall_nodes_size changed]
    omega

omit [IsStrictOrderedRing K] in
private theorem prepareLower_nodes_le {m n : LinkedMap K} {s : Segment K} {start id : CellId}
    {fresh : Bool} (opened : m.prepareLower s start fresh = some (n, id)) :
    m.history.nodes.size ≤ n.history.nodes.size ∧ n.history.nodes.size ≤ m.history.nodes.size + 2 := by
  cases fresh with
  | false =>
    change (_ >>= fun i => some (m, i)) = some (n, id) at opened
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp opened
    have eq : m = n := congrArg Prod.fst (Option.some.inj found)
    subst n
    omega
  | true =>
    change (_ >>= fun i => m.openWall i s.lower >>= fun updated =>
      some (updated, m.history.nodes.size + 1)) = some (n, id) at opened
    obtain ⟨_, _, action⟩ := Option.bind_eq_some_iff.mp opened
    obtain ⟨updated, changed, found⟩ := Option.bind_eq_some_iff.mp action
    have eq : updated = n := congrArg Prod.fst (Option.some.inj found)
    rw [← eq, openWall_nodes_size changed]
    omega

omit [IsStrictOrderedRing K] in
/-- Replacing sinks by decisions and appending cells never shrinks the history. -/
theorem insert_nodes_mono {m n : LinkedMap K} {s : Segment K} {u l : Bool}
    (ran : m.insert s u l = some n) : m.history.nodes.size ≤ n.history.nodes.size := by
  change (m.prepareUpper s 0 u >>= fun upper =>
    upper.prepareLower s 0 l >>= fun (prepared, id) =>
      prepared.findThreadFrom s id >>= fun rows => some (prepared.cutThread s rows)) = some n at ran
  obtain ⟨upper, first, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨prepared, id⟩, second, found⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rows, _, eq⟩ := Option.bind_eq_some_iff.mp found
  obtain rfl := Option.some.inj eq
  have firstLe := (prepareUpper_nodes_le first).1
  have secondLe := (prepareLower_nodes_le second).1
  rw [cutThread_history, TrapezoidMap.applyThread_nodes_size]
  omega

omit [IsStrictOrderedRing K] in
theorem insertAll_nodes_mono {m n : LinkedMap K} {commands : List (Insertion K)}
    (ran : m.insertAll commands = some n) : m.history.nodes.size ≤ n.history.nodes.size := by
  induction commands generalizing m with
  | nil => cases Option.some.inj ran; exact le_rfl
  | cons first rest ih =>
    change (m.insert first.edge first.upperNew first.lowerNew >>= fun next => next.insertAll rest) = some n at ran
    obtain ⟨next, done, remaining⟩ := Option.bind_eq_some_iff.mp ran
    exact (insert_nodes_mono done).trans (ih remaining)

/-- At most four history slots are allocated for endpoint walls. Cutting
allocates at most two slots per thread row, and one row is processed even
when the inserted edge crosses no old extension. -/
theorem insert_nodes_le_deletionCrossings [DecidableEq (Segment K)]
    {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    {prefixSet : Finset (Segment K)} (old : edges.Perm (prefixSet.erase s).toList)
    (base : m.CorrectPrefix edges) (newEdge : s ∉ edges)
    (nc : NonCrossingPrefix (s :: edges)) (heights : DistinctVertexHeights (s :: edges))
    {upperNew lowerNew : Bool} (upperFlag : upperNew = true ↔ ¬ IsVertex edges s.upper)
    (lowerFlag : lowerNew = true ↔ ¬ IsVertex edges s.lower) :
    ∃ n, m.insert s upperNew lowerNew = some n ∧
      n.history.nodes.size ≤ m.history.nodes.size + 6 + 2 * (deletionCrossings prefixSet s).card := by
  have disjoint (t : Segment K) (mem : t ∈ edges) : s.NonCrossing t :=
    nc s (by simp) t (by simp [mem]) (fun eq => newEdge (eq.symm ▸ mem))
  obtain ⟨upper, first, upperStage⟩ := prepareUpper_spec base nc heights upperFlag
  obtain ⟨prepared, start, c, y, second, stage, live, bottom, strict, sample⟩ :=
    prepareLower_spec upperStage nc disjoint heights lowerFlag
  obtain ⟨rows, trace⟩ := findThreadFrom_succeeds_of_geometry stage.prepared disjoint heights strict
    ⟨c, live, sample⟩
  refine ⟨prepared.cutThread s rows, by simp [insert, insertFrom, first, second, trace, Option.bind], ?_⟩
  have numRows := findThreadFrom_deletionCrossings old stage.prepared disjoint heights live bottom strict sample trace
  have upperSlots := (prepareUpper_nodes_le first).2
  have lowerSlots := (prepareLower_nodes_le second).2
  have slots := prepared.history.applyThread_nodes_le s rows
  rw [cutThread_history]
  omega

/-- A backward charge that upper-bounds the history slots allocated in one
forward insertion, including both possible fresh endpoint splits. -/
noncomputable def historySlotCharge [DecidableEq (Segment K)] (present : Finset (Segment K)) (edge : Segment K) :
    Nat :=
  6 + 2 * (deletionCrossings present edge).card

theorem insertAll_nodes_le_charges [DecidableEq (Segment K)] {m : LinkedMap K} {edges : List (Segment K)}
    {commands : List (Insertion K)} (base : m.CorrectPrefix edges)
    (flags : Insertion.CorrectFlags edges commands)
    (distinct : ((commands.map (·.edge)).reverse ++ edges).Nodup)
    (nc : NonCrossingPrefix ((commands.map (·.edge)).reverse ++ edges))
    (heights : DistinctVertexHeights ((commands.map (·.edge)).reverse ++ edges)) :
    ∃ n, m.insertAll commands = some n ∧
      n.history.nodes.size + reverseCharges historySlotCharge edges ≤
        m.history.nodes.size + reverseCharges historySlotCharge ((commands.map (·.edge)).reverse ++ edges) := by
  induction commands generalizing m edges with
  | nil => exact ⟨m, rfl, le_rfl⟩
  | cons cmd rest ih =>
    have concat : (((cmd :: rest).map (·.edge)).reverse ++ edges) =
        (rest.map (·.edge)).reverse ++ cmd.edge :: edges := by simp [List.reverse_cons, List.append_assoc]
    rw [concat] at distinct nc heights ⊢
    have prefixDistinct := distinct.of_append_right
    have fresh := (List.nodup_cons.mp prefixDistinct).1
    have included (s : Segment K) (mem : s ∈ cmd.edge :: edges) :
        s ∈ (rest.map (·.edge)).reverse ++ cmd.edge :: edges := List.mem_append_right _ mem
    have before : edges.Perm ((cmd.edge :: edges).toFinset.erase cmd.edge).toList := by
      apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mp prefixDistinct).2 (Finset.nodup_toList _)).mpr
      intro edge
      simp only [Finset.mem_toList, Finset.mem_erase, List.mem_toFinset, List.mem_cons]
      grind
    obtain ⟨after, ran, grew⟩ := insert_nodes_le_deletionCrossings before base fresh
      (nc.mono included) (heights.mono included) flags.1 flags.2.1
    obtain ⟨next, ran', correct⟩ := insert_correct base fresh
      (nc.mono included) (heights.mono included) flags.1 flags.2.1
    have eq := Option.some.inj (ran'.symm.trans ran)
    subst next
    obtain ⟨endMap, executed, charged⟩ := ih correct flags.2.2 distinct nc heights
    refine ⟨endMap, by simp [insertAll, ran, executed, Option.bind], ?_⟩
    rw [reverseCharges] at charged
    have single : after.history.nodes.size ≤
        m.history.nodes.size + historySlotCharge (cmd.edge :: edges).toFinset cmd.edge := by
      simpa only [historySlotCharge, Nat.add_assoc] using grew
    omega

/-- For every fixed input edge set, the mean of the history allocation
budget over uniform permutations is at most fourteen slots per edge.
`insertAll_nodes_le_charges` relates this budget to actual history sizes. -/
theorem sum_uniform_historySlotCharge_le [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) :
    (edges.toList.permutations.map (reverseCharges historySlotCharge)).sum ≤
      (14 * edges.card) * edges.card.factorial := by
  apply sum_reverseCharges_le
  intro subset covered
  have crossings := sum_deletionCrossings_le_four subset
    (nc.mono (fun s mem => Finset.mem_toList.mpr (covered (Finset.mem_toList.mp mem))))
  have constant : (∑ _s ∈ subset, (6 : Nat)) = 6 * subset.card := by simp [Nat.mul_comm]
  simp only [historySlotCharge, Finset.sum_add_distrib, ← Finset.mul_sum, constant]
  omega

/-- Number of history slots returned by the executable root-based builder. -/
def rootHistorySlots (commands : List (Insertion K)) : Nat :=
  ((LinkedMap.empty.insertAll commands).map (fun m => m.history.nodes.size)).getD 0

/-- The actual history allocated by root-based construction has expected
size at most one plus fourteen times the number of input edges. Reverse
orders enumerate the same uniform distribution as forward orders. The
annotator supplies the fresh-endpoint flags for the chosen forward order. -/
theorem sum_uniform_rootHistorySlots_le [DecidableEq (Segment K)] (edges : Finset (Segment K))
    (nc : NonCrossingPrefix edges.toList) (heights : DistinctVertexHeights edges.toList)
    (annotate : List (Segment K) → List (Insertion K))
    (valid : ∀ order : List (Segment K), order.Perm edges.toList →
      (annotate order.reverse).map (·.edge) = order.reverse ∧ Insertion.CorrectFlags [] (annotate order.reverse)) :
    (edges.toList.permutations.map (fun order => rootHistorySlots (annotate order.reverse))).sum ≤
      (1 + 14 * edges.card) * edges.card.factorial := by
  let charge := reverseCharges (α := Segment K) historySlotCharge
  have size (order : List (Segment K)) (mem : order ∈ edges.toList.permutations) :
      rootHistorySlots (annotate order.reverse) ≤ 1 + charge order := by
    have perm := List.mem_permutations.mp mem
    obtain ⟨matchEdges, flags⟩ := valid order perm
    have same : ((annotate order.reverse).map (·.edge)).reverse ++ [] = order := by simp [matchEdges]
    have distinct : order.Nodup := perm.nodup_iff.mpr edges.nodup_toList
    obtain ⟨m, ran, growth⟩ := insertAll_nodes_le_charges (LinkedMap.empty_endpointStage (K := K)) flags
      (same.symm ▸ distinct) (same.symm ▸ nc.mono (fun _ h => perm.mem_iff.mp h))
      (same.symm ▸ heights.mono (fun _ h => perm.mem_iff.mp h))
    rw [same] at growth
    rw [rootHistorySlots, ran]
    simpa [reverseCharges, LinkedMap.empty, TrapezoidMap.empty, charge] using growth
  have compare (orders : List (List (Segment K))) (included : ∀ o ∈ orders, o ∈ edges.toList.permutations) :
      (orders.map (fun order => rootHistorySlots (annotate order.reverse))).sum ≤
      (orders.map (fun order => 1 + charge order)).sum := by
    induction orders with
    | nil => exact le_rfl
    | cons o rest ih =>
      exact Nat.add_le_add (size o (included _ (by simp))) (ih (fun o h => included o (by simp [h])))
  apply (compare edges.toList.permutations (fun _ h => h)).trans
  rw [List.sum_map_add]
  have steps : (edges.toList.permutations.map (fun _ => 1)).sum = edges.card.factorial := by
    simp [List.length_permutations]
  rw [steps, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_left (sum_uniform_historySlotCharge_le edges nc) _

end Seidel.LinkedMap
