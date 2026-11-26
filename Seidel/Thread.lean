import Seidel.History
import Mathlib.Data.List.Zip

namespace Seidel

inductive CutSide where
  | left | right

namespace TrapezoidMap

variable {K : Type} [LT K]

def cutHalf (s : Segment K) (side : CutSide) (cell : Trapezoid K) : Trapezoid K :=
  match side with
  | .left => { cell with right := some s }
  | .right => { cell with left := some s }

/-- A new trapezoid and the old sinks that route to it on one side of the cut. -/
structure CutRun (K : Type) [LT K] where
  cell : Trapezoid K
  sourcesRev : List CellId

/-- A cut run consists of consecutive half-cells with equal supports and
matching horizontal bounds between consecutive rows. -/
inductive CutRun.FormedFrom (s : Segment K) (side : CutSide) :
    List (CellId × Trapezoid K) → CutRun K → Prop where
  | single (row) : FormedFrom s side [row] ⟨cutHalf s side row.2, [row.1]⟩
  | joined {rows run} (prior : FormedFrom s side rows run) (row)
      (same : let next := cutHalf s side row.2
        run.cell.top = next.bottom ∧ run.cell.left = next.left ∧ run.cell.right = next.right) :
      FormedFrom s side (rows ++ [row])
        ⟨{ run.cell with top := (cutHalf s side row.2).top }, row.1 :: run.sourcesRev⟩

/-- A partition into maximal runs. A run ends only when its successor has
different supports or a different wall key. -/
inductive CutRun.Partition (s : Segment K) (side : CutSide) :
    List (CellId × Trapezoid K) → List (CutRun K) → Prop where
  | nil : Partition s side [] []
  | cons {block rest run runs} (first : FormedFrom s side block run) (tail : Partition s side rest runs)
      (separated : ∀ row, rest.head? = some row → let next := cutHalf s side row.2
        ¬ (run.cell.top = next.bottom ∧ run.cell.left = next.left ∧ run.cell.right = next.right)) :
      Partition s side (block ++ rest) (run :: runs)

theorem CutRun.FormedFrom.sources {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : run.FormedFrom s side block) : run.sourcesRev = (block.map Prod.fst).reverse := by
  induction formed with
  | single => rfl
  | joined _ _ _ ih => simp [ih]

theorem CutRun.FormedFrom.supports {s : Segment K} {side : CutSide} {block : List (CellId × Trapezoid K)}
    {run : CutRun K} (formed : FormedFrom s side block run) :
    ∀ row ∈ block, run.cell.left = (cutHalf s side row.2).left ∧
      run.cell.right = (cutHalf s side row.2).right := by
  induction formed with
  | single row =>
    rintro r hm
    obtain rfl := List.mem_singleton.mp hm
    exact ⟨rfl, rfl⟩
  | joined _ row same ih =>
    intro r hm
    rcases List.mem_append.mp hm with before | equal
    · exact ih r before
    · obtain rfl := List.mem_singleton.mp equal
      exact ⟨same.2.1, same.2.2⟩

theorem CutRun.Partition.member {s : Segment K} {side : CutSide} {rows : List (CellId × Trapezoid K)}
    {runs : List (CutRun K)} (partition : Partition s side rows runs) {run : CutRun K} (inRuns : run ∈ runs) :
    ∃ block, FormedFrom s side block run ∧ block ⊆ rows := by
  induction partition with
  | nil => simp at inRuns
  | cons first _ _ ih =>
    rcases List.mem_cons.mp inRuns with rfl | rest
    · exact ⟨_, first, fun _ hm => List.mem_append_left _ hm⟩
    · obtain ⟨block, formed, contained⟩ := ih rest
      exact ⟨block, formed, fun _ hm => List.mem_append_right _ (contained hm)⟩

section Decidable

variable [DecidableEq K]

private def collectRuns (s : Segment K) (side : CutSide) (run : CutRun K) :
    List (CellId × Trapezoid K) → List (CutRun K)
  | [] => [run]
  | (id, oldCell) :: rest =>
    let cell := cutHalf s side oldCell
    if run.cell.top = cell.bottom ∧ run.cell.left = cell.left ∧ run.cell.right = cell.right then
      collectRuns s side ⟨{ run.cell with top := cell.top }, id :: run.sourcesRev⟩ rest
    else
      run :: collectRuns s side ⟨cell, [id]⟩ rest

/-- Coalesce the cut halves of consecutive trapezoids, in bottom-to-top order. -/
def cutRuns (s : Segment K) (side : CutSide) :
    List (CellId × Trapezoid K) → List (CutRun K)
  | [] => []
  | (id, cell) :: rest => collectRuns s side ⟨cutHalf s side cell, [id]⟩ rest

private theorem collectRuns_partition (s : Segment K) (side : CutSide)
    (rest : List (CellId × Trapezoid K)) {block : List (CellId × Trapezoid K)} {run : CutRun K}
    (formed : CutRun.FormedFrom s side block run) :
    CutRun.Partition s side (block ++ rest) (collectRuns s side run rest) := by
  induction rest generalizing block run with
  | nil => exact .cons formed .nil (by simp)
  | cons row rest ih =>
    obtain ⟨id, cell⟩ := row
    simp only [collectRuns]
    split
    · rename_i same
      have extended := CutRun.FormedFrom.joined formed (id, cell) same
      simpa only [List.append_assoc, List.singleton_append] using ih extended
    · rename_i separate
      have next := ih (CutRun.FormedFrom.single (s := s) (side := side) (id, cell))
      exact .cons formed next (by
        intro r head
        have eq := Option.some.inj head
        subst r
        exact separate)

theorem cutRuns_partition (s : Segment K) (side : CutSide) (rows : List (CellId × Trapezoid K)) :
    CutRun.Partition s side rows (cutRuns s side rows) := by
  cases rows with
  | nil => exact .nil
  | cons row rest =>
    obtain ⟨id, cell⟩ := row
    exact collectRuns_partition s side rest (.single (id, cell))

private theorem collectRuns_sources (s : Segment K) (side : CutSide)
    (run : CutRun K) (thread : List (CellId × Trapezoid K)) :
    (collectRuns s side run thread).flatMap (fun r => r.sourcesRev.reverse) =
      run.sourcesRev.reverse ++ thread.map Prod.fst := by
  induction thread generalizing run with
  | nil => simp [collectRuns]
  | cons entry rest ih =>
    obtain ⟨id, cell⟩ := entry
    simp only [collectRuns]
    split <;> simp [ih, List.reverse_cons, List.append_assoc]

/-- Both lists of runs enumerate exactly the original sinks, in thread order. -/
theorem cutRuns_sources (s : Segment K) (side : CutSide)
    (thread : List (CellId × Trapezoid K)) :
    (cutRuns s side thread).flatMap (fun r => r.sourcesRev.reverse) = thread.map Prod.fst := by
  cases thread with
  | nil => rfl
  | cons entry rest =>
    obtain ⟨id, cell⟩ := entry
    simp [cutRuns, collectRuns_sources]

theorem source_in_cutRuns (s : Segment K) (side : CutSide)
    (thread : List (CellId × Trapezoid K)) {i : CellId} (member : i ∈ thread.map Prod.fst) :
    ∃ (index : Nat) (run : CutRun K), (cutRuns s side thread)[index]? = some run ∧ i ∈ run.sourcesRev := by
  rw [← cutRuns_sources s side] at member
  obtain ⟨run, hr, hi⟩ := List.mem_flatMap.mp member
  obtain ⟨index, hindex⟩ := List.mem_iff_getElem?.mp hr
  exact ⟨index, run, hindex, List.mem_reverse.mp hi⟩

private theorem collectRuns_length_le (s : Segment K) (side : CutSide)
    (run : CutRun K) (thread : List (CellId × Trapezoid K)) :
    (collectRuns s side run thread).length ≤ thread.length + 1 := by
  induction thread generalizing run with
  | nil => simp [collectRuns]
  | cons entry rest ih =>
    obtain ⟨id, cell⟩ := entry
    simp only [collectRuns]
    split
    · exact (ih _).trans (by simp)
    · exact Nat.succ_le_succ (ih _)

theorem cutRuns_length_le (s : Segment K) (side : CutSide)
    (thread : List (CellId × Trapezoid K)) : (cutRuns s side thread).length ≤ thread.length := by
  cases thread with
  | nil => simp [cutRuns]
  | cons entry rest => exact collectRuns_length_le s side _ rest

private def appendRuns (nodes : Array (Node K)) :
    List (CutRun K) → Array (Node K) × List (CellId × CellId)
  | [] => (nodes, [])
  | run :: rest =>
    let child := nodes.size
    let (nodes, tail) := appendRuns (nodes.push (.sink run.cell)) rest
    (nodes, run.sourcesRev.reverse.map (fun source => (source, child)) ++ tail)

omit [DecidableEq K] in
private theorem appendRuns_size (nodes : Array (Node K)) (runs : List (CutRun K)) :
    (appendRuns nodes runs).1.size = nodes.size + runs.length := by
  induction runs generalizing nodes with
  | nil => simp [appendRuns]
  | cons run rest ih =>
    simp [appendRuns, ih]
    omega

omit [DecidableEq K] in
private theorem appendRuns_sources (nodes : Array (Node K)) (runs : List (CutRun K)) :
    (appendRuns nodes runs).2.map Prod.fst = runs.flatMap (fun r => r.sourcesRev.reverse) := by
  induction runs generalizing nodes with
  | nil => rfl
  | cons run rest ih => simp [appendRuns, ih, List.map_map, Function.comp_def]

omit [DecidableEq K] in
private theorem appendRuns_old_node (nodes : Array (Node K)) (runs : List (CutRun K))
    {i : Nat} (inBounds : i < nodes.size) : (appendRuns nodes runs).1[i]? = nodes[i]? := by
  induction runs generalizing nodes with
  | nil => rfl
  | cons run rest ih =>
    simp only [appendRuns]
    have pushIn : i < (nodes.push (.sink run.cell)).size := by
      simpa only [Array.size_push] using Nat.lt_succ_of_lt inBounds
    exact (ih _ pushIn).trans ((Array.getElem?_push_lt inBounds).trans
      (Array.getElem?_eq_getElem inBounds).symm)

omit [DecidableEq K] in
private theorem appendRuns_new_node (nodes : Array (Node K)) {runs : List (CutRun K)}
    {index : Nat} {run : CutRun K} (atIndex : runs[index]? = some run) :
    (appendRuns nodes runs).1[nodes.size + index]? = some (.sink run.cell) := by
  induction runs generalizing nodes index with
  | nil => simp at atIndex
  | cons head tail ih =>
    cases index with
    | zero =>
      have eq := Option.some.inj atIndex
      subst run
      simp only [appendRuns, Nat.add_zero]
      rw [appendRuns_old_node _ _ (by simp), Array.getElem?_push]
      simp
    | succ j =>
      have indexEq : nodes.size + (j + 1) = (nodes.push (.sink head.cell)).size + j := by
        simp only [Array.size_push]
        omega
      change (appendRuns (nodes.push (.sink head.cell)) tail).1[nodes.size + (j + 1)]? = _
      rw [indexEq]
      exact ih (nodes.push (.sink head.cell)) (index := j) atIndex

omit [DecidableEq K] in
private theorem appendRuns_source_child (nodes : Array (Node K)) {runs : List (CutRun K)}
    {index i : Nat} {run : CutRun K} (atIndex : runs[index]? = some run)
    (source : i ∈ run.sourcesRev) : (i, nodes.size + index) ∈ (appendRuns nodes runs).2 := by
  induction runs generalizing nodes index with
  | nil => simp at atIndex
  | cons head tail ih =>
    cases index with
    | zero =>
      have eq := Option.some.inj atIndex
      subst run
      simp only [appendRuns, Nat.add_zero, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨i, by simpa using source, rfl⟩)
    | succ j =>
      have step := ih (nodes.push (.sink head.cell)) (index := j) atIndex
      have indexEq : nodes.size + (j + 1) = (nodes.push (.sink head.cell)).size + j := by
        simp only [Array.size_push]
        omega
      rw [indexEq]
      exact List.mem_append_right _ step

private theorem zip_sources {left right : List (CellId × CellId)}
    (same : left.map Prod.fst = right.map Prod.fst) :
    (left.zip right).map (fun pair => pair.1.1) = left.map Prod.fst := by
  induction left generalizing right with
  | nil => rfl
  | cons l ls ih =>
    cases right with
    | nil => simp at same
    | cons r rs =>
      have tails : ls.map Prod.fst = rs.map Prod.fst := (List.cons.inj same).2
      simp [ih tails]

private theorem mem_zip_of_source {left right : List (CellId × CellId)}
    (same : left.map Prod.fst = right.map Prod.fst) (unique : (left.map Prod.fst).Nodup)
    {l r : CellId × CellId} (hl : l ∈ left) (hr : r ∈ right) (key : l.1 = r.1) :
    (l, r) ∈ left.zip right := by
  induction left generalizing right with
  | nil => simp at hl
  | cons a as ih =>
    cases right with
    | nil => simp at hr
    | cons b bs =>
      have sameCons : a.1 :: as.map Prod.fst = b.1 :: bs.map Prod.fst := same
      obtain ⟨heads, tails⟩ := List.cons.inj sameCons
      have ⟨absent, rest⟩ := List.nodup_cons.mp unique
      rcases List.mem_cons.mp hl with rfl | hl <;> rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self
      · exfalso
        apply absent
        rw [tails]
        exact List.mem_map.mpr ⟨r, hr, key.symm⟩
      · exfalso
        exact absent (List.mem_map.mpr ⟨l, hl, key.trans heads.symm⟩)
      · exact List.mem_cons_of_mem _ (ih tails rest hl hr)

omit [DecidableEq K] in
private theorem replaceCuts_size (s : Segment K) (nodes : Array (Node K))
    (links : List ((CellId × CellId) × (CellId × CellId))) :
    (links.foldl (fun acc (l, r) => acc.setIfInBounds l.1 (.x s l.2 r.2)) nodes).size =
      nodes.size := by
  induction links generalizing nodes with
  | nil => rfl
  | cons link rest ih =>
    obtain ⟨left, right⟩ := link
    simp only [List.foldl_cons, ih, Array.size_setIfInBounds]

omit [DecidableEq K] in
private theorem replaceCuts_other_node (s : Segment K) (nodes : Array (Node K))
    (links : List ((CellId × CellId) × (CellId × CellId))) (i : Nat)
    (other : ∀ link ∈ links, link.1.1 ≠ i) :
    (links.foldl (fun acc (l, r) => acc.setIfInBounds l.1 (.x s l.2 r.2)) nodes)[i]? = nodes[i]? := by
  induction links generalizing nodes with
  | nil => rfl
  | cons link rest ih =>
    obtain ⟨left, right⟩ := link
    have different := other (left, right) List.mem_cons_self
    rw [List.foldl_cons, ih _ (fun e h => other e (List.mem_cons_of_mem _ h))]
    exact Array.getElem?_setIfInBounds_ne different

omit [DecidableEq K] in
private theorem replaceCuts_at_node (s : Segment K) (nodes : Array (Node K))
    {links : List ((CellId × CellId) × (CellId × CellId))} {l r : CellId × CellId}
    (member : (l, r) ∈ links) (unique : (links.map fun p => p.1.1).Nodup) (inBounds : l.1 < nodes.size) :
    (links.foldl (fun acc (a, b) => acc.setIfInBounds a.1 (.x s a.2 b.2)) nodes)[l.1]? =
      some (.x s l.2 r.2) := by
  induction links generalizing nodes with
  | nil => simp at member
  | cons pair rest ih =>
    obtain ⟨a, b⟩ := pair
    have ⟨absent, tailUnique⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with equal | tailMember
    · cases equal
      rw [List.foldl_cons, replaceCuts_other_node _ _ _ _ (fun x hx eq =>
        absent (List.mem_map.mpr ⟨x, hx, eq⟩))]
      simp [inBounds]
    · exact ih _ tailMember tailUnique (by simpa only [Array.size_setIfInBounds] using inBounds)

/-- Install the two sides of an already located thread and replace the old
sinks with their X decisions. Old sink IDs remain valid entry points. -/
def applyThread (m : TrapezoidMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) : TrapezoidMap K :=
  let (nodes, left) := appendRuns m.nodes (cutRuns s .left thread)
  let (nodes, right) := appendRuns nodes (cutRuns s .right thread)
  ⟨(left.zip right).foldl (fun acc (l, r) => acc.setIfInBounds l.1 (.x s l.2 r.2)) nodes⟩

/-- Thread installation changes only the visited old nodes and appends new sinks. -/
theorem applyThread_other_node (m : TrapezoidMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) {i : Nat} (inBounds : i < m.nodes.size)
    (other : i ∉ thread.map Prod.fst) : (m.applyThread s thread).nodes[i]? = m.nodes[i]? := by
  let left := appendRuns m.nodes (cutRuns s .left thread)
  let right := appendRuns left.1 (cutRuns s .right thread)
  change ((left.2.zip right.2).foldl
    (fun acc (l, r) => acc.setIfInBounds l.1 (.x s l.2 r.2)) right.1)[i]? = m.nodes[i]?
  rw [replaceCuts_other_node]
  · rw [appendRuns_old_node _ _ (by simp only [left, appendRuns_size]; omega),
      appendRuns_old_node _ _ inBounds]
  · rintro ⟨l, r⟩ member eq
    have leftSource : l ∈ left.2 := (List.of_mem_zip member).1
    apply other
    rw [← cutRuns_sources s .left thread, ← appendRuns_sources m.nodes]
    exact List.mem_map.mpr ⟨l, leftSource, eq⟩

theorem applyThread_nodes_size (m : TrapezoidMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) :
    (m.applyThread s thread).nodes.size =
      m.nodes.size + (cutRuns s .left thread).length + (cutRuns s .right thread).length := by
  simp only [applyThread, replaceCuts_size, appendRuns_size]

/-- Each visited source becomes an X decision naming its two coalesced runs. -/
theorem applyThread_at_source (m : TrapezoidMap K) (s : Segment K)
    (rows : List (CellId × Trapezoid K)) {i leftIndex rightIndex : Nat}
    {lo hi : CutRun K} (leftRun : (cutRuns s .left rows)[leftIndex]? = some lo)
    (rightRun : (cutRuns s .right rows)[rightIndex]? = some hi)
    (fromLeft : i ∈ lo.sourcesRev) (fromRight : i ∈ hi.sourcesRev)
    (inBounds : i < m.nodes.size) (unique : (rows.map Prod.fst).Nodup) :
    (m.applyThread s rows).nodes[i]? = some (.x s (m.nodes.size + leftIndex)
      (m.nodes.size + (cutRuns s .left rows).length + rightIndex)) := by
  let left := appendRuns m.nodes (cutRuns s .left rows)
  let right := appendRuns left.1 (cutRuns s .right rows)
  have keyLeft : left.2.map Prod.fst = rows.map Prod.fst := by
    rw [appendRuns_sources, cutRuns_sources]
  have keyRight : right.2.map Prod.fst = rows.map Prod.fst := by
    rw [appendRuns_sources, cutRuns_sources]
  have same := keyLeft.trans keyRight.symm
  have uniqueLeft : (left.2.map Prod.fst).Nodup := keyLeft ▸ unique
  have l := appendRuns_source_child m.nodes leftRun fromLeft
  have r := appendRuns_source_child left.1 rightRun fromRight
  have paired := mem_zip_of_source same uniqueLeft l r rfl
  have keyUnique : ((left.2.zip right.2).map fun p => p.1.1).Nodup := by
    rw [zip_sources same, keyLeft]
    exact unique
  have fits : i < right.1.size := by
    simp only [right, left, appendRuns_size]
    omega
  have replaced := replaceCuts_at_node s right.1 paired keyUnique fits
  simpa only [applyThread, left, right, appendRuns_size] using replaced

/-- Each coalesced left run has a fresh sink at its position after the old nodes. -/
theorem applyThread_left_run (m : TrapezoidMap K) (s : Segment K)
    (rows : List (CellId × Trapezoid K)) {index : Nat} {run : CutRun K}
    (atIndex : (cutRuns s .left rows)[index]? = some run)
    (inBounds : ∀ i ∈ rows.map Prod.fst, i < m.nodes.size) :
    (m.applyThread s rows).nodes[m.nodes.size + index]? = some (.sink run.cell) := by
  let left := appendRuns m.nodes (cutRuns s .left rows)
  let right := appendRuns left.1 (cutRuns s .right rows)
  change ((left.2.zip right.2).foldl
    (fun acc (l, r) => acc.setIfInBounds l.1 (.x s l.2 r.2)) right.1)[m.nodes.size + index]? = _
  rw [replaceCuts_other_node]
  · have inside : index < (cutRuns s .left rows).length := List.getElem?_eq_some_iff.mp atIndex |>.1
    rw [appendRuns_old_node _ _ (by simp only [left, appendRuns_size]; omega)]
    exact appendRuns_new_node m.nodes atIndex
  · intro pair member eq
    have fromLeft := (List.of_mem_zip member).1
    have source : pair.1.1 ∈ rows.map Prod.fst := by
      rw [← cutRuns_sources s .left rows, ← appendRuns_sources m.nodes]
      exact List.mem_map.mpr ⟨_, fromLeft, rfl⟩
    have fits := inBounds _ source
    change pair.1.1 = m.nodes.size + index at eq
    exact (Nat.not_lt_of_ge (Nat.le_add_right m.nodes.size index)) (eq ▸ fits)

/-- Each coalesced right run has a fresh sink following the left runs. -/
theorem applyThread_right_run (m : TrapezoidMap K) (s : Segment K)
    (rows : List (CellId × Trapezoid K)) {index : Nat} {run : CutRun K}
    (atIndex : (cutRuns s .right rows)[index]? = some run)
    (inBounds : ∀ i ∈ rows.map Prod.fst, i < m.nodes.size) :
    (m.applyThread s rows).nodes[m.nodes.size + (cutRuns s .left rows).length + index]? =
      some (.sink run.cell) := by
  let left := appendRuns m.nodes (cutRuns s .left rows)
  let right := appendRuns left.1 (cutRuns s .right rows)
  change ((left.2.zip right.2).foldl
    (fun acc (l, r) => acc.setIfInBounds l.1 (.x s l.2 r.2)) right.1)[
      m.nodes.size + (cutRuns s .left rows).length + index]? = _
  rw [replaceCuts_other_node]
  · simpa only [left, appendRuns_size] using appendRuns_new_node left.1 atIndex
  · intro pair member eq
    have fromLeft := (List.of_mem_zip member).1
    have source : pair.1.1 ∈ rows.map Prod.fst := by
      rw [← cutRuns_sources s .left rows, ← appendRuns_sources m.nodes]
      exact List.mem_map.mpr ⟨_, fromLeft, rfl⟩
    have fits := inBounds _ source
    change pair.1.1 = m.nodes.size + (cutRuns s .left rows).length + index at eq
    have below : m.nodes.size ≤ m.nodes.size + (cutRuns s .left rows).length + index :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    exact (Nat.not_lt_of_ge below) (eq ▸ fits)

private theorem applyThread_fresh_nodes (m : TrapezoidMap K) (s : Segment K)
    (rows : List (CellId × Trapezoid K))
    (inBounds : ∀ i ∈ rows.map Prod.fst, i < m.nodes.size)
    {i : Nat} (fresh : m.nodes.size ≤ i) (inside : i < (m.applyThread s rows).nodes.size) :
    (∃ (j : Nat) (run : CutRun K), (cutRuns s .left rows)[j]? = some run ∧
      i = m.nodes.size + j ∧ (m.applyThread s rows).nodes[i]? = some (.sink run.cell)) ∨
      ∃ (j : Nat) (run : CutRun K), (cutRuns s .right rows)[j]? = some run ∧
        i = m.nodes.size + (cutRuns s .left rows).length + j ∧
        (m.applyThread s rows).nodes[i]? = some (.sink run.cell) := by
  rw [applyThread_nodes_size] at inside
  by_cases left : i < m.nodes.size + (cutRuns s .left rows).length
  · let j := i - m.nodes.size
    have jBound : j < (cutRuns s .left rows).length := (Nat.sub_lt_iff_lt_add' fresh).mpr left
    let run := (cutRuns s .left rows)[j]'jBound
    have index : (cutRuns s .left rows)[j]? = some run := List.getElem?_eq_getElem jBound
    have address : i = m.nodes.size + j := (Nat.add_sub_of_le fresh).symm
    exact Or.inl ⟨j, run, index, address, address ▸ m.applyThread_left_run s rows index inBounds⟩
  · let j := i - (m.nodes.size + (cutRuns s .left rows).length)
    have below := Nat.le_of_not_gt left
    have jBound : j < (cutRuns s .right rows).length := (Nat.sub_lt_iff_lt_add' below).mpr inside
    let run := (cutRuns s .right rows)[j]'jBound
    have index : (cutRuns s .right rows)[j]? = some run := List.getElem?_eq_getElem jBound
    have address : i = m.nodes.size + (cutRuns s .left rows).length + j := (Nat.add_sub_of_le below).symm
    exact Or.inr ⟨j, run, index, address, address ▸ m.applyThread_right_run s rows index inBounds⟩

/-- Every live sink after cutting either survived the cut or is one of the
coalesced runs, with its corresponding allocated index. -/
theorem applyThread_cell_cases (m : TrapezoidMap K) (s : Segment K)
    (rows : List (CellId × Trapezoid K))
    (inBounds : ∀ i ∈ rows.map Prod.fst, i < m.nodes.size) (unique : (rows.map Prod.fst).Nodup)
    {i : Nat} {c : Trapezoid K} (live : (m.applyThread s rows).cell? i = some c) :
    (m.cell? i = some c ∧ i ∉ rows.map Prod.fst) ∨
      (∃ (j : Nat) (run : CutRun K), (cutRuns s .left rows)[j]? = some run ∧
        i = m.nodes.size + j ∧ c = run.cell) ∨
      ∃ (j : Nat) (run : CutRun K), (cutRuns s .right rows)[j]? = some run ∧
        i = m.nodes.size + (cutRuns s .left rows).length + j ∧ c = run.cell := by
  by_cases old : i < m.nodes.size
  · by_cases member : i ∈ rows.map Prod.fst
    · obtain ⟨j, l, hl, hsourceL⟩ := source_in_cutRuns s .left rows member
      obtain ⟨k, r, hr, hsourceR⟩ := source_in_cutRuns s .right rows member
      have replaced := m.applyThread_at_source s rows hl hr hsourceL hsourceR old unique
      simp [cell?, replaced] at live
    · exact Or.inl ⟨by simpa only [cell?, m.applyThread_other_node s rows old member] using live, member⟩
  · rcases m.applyThread_fresh_nodes s rows inBounds (Nat.le_of_not_gt old) (cell_lt_size live) with
        ⟨j, run, index, address, sink⟩ | ⟨j, run, index, address, sink⟩
    ·
      have same : run.cell = c := Option.some.inj (by simpa only [cell?, sink] using live)
      exact Or.inr (Or.inl ⟨j, run, index, address, same.symm⟩)
    ·
      have same : run.cell = c := Option.some.inj (by simpa only [cell?, sink] using live)
      exact Or.inr (Or.inr ⟨j, run, index, address, same.symm⟩)

/-- A cut leaves old history arcs intact and adds only arcs pointing to
fresh sinks. Thus index order still witnesses acyclicity. -/
theorem applyThread_forward (m : TrapezoidMap K) (s : Segment K)
    (rows : List (CellId × Trapezoid K))
    (inBounds : ∀ i ∈ rows.map Prod.fst, i < m.nodes.size) (unique : (rows.map Prod.fst).Nodup)
    (forward : m.Forward) : (m.applyThread s rows).Forward := by
  intro i node atNode j child
  have size := m.applyThread_nodes_size s rows
  by_cases old : i < m.nodes.size
  · by_cases member : i ∈ rows.map Prod.fst
    · obtain ⟨l, lo, leftRun, hLo⟩ := source_in_cutRuns s .left rows member
      obtain ⟨r, hi, rightRun, hHi⟩ := source_in_cutRuns s .right rows member
      have routed := m.applyThread_at_source s rows leftRun rightRun hLo hHi old unique
      have eq := Option.some.inj (atNode.symm.trans routed)
      subst node
      simp only [Node.children, List.mem_cons, List.not_mem_nil, or_false] at child
      have lFits := (List.getElem?_eq_some_iff.mp leftRun).1
      have rFits := (List.getElem?_eq_some_iff.mp rightRun).1
      rw [size]
      rcases child with rfl | rfl <;> omega
    · rw [m.applyThread_other_node s rows old member] at atNode
      obtain ⟨increase, fits⟩ := forward atNode j child
      exact ⟨increase, fits.trans_le (by rw [size]; omega)⟩
  · have fits := (Array.getElem?_eq_some_iff.mp atNode).1
    rcases m.applyThread_fresh_nodes s rows inBounds (Nat.le_of_not_gt old) fits with
        ⟨_, _, _, _, sink⟩ | ⟨_, _, _, _, sink⟩ <;>
      rw [Option.some.inj (atNode.symm.trans sink)] at child <;>
      exact (List.not_mem_nil child).elim

/-- Replacing old nodes preserves their indices. Each cut input cell creates at
most two new sinks before merging. -/
theorem applyThread_nodes_le (m : TrapezoidMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) :
    (m.applyThread s thread).nodes.size ≤ m.nodes.size + 2 * thread.length := by
  rw [applyThread_nodes_size]
  have left := cutRuns_length_le s .left thread
  have right := cutRuns_length_le s .right thread
  omega

theorem applyThread_two_merge_right (m : TrapezoidMap K) (s : Segment K)
    (lowerId upperId : CellId) (lower upper : Trapezoid K) (hWall : lower.top = upper.bottom)
    (hLeft : lower.left ≠ upper.left) (hRight : lower.right = upper.right) :
    (m.applyThread s [(lowerId, lower), (upperId, upper)]).nodes =
      let start := m.nodes.size
      let nodes := ((m.nodes.push (.sink { lower with right := some s })).push
        (.sink { upper with right := some s })).push
        (.sink { lower with left := some s, top := upper.top })
      (nodes.setIfInBounds lowerId (.x s start (start + 2))).setIfInBounds upperId
        (.x s (start + 1) (start + 2)) := by
  simp [applyThread, cutRuns, collectRuns, appendRuns, cutHalf, hWall, hLeft, hRight]

end Decidable
end TrapezoidMap
end Seidel
