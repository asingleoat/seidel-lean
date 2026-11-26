import Seidel.InteriorTable
import Seidel.Ram
import Seidel.FinalContract

namespace Seidel.Barish

open Chazelle (Config WordsBounded)
open Chazelle.Polygon (Triangle)
open Chazelle.Core
open Chazelle.Final
open Chazelle.Machine (Exec Stmt)

private def tableRegister (count : Nat) (r : Nat) : Nat :=
  if r = REG_TRAPLEN then count else if r = REG_CHORD ∨ r = ALLOC then 4 * count else 0

private def tableWord (records : Array TrapRec) (address : Nat) : Nat :=
  match records[address / 4]? with
  | none => 0
  | some r =>
    match address % 4 with
    | 0 => r.left
    | 1 => r.right
    | 2 => r.top
    | _ => r.bot

/-- Store each trapezoid as four consecutive natural words, starting at zero.
The empty chord table starts at the end of the trapezoid table. -/
def tableConfig (table : TrapTable) : Config :=
  let records := table.toArray
  { Chazelle.initConfig with nreg := tableRegister records.size, nmem := tableWord records }

private theorem tableConfig_records (table : TrapTable) :
    TrapTableAt (tableConfig table).nmem 0 table := by
  intro i hi
  have found : table.toArray[i]? = some (table.getD i ⟨0, 0, 0, 0⟩) := by
    simp [List.getD_eq_getElem?_getD, hi]
  have addr (f : ℕ) (h : f < 4) : (4 * i + f) / 4 = i := by omega
  have offset (f : ℕ) (h : f < 4) : (4 * i + f) % 4 = f := by omega
  have firstAddr : 4 * i / 4 = i := by omega
  have firstOffset : 4 * i % 4 = 0 := by omega
  simp only [Nat.zero_add, tableConfig, tableWord, firstAddr, addr 1 (by decide), addr 2 (by decide), addr 3 (by decide),
    firstOffset, offset 1 (by decide), offset 2 (by decide), offset 3 (by decide), found]
  trivial

theorem tableConfig_ready (P : Seidel.Polygon ℝ) (simple : P.Simple) {table : TrapTable}
    (valid : IsTrapTable (polygon P) table) :
    TablesReady (polygon P) (tableConfig table) := by
  have empty := empty_chords_of_distinct_heights (Barish.simple P simple)
    (fun _ _ hi hj eq => distinct_heights P hi hj eq)
  exact ⟨table, [], valid, empty, by simp [tableConfig, tableRegister, REG_TRAPLEN],
    by simpa [tableConfig, tableRegister, REG_TRAP, REG_TRAPLEN, REG_CHORD, ALLOC] using tableConfig_records table,
    by simp [tableConfig, tableRegister, REG_CHORDLEN, REG_TRAPLEN, REG_CHORD, ALLOC],
    by simp [ChordTableAt],
    by simp [tableConfig, tableRegister, REG_TRAP, REG_TRAPLEN, REG_CHORD, ALLOC],
    by simp [tableConfig, tableRegister, REG_TRAPLEN, REG_CHORD, ALLOC],
    rfl⟩

private theorem tableConfig_wordsBounded (P : Seidel.Polygon ℝ) (simple : P.Simple)
    {table : TrapTable} (valid : IsTrapTable (polygon P) table) :
    WordsBounded (4 * table.length + (polygon P).n) (tableConfig table) := by
  constructor
  · intro r
    simp only [tableConfig, tableRegister, List.size_toArray]
    split_ifs <;> omega
  · intro address
    simp only [tableConfig, tableWord, List.getElem?_toArray]
    split
    · omega
    next r found =>
      obtain ⟨D, rfl⟩ := valid.exists_of_mem (List.mem_of_getElem? found)
      have hi := D.isTrap.hi
      have hj := D.isTrap.hj
      have ht := D.top_lt (Barish.simple P simple)
      have hb := D.bot_lt (Barish.simple P simple)
      simp only [trapRecOf]
      split <;> omega

def finalWords (n : ℕ) (table : TrapTable) : ℕ := 4 * table.length + 100 * (n + 1)

theorem finalWords_fastTrapTable_le {P : Seidel.Polygon ℝ} (m : P.IndexedMap) :
    finalWords P.vertices.size (fastTrapTable m) ≤ 4 * m.map.history.nodes.size + 100 * (P.vertices.size + 1) := by
  unfold finalWords
  have h := fastTrapTable_length_le m
  omega

private def withHalt (statement : Stmt) : List Chazelle.Instr := Stmt.compile statement 0 ++ [.halt]

def finalProgram : List Chazelle.Instr := withHalt finalStmt

private theorem run_compiled (P : Seidel.Polygon ℝ) (statement : Stmt)
    {initial result : Config} {seed : Ram.State ℝ} {words steps fuel : Nat}
    (same : Ram.meaning seed = { initial with pc := 0 })
    (exec : Exec (polygon P) words statement initial result steps) (enough : steps ≤ fuel) :
    Ram.run (withHalt statement).toArray P fuel seed = some result.output := by
  have placed := exec.runsTo (Chazelle.Machine.SubAt.append_left (Stmt.compile statement 0) [.halt])
  rw [Nat.zero_add] at placed
  have halted : Chazelle.AtHalt (withHalt statement) { result with pc := Stmt.codeSize statement } := by
    unfold Chazelle.AtHalt withHalt
    rw [← Stmt.length_compile statement 0]
    exact List.getElem?_concat_length
  have executed : Chazelle.run (withHalt statement) (polygon P) steps (Ram.meaning seed) =
      some { result with pc := Stmt.codeSize statement } := same.symm ▸ placed.run_eq
  exact Ram.run_meaning P (withHalt statement)
    (result := { result with pc := Stmt.codeSize statement }) enough executed halted

private theorem tableSeed_meaning (table : TrapTable) :
    Ram.meaning (Ram.seed ℝ (tableConfig table) (ALLOC + 1) (4 * table.length)) =
      tableConfig table := by
  apply Ram.meaning_seed _ _ _ ?_ ?_ rfl rfl rfl
  · intro i large
    simp only [tableConfig, tableRegister, REG_TRAPLEN, REG_CHORD, ALLOC] at large ⊢
    have trap : i ≠ 9991 := by omega
    have chord : i ≠ 9992 := by omega
    have alloc : i ≠ 9999 := by omega
    simp [trap, chord, alloc]
  · intro i large
    have past : table.length ≤ i / 4 := by omega
    simp [tableConfig, tableWord, List.getElem?_eq_none past]

private def runTableWith {K : Type} [Field K] [LinearOrder K] (statement : Stmt)
    (P : Seidel.Polygon K) (table : TrapTable) :
    Option (List Triangle) :=
  let records := table.toArray
  Ram.run (withHalt statement).toArray P (10000 * (P.vertices.size + 1))
    (Ram.seedWords K 0 (tableRegister records.size) (tableWord records) (ALLOC + 1) (4 * table.length))

private theorem runTableWith_correct (P : Seidel.Polygon ℝ) (statement : Stmt) (table : TrapTable)
    {result : Config} {words steps : Nat}
    (exec : Exec (polygon P) words statement (tableConfig table) result steps)
    (enough : steps ≤ 10000 * (P.vertices.size + 1)) :
    runTableWith statement P table = some result.output :=
  run_compiled P statement (initial := tableConfig table) (tableSeed_meaning table) exec enough

/-- The final program can also be evaluated over exact rational coordinates. -/
def runFinal {K : Type} [Field K] [LinearOrder K] (P : Seidel.Polygon K) (table : TrapTable) :
    Option (List Triangle) :=
  runTableWith finalStmt P table

/-- Execute the reused final stage on a table in the original coordinates.
The output consists of original vertex IDs and conforms to the closed polygon. -/
theorem finalTable_correct (P : Seidel.Polygon ℝ) (simple : P.Simple) {table : TrapTable}
    (valid : IsTrapTable (polygon P) table) :
    ∃ result steps, Exec (polygon P) (finalWords P.vertices.size table) finalStmt
        (tableConfig table) result steps ∧
      steps ≤ 10000 * (P.vertices.size + 1) ∧ (polygon P).Triangulates result.output := by
  have room : (tableConfig table).nreg ALLOC + 100 * ((polygon P).n + 1) ≤
      finalWords P.vertices.size table := by simp [tableConfig, tableRegister, finalWords, REG_TRAPLEN, REG_CHORD, ALLOC]
  have words : WordsBounded (finalWords P.vertices.size table) (tableConfig table) := by
    obtain ⟨regs, mem⟩ := tableConfig_wordsBounded P simple valid
    have le : 4 * table.length + (polygon P).n ≤ finalWords P.vertices.size table := by
      rw [n]
      unfold finalWords
      omega
    exact ⟨fun r => (regs r).trans le, fun a => (mem a).trans le⟩
  simpa using finalStmt_correct (polygon P) (Barish.simple P simple) _ _ words
    (tableConfig_ready P simple valid) room

/-- Every polygon edge order reaches the same closed region and emits a
conforming triangulation through the same named final-stage program. -/
theorem triangulate_exec_correct (P : Seidel.Polygon ℝ) (simple : P.Simple)
    {order : List P.Index} (perm : (order.map P.edge).Perm P.edges) :
    ∃ map table result steps,
      P.trapezoidateIndexed order = some map ∧ fastTrapTable map = table ∧
      Exec (polygon P) (finalWords P.vertices.size table) finalStmt (tableConfig table) result steps ∧
      steps ≤ 10000 * (P.vertices.size + 1) ∧ (polygon P).Triangulates result.output := by
  obtain ⟨map, run, _, verified, correct⟩ := P.trapezoidateIndexed_prefix_correct simple perm order.length
  rw [List.take_length] at run correct
  have valid := fastTrapTable_valid_of_perm simple correct verified ((List.reverse_perm _).trans perm)
  obtain ⟨result, steps, exec, time, geometry⟩ := finalTable_correct P simple valid
  exact ⟨map, fastTrapTable map, result, steps, run, rfl, exec, time, geometry⟩

/-- Build the Seidel trapezoidation in the supplied order and triangulate
its selected cells with the monotone-piece final stage. -/
def triangulate {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : Seidel.Polygon K) (order : List P.Index) : Option (List Triangle) :=
  (P.trapezoidateIndexed order).bind (fun map => runFinal P (fastTrapTable map))

theorem triangulate_correct (P : Seidel.Polygon ℝ) (simple : P.Simple)
    {order : List P.Index} (perm : (order.map P.edge).Perm P.edges) :
    ∃ triangles, triangulate P order = some triangles ∧ (polygon P).Triangulates triangles := by
  obtain ⟨map, table, result, steps, built, read, exec, time, geometry⟩ :=
    triangulate_exec_correct P simple perm
  subst table
  refine ⟨result.output, ?_, geometry⟩
  rw [triangulate, built, Option.bind_some, runFinal]
  exact runTableWith_correct P finalStmt (fastTrapTable map) exec time

end Seidel.Barish
