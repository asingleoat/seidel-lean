import Seidel.DivisionFree.Embedding
import Seidel.FinalStage

namespace Seidel.DivisionFree

open Chazelle (Instr)
open Chazelle.Polygon (Triangle)
open private Ram.read Ram.write Ram.getVertex from Seidel.Ram
open private Barish.runTableWith Barish.tableRegister Barish.tableWord from Seidel.FinalStage

/-- The scalar instructions available to a ring exclude field division. -/
def ringInstruction : Instr → Bool
  | .divR .. => false
  | _ => true

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
/-- Check the entire compiled program, including instructions on untaken branches. -/
theorem finalProgram_divisionFree :
    Barish.finalProgram.length = 628 ∧ Barish.finalProgram.all ringInstruction = true := by
  decide

variable {A : Type} [Ring A] [LinearOrder A]

/-- Evaluate the ring instruction set. An unsupported division instruction faults. -/
private def run (program : Array Instr) (P : Polygon A) : Nat → Ram.State A → Option (List Triangle)
  | fuel, c =>
    match program[c.pc]? with
    | some .halt => some c.outputRev.reverse
    | some ins =>
      match fuel with
      | 0 => none
      | k + 1 => (Ram.stepWith (fun _ _ => none) P c ins).bind (run program P k)
    | none => none

/-- Execute the compiled triangulation stage using only ring arithmetic and comparisons. -/
def runFinal (P : Polygon A) (table : Chazelle.Final.TrapTable) : Option (List Triangle) :=
  let records := table.toArray
  run Barish.finalProgram.toArray P (10000 * (P.vertices.size + 1))
    (Ram.seedWords A 0 (Barish.tableRegister records.size) (Barish.tableWord records)
      (Chazelle.Core.ALLOC + 1) (4 * table.length))

variable {B : Type} [Field B] [LinearOrder B] (f : Embedding A B)

private def mapState (c : Ram.State A) : Ram.State B :=
  ⟨c.pc, c.nreg, c.rreg.map f, c.nmem, c.rmem.map f, c.outputRev⟩

@[simp] private theorem map_pc (c : Ram.State A) : (mapState f c).pc = c.pc := rfl

@[simp] private theorem map_output (c : Ram.State A) : (mapState f c).outputRev = c.outputRev := rfl

@[simp] private theorem map_read (xs : Array A) (i : Nat) :
    Ram.read (xs.map f) i = f (Ram.read xs i) := by
  cases slot : xs[i]? <;> simp [Ram.read, slot]

@[simp] private theorem map_write (xs : Array A) (i : Nat) (a : A) :
    (Ram.write xs i a).map f = Ram.write (xs.map f) i (f a) := by
  unfold Ram.write
  simp only [Array.size_map]
  split <;> simp

@[simp] private theorem map_getVertex (P : Polygon A) (i : Nat) :
    Ram.getVertex (mapPolygon f P) i = mapPoint f (Ram.getVertex P i) := by
  change ((P.vertices.map (mapPoint f))[i]?).getD ⟨0, 0⟩ = mapPoint f (P.vertices[i]?.getD ⟨0, 0⟩)
  cases vertex : P.vertices[i]? <;> simp [vertex, mapPoint]

private theorem map_step (P : Polygon A) (c : Ram.State A) (ins : Instr) (ok : ringInstruction ins) :
    Ram.step (mapPolygon f P) (mapState f c) ins =
      (Ram.stepWith (fun _ _ => none) P c ins).map (mapState f) := by
  cases ins <;> simp_all [Ram.step, mapState, ringInstruction]
  all_goals try split_ifs <;> simp_all
  all_goals exact ite_eq_right (not_lt_of_ge (by assumption))

private theorem map_run (P : Polygon A) (program : List Instr)
    (safe : program.all ringInstruction = true) (fuel : Nat) (c : Ram.State A) :
    Ram.run program.toArray (mapPolygon f P) fuel (mapState f c) = run program.toArray P fuel c := by
  induction fuel generalizing c with
  | zero =>
    unfold Ram.run run
    simp only [map_pc, List.getElem?_toArray]
    cases atPc : program[c.pc]? with
    | none => rfl
    | some ins => cases ins <;> rfl
  | succ fuel ih =>
    unfold Ram.run run
    simp only [map_pc, List.getElem?_toArray]
    cases atPc : program[c.pc]? with
    | none => rfl
    | some ins =>
      have ok := List.all_eq_true.mp safe ins (List.mem_of_getElem? atPc)
      cases ins <;> simp only [map_output, map_step f P c _ ok, Option.bind_map, Function.comp_def, ih]

@[simp] private theorem map_seedWords (pc : Nat) (nreg nmem : Nat → Nat) (registers words : Nat) :
    mapState f (Ram.seedWords A pc nreg nmem registers words) =
      Ram.seedWords B pc nreg nmem registers words := by simp [mapState, Ram.seedWords]

/-- Both executions emit the same vertex IDs, with the same failure behavior for arbitrary tables. -/
theorem map_runFinal (P : Polygon A) (table : Chazelle.Final.TrapTable) :
    Barish.runFinal (mapPolygon f P) table = runFinal P table := by
  unfold Barish.runFinal Barish.runTableWith runFinal
  simp only [mapPolygon_size, ← map_seedWords f]
  exact map_run f P _ finalProgram_divisionFree.2 _ _

end Seidel.DivisionFree
