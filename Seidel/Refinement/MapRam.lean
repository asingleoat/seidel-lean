import Seidel.Refinement.MapPolygon
import Seidel.FinalStage

namespace Seidel.Refinement

open Chazelle (Instr)
open private Ram.read Ram.write Ram.getVertex from Seidel.Ram
open private Barish.runTableWith from Seidel.FinalStage

variable {A B : Type} [Field A] [LinearOrder A] [Field B] [LinearOrder B] (f : A →+*o B)

def mapState (c : Ram.State A) : Ram.State B :=
  ⟨c.pc, c.nreg, c.rreg.map f, c.nmem, c.rmem.map f, c.outputRev⟩

@[simp] private theorem map_pc (c : Ram.State A) : (mapState f c).pc = c.pc := rfl

@[simp] private theorem map_output (c : Ram.State A) : (mapState f c).outputRev = c.outputRev := rfl

@[simp] private theorem map_Ram.read (xs : Array A) (i : Nat) :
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

theorem map_step (P : Polygon A) (c : Ram.State A) (ins : Instr) :
    Ram.step (mapPolygon f P) (mapState f c) ins = (Ram.step P c ins).map (mapState f) := by
  cases ins <;> simp [Ram.step, mapState]
  all_goals try split_ifs <;> simp_all [mapState]
  all_goals exact ite_eq_right (not_lt_of_ge (by assumption))

theorem map_run (P : Polygon A) (program : Array Instr) (fuel : Nat) (c : Ram.State A) :
    Ram.run program (mapPolygon f P) fuel (mapState f c) = Ram.run program P fuel c := by
  induction fuel generalizing c with
  | zero =>
    unfold Ram.run
    simp only [map_pc]
    cases atPc : program[c.pc]? with
    | none => rfl
    | some ins => cases ins <;> rfl
  | succ fuel ih =>
    unfold Ram.run
    simp only [map_pc]
    cases atPc : program[c.pc]? with
    | none => rfl
    | some ins =>
      cases ins <;> simp only [map_output, map_step, Option.bind_map, Function.comp_def, ih]

@[simp] private theorem map_seedWords (pc : Nat) (nreg nmem : Nat → Nat) (registers words : Nat) :
    mapState f (Ram.seedWords A pc nreg nmem registers words) =
      Ram.seedWords B pc nreg nmem registers words := by simp [mapState, Ram.seedWords]

/-- The final triangulation interpreter returns the same original IDs when
its operations are performed in the executable subfield. -/
theorem map_runFinal (P : Polygon A) (table : Chazelle.Final.TrapTable) :
    Barish.runFinal (mapPolygon f P) table = Barish.runFinal P table := by
  unfold Barish.runFinal Barish.runTableWith
  simp only [mapPolygon_size, ← map_seedWords f, map_run f]

end Seidel.Refinement
