import Seidel.Polygon
import Seidel.BarishBridge
import Chazelle.Machine.Structured

namespace Seidel.Ram

open Chazelle (Config Instr)
open Chazelle.Polygon (Triangle)

/-- A finite implementation of the final program's register and memory files.
Unread addresses contain zero, and output is accumulated in reverse order. -/
structure State (K : Type) where
  pc : Nat := 0
  nreg : Array Nat := #[]
  rreg : Array K := #[]
  nmem : Array Nat := #[]
  rmem : Array K := #[]
  outputRev : List Triangle := []

private def read {α : Type} [OfNat α 0] (xs : Array α) (i : Nat) : α :=
  xs[i]?.getD 0

private def write {α : Type} [OfNat α 0] (xs : Array α) (i : Nat) (value : α) : Array α :=
  if fits : i < xs.size then xs.set i value
  else (xs ++ Array.replicate (i - xs.size) 0).push value

private theorem read_write {α : Type} [OfNat α 0] (xs : Array α) (i : Nat) (value : α) :
    read (write xs i value) = Chazelle.upd (read xs) i value := by
  funext j
  unfold write read Chazelle.upd
  split_ifs with fits same same
  · subst j
    simp [fits]
  · simp [Ne.symm same]
  · subst j
    have size : (xs ++ Array.replicate (i - xs.size) (0 : α)).size = i := by simp; omega
    rw [Array.getElem?_push, size]
    simp
  · by_cases before : j < xs.size
    · simp [Array.getElem?_append_left, before]
    · have size : (xs ++ Array.replicate (i - xs.size) (0 : α)).size = i := by simp; omega
      rcases lt_or_gt_of_ne same with below | above
      · have inPad : j - xs.size < i - xs.size := by omega
        rw [Array.getElem?_push, size, ite_eq_right same, Array.getElem?_append_right (Nat.le_of_not_gt before)]
        simp [inPad, Array.getElem?_eq_none (Nat.le_of_not_gt before)]
      · have outside : ((xs ++ Array.replicate (i - xs.size) (0 : α)).push value).size ≤ j := by
          simpa only [Array.size_push, size] using Nat.succ_le_of_lt above
        simp only [Array.getElem?_eq_none outside, Array.getElem?_eq_none (Nat.le_of_not_gt before)]

def meaning (c : State ℝ) : Config where
  pc := c.pc
  nreg := read c.nreg
  rreg := read c.rreg
  nmem := read c.nmem
  rmem := read c.rmem
  output := c.outputRev.reverse

/-- Load just the natural register and memory files. No geometric scalar
values or specification configuration are needed to start the executable. -/
def seedWords (K : Type) (pc : Nat) (nreg nmem : Nat → Nat) (registers words : Nat) : State K :=
  { pc
    nreg := Array.ofFn fun i : Fin registers => nreg i
    nmem := Array.ofFn fun i : Fin words => nmem i }

/-- Interpret the natural files of the specification configuration. -/
def seed (K : Type) (c : Config) (registers words : Nat) : State K :=
  seedWords K c.pc c.nreg c.nmem registers words

theorem meaning_seed (c : Config) (registers words : Nat)
    (regZero : ∀ i, registers ≤ i → c.nreg i = 0)
    (memZero : ∀ i, words ≤ i → c.nmem i = 0)
    (realReg : c.rreg = fun _ => 0) (realMem : c.rmem = fun _ => 0)
    (output : c.output = []) :
    meaning (seed ℝ c registers words) = c := by
  have loaded (file : Nat → Nat) (count : Nat) (zero : ∀ i, count ≤ i → file i = 0) :
      read (Array.ofFn fun i : Fin count => file i) = file := by
    funext i
    by_cases fits : i < count
    · simp [read, fits]
    · simp [read, fits, zero i (Nat.le_of_not_gt fits)]
  have empty : read (#[] : Array ℝ) = fun _ => 0 := by
    funext i
    simp [read]
  cases c
  simp_all [seed, seedWords, meaning]

variable {K : Type} [Ring K] [LinearOrder K]

private def getVertex (P : Seidel.Polygon K) (i : Nat) : Point K :=
  P.vertices[i]?.getD ⟨0, 0⟩

/-- Execute one instruction with an explicit partial scalar division operation. -/
@[simp] def stepWith (divide : K → K → Option K) (P : Seidel.Polygon K) (c : State K) (ins : Instr) : Option (State K) :=
  let n := read c.nreg
  let r := read c.rreg
  let d := { c with pc := c.pc + 1 }
  match ins with
  | .halt => none
  | .inputSize i => some { d with nreg := write c.nreg i P.vertices.size }
  | .constN i v => some { d with nreg := write c.nreg i v }
  | .copyN i a => some { d with nreg := write c.nreg i (n a) }
  | .addN i a b => some { d with nreg := write c.nreg i (n a + n b) }
  | .subN i a b => some { d with nreg := write c.nreg i (n a - n b) }
  | .loadN i a => some { d with nreg := write c.nreg i (read c.nmem (n a)) }
  | .storeN a i => some { d with nmem := write c.nmem (n a) (n i) }
  | .constR i z => some { d with rreg := write c.rreg i z }
  | .copyR i a => some { d with rreg := write c.rreg i (r a) }
  | .addR i a b => some { d with rreg := write c.rreg i (r a + r b) }
  | .subR i a b => some { d with rreg := write c.rreg i (r a - r b) }
  | .mulR i a b => some { d with rreg := write c.rreg i (r a * r b) }
  | .divR i a b =>
    (divide (r a) (r b)).map fun value => { d with rreg := write c.rreg i value }
  | .loadR i a => some { d with rreg := write c.rreg i (read c.rmem (n a)) }
  | .storeR a i => some { d with rmem := write c.rmem (n a) (r i) }
  | .readX i a => some { d with rreg := write c.rreg i (getVertex P (n a)).x }
  | .readY i a => some { d with rreg := write c.rreg i (getVertex P (n a)).y }
  | .jump l => some { c with pc := l }
  | .brLtN a b l => some { c with pc := if n a < n b then l else d.pc }
  | .brLtR a b l => some { c with pc := if r a < r b then l else d.pc }
  | .emit a b i => some { d with outputRev := (n a, n b, n i) :: c.outputRev }

variable {F : Type} [Field F] [LinearOrder F]

/-- Execute a field instruction, faulting on a zero denominator. -/
def step (P : Seidel.Polygon F) (c : State F) (ins : Instr) : Option (State F) :=
  stepWith (fun a b => if b = 0 then none else some (a / b)) P c ins

/-- Run until halt, a fault, or exhaustion of the instruction budget. -/
def run (program : Array Instr) (P : Seidel.Polygon F) : Nat → State F → Option (List Triangle)
  | fuel, c =>
    match program[c.pc]? with
    | some .halt => some c.outputRev.reverse
    | some ins =>
      match fuel with
      | 0 => none
      | k + 1 => (step P c ins).bind (run program P k)
    | none => none

private theorem vertex_meaning (P : Seidel.Polygon ℝ) (i : Nat) :
    Barish.point (getVertex P i) = (Barish.polygon P).vtx i := by
  by_cases valid : i < P.vertices.size
  · let id : P.Index := ⟨i, valid⟩
    rw [← show id.val = i from rfl, Barish.vtx]
    simp [getVertex, Polygon.vertex]
  · simp [getVertex, Barish.point, Chazelle.Polygon.vtx,
      List.getD_eq_getElem?_getD, Barish.polygon, valid]

private theorem step_meaning (P : Seidel.Polygon ℝ) (c : State ℝ) (program : List Instr)
    {ins : Instr} (code : program[c.pc]? = some ins) :
    (step P c ins).map meaning = Chazelle.step program (Barish.polygon P) (meaning c) := by
  have x i := congrArg Prod.fst (vertex_meaning P i)
  have y i := congrArg Prod.snd (vertex_meaning P i)
  have code' : program[(meaning c).pc]? = some ins := code
  simp only [Chazelle.step, code']
  cases ins <;>
    simp [step, meaning, read_write, Barish.point, ← x, ← y]
  all_goals split_ifs <;> simp_all [meaning, read_write]
  all_goals exact (ite_eq_right (not_lt_of_ge (by assumption))).symm

/-- The array implementation produces the observed output of a real RAM
execution whenever its verified budget reaches the halt instruction. -/
theorem run_meaning (P : Seidel.Polygon ℝ) (program : List Instr)
    {c : State ℝ} {result : Config} {k fuel : Nat} (enough : k ≤ fuel)
    (ran : Chazelle.run program (Barish.polygon P) k (meaning c) = some result)
    (halted : Chazelle.AtHalt program result) :
    run program.toArray P fuel c = some result.output := by
  induction k generalizing c fuel with
  | zero =>
    have eq : meaning c = result := Option.some.inj ran
    subst result
    have code : program[c.pc]? = some .halt := halted
    cases fuel <;> simp [run, code, meaning]
  | succ k ih =>
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have realStep : ∃ next, Chazelle.step program (Barish.polygon P) (meaning c) = some next ∧
        Chazelle.run program (Barish.polygon P) k next = some result :=
      Option.bind_eq_some_iff.mp ran
    obtain ⟨next, exec, tail⟩ := realStep
    cases code : program[c.pc]? with
    | none =>
      have code' : program[(meaning c).pc]? = none := code
      simp [Chazelle.step, code'] at exec
    | some ins =>
      obtain ⟨nextState, taken, eq⟩ :=
        Option.map_eq_some_iff.mp ((step_meaning P c program code).trans exec)
      have proceed : run program.toArray P (fuel' + 1) c = run program.toArray P fuel' nextState := by
        rw [run, List.getElem?_toArray, code]
        cases ins <;> simp_all [step]
      rw [proceed]
      exact ih (by omega) (eq.symm ▸ tail)

end Seidel.Ram
