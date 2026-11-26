import Seidel.IEEE.GuardedPredicates
import Seidel.IEEE.IntervalAddModel
import Seidel.FinalStage

namespace Seidel.IEEE.Binary64

open Chazelle (Instr)
open Chazelle.Polygon (Triangle)
open private Ram.read Ram.write Ram.read_write Ram.getVertex from Seidel.Ram
open private Barish.runTableWith Barish.runTableWith_correct Barish.tableRegister Barish.tableWord from Seidel.FinalStage

private def realConstant (z : Int) : Option Float :=
  if z = 0 then some 0 else if z = 1 then some 1 else if z = -1 then some (-1) else none

/-- A single step of the final program with partial, fixed-width scalar
operations. The variable-size arrays store binary64 endpoints and indices. -/
private def step (vertices : Array Box) (c : Ram.State Interval) (ins : Instr) :
    Option (Ram.State Interval) :=
  let n := Ram.read c.nreg
  let r := Ram.read c.rreg
  let p (i : Nat) : Box := vertices[i]?.getD ⟨0, 0⟩
  let d := { c with pc := c.pc + 1 }
  let setScalar := fun i v => { d with rreg := Ram.write c.rreg i v }
  match ins with
  | .halt | .divR .. => none
  | .inputSize i => some { d with nreg := Ram.write c.nreg i vertices.size }
  | .constN i v => some { d with nreg := Ram.write c.nreg i v }
  | .copyN i a => some { d with nreg := Ram.write c.nreg i (n a) }
  | .addN i a b => some { d with nreg := Ram.write c.nreg i (n a + n b) }
  | .subN i a b => some { d with nreg := Ram.write c.nreg i (n a - n b) }
  | .loadN i a => some { d with nreg := Ram.write c.nreg i (Ram.read c.nmem (n a)) }
  | .storeN a i => some { d with nmem := Ram.write c.nmem (n a) (n i) }
  | .constR i z => ((realConstant z).bind Interval.point).map (setScalar i)
  | .copyR i a => some (setScalar i (r a))
  | .addR i a b => (Interval.add (r a) (r b)).map (setScalar i)
  | .subR i a b => (Interval.sub (r a) (r b)).map (setScalar i)
  | .mulR i a b => (Interval.mul (r a) (r b)).map (setScalar i)
  | .loadR i a => some (setScalar i (Ram.read c.rmem (n a)))
  | .storeR a i => some { d with rmem := Ram.write c.rmem (n a) (r i) }
  | .readX i a => some (setScalar i (p (n a)).x)
  | .readY i a => some (setScalar i (p (n a)).y)
  | .jump l => some { c with pc := l }
  | .brLtN a b l => some { c with pc := if n a < n b then l else d.pc }
  | .brLtR a b l => (Interval.less (r a) (r b)).map fun lt =>
      { c with pc := if lt then l else d.pc }
  | .emit a b i => some { d with outputRev := (n a, n b, n i) :: c.outputRev }

private def run (program : Array Instr) (vertices : Array Box) :
    Nat → Ram.State Interval → Option (List Triangle)
  | fuel, c =>
    match program[c.pc]? with
    | some .halt => some c.outputRev.reverse
    | some ins =>
      match fuel with
      | 0 => none
      | k + 1 => (step vertices c ins).bind (run program vertices k)
    | none => none

/-- Run the final monotone decomposition and triangulation stage from a
supplied table. A branch with an unresolved floating comparison stops the
run. -/
def guardedFinishBoxes (vertices : Array Box) (table : Chazelle.Final.TrapTable) :
    Option (List Triangle) :=
  let records := table.toArray
  run Barish.finalProgram.toArray vertices (10000 * (vertices.size + 1))
    (Ram.seedWords Interval 0 (Barish.tableRegister records.size) (Barish.tableWord records)
      (Chazelle.Core.ALLOC + 1) (4 * table.length))

/-- Interpret finite native coordinates as singleton boxes for the final stage. -/
def guardedFinish (vertices : Array (Point Float)) (table : Chazelle.Final.TrapTable) :
    Option (List Triangle) := do
  let boxes ← vertices.toList.mapM Box.point
  guardedFinishBoxes boxes.toArray table

private structure Related (value : Float → ℝ) (c : Ram.State Interval) (ref : Ram.State ℝ) : Prop where
  pc : c.pc = ref.pc
  nreg : c.nreg = ref.nreg
  nmem : c.nmem = ref.nmem
  output : c.outputRev = ref.outputRev
  rreg : ∀ i, (Ram.read c.rreg i).Encloses value (Ram.read ref.rreg i)
  rmem : ∀ i, (Ram.read c.rmem i).Encloses value (Ram.read ref.rmem i)

private theorem write_encloses {value : Float → ℝ} {cs : Array Interval} {es : Array ℝ}
    (same : ∀ i, (Ram.read cs i).Encloses value (Ram.read es i)) {x : Interval} {y : ℝ}
    (good : x.Encloses value y) (i j : Nat) :
    (Ram.read (Ram.write cs i x) j).Encloses value (Ram.read (Ram.write es i y) j) := by
  rw [Ram.read_write, Ram.read_write]
  unfold Chazelle.upd
  split_ifs <;> first | exact good | exact same j

private theorem realConstant_sound {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    (one : value 1 = 1) (negOne : value (-1) = -1) {z : Int} {f : Float}
    (ran : realConstant z = some f) : value f = (z : ℝ) := by
  unfold realConstant at ran
  split_ifs at ran with z0 z1 zm <;> try contradiction
  · cases ran
    simp [z0, ieee.zero]
  · cases ran
    simp [z1, one]
  · cases ran
    simp [zm, negOne]

private theorem read_vertex_encloses {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    (vertices : Array Box) (p : Polygon ℝ) (size : vertices.size = p.vertices.size)
    (encl : ∀ i (hi : i < vertices.size),
      Box.Encloses value vertices[i] (p.vertices[i]'(size ▸ hi))) (i : Nat) :
    Box.Encloses value (vertices[i]?.getD ⟨0, 0⟩) (Ram.getVertex p i) := by
  unfold Ram.getVertex
  by_cases hi : i < vertices.size
  · simpa [hi, size ▸ hi] using encl i hi
  · have hp : ¬ i < p.vertices.size := size ▸ hi
    simpa [hi, hp, Box.Encloses] using And.intro (Interval.zero_sound ieee) (Interval.zero_sound ieee)

private theorem step_refines {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    (one : value 1 = 1) (negOne : value (-1) = -1)
    (vertices : Array Box) (p : Polygon ℝ) (size : vertices.size = p.vertices.size)
    (encl : ∀ i (hi : i < vertices.size),
      Box.Encloses value vertices[i] (p.vertices[i]'(size ▸ hi)))
    {c c' : Ram.State Interval} {ref : Ram.State ℝ} (rel : Related value c ref) (ins : Instr)
    (ran : step vertices c ins = some c') :
    ∃ ref', Ram.step p ref ins = some ref' ∧ Related value c' ref' := by
  have reads := read_vertex_encloses ieee vertices p size encl
  have memories i := rel.rmem i
  have registers i := rel.rreg i
  have pc := congrArg (· + 1) rel.pc
  have reg (i : Nat) {x : Interval} {y : ℝ} (ok : x.Encloses value y) :
      Related value { c with pc := c.pc + 1, rreg := Ram.write c.rreg i x }
        { ref with pc := ref.pc + 1, rreg := Ram.write ref.rreg i y } :=
    ⟨pc, rel.nreg, rel.nmem, rel.output, write_encloses rel.rreg ok i, rel.rmem⟩
  cases ins <;> simp only [step, Ram.step, Ram.stepWith, Option.map_eq_some_iff] at ran ⊢
  case halt | divR => contradiction
  case addR =>
    obtain ⟨h, prog, rfl⟩ := ran
    exact ⟨_, rfl, reg _ (Interval.add_sound ieee (registers _) (registers _) prog)⟩
  case subR =>
    obtain ⟨h, prog, rfl⟩ := ran
    exact ⟨_, rfl, reg _ (Interval.sub_sound ieee (registers _) (registers _) prog)⟩
  case mulR =>
    obtain ⟨h, prog, rfl⟩ := ran
    exact ⟨_, rfl, reg _ (Interval.mul_sound ieee (registers _) (registers _) prog)⟩
  case readX i a =>
    cases ran
    refine ⟨_, rfl, reg _ ?_⟩
    rw [← rel.nreg]
    exact (reads _).1
  case readY i a =>
    cases ran
    refine ⟨_, rfl, reg _ ?_⟩
    rw [← rel.nreg]
    exact (reads _).2
  case copyR =>
    cases ran
    exact ⟨_, rfl, reg _ (registers _)⟩
  case loadR i a =>
    cases ran
    refine ⟨_, rfl, ?_⟩
    convert reg i (memories (Ram.read c.nreg a)) using 2
    rw [rel.nreg]
  case storeR a i =>
    cases ran
    refine ⟨_, rfl, ⟨pc, rel.nreg, rel.nmem, rel.output, rel.rreg, ?_⟩⟩
    rw [← rel.nreg]
    exact write_encloses rel.rmem (registers i) _
  case constR i z =>
    obtain ⟨h, prog, rfl⟩ := ran
    obtain ⟨f, hf, hh⟩ := Option.bind_eq_some_iff.mp prog
    have good := Interval.point_sound (value := value) hh
    rw [realConstant_sound ieee one negOne hf] at good
    exact ⟨_, rfl, reg _ good⟩
  case brLtR a b l =>
    obtain ⟨lt, prog, rfl⟩ := ran
    have agreed := Interval.less_sound ieee (registers _) (registers _) prog
    exact ⟨_, rfl, ⟨by simp [agreed, rel.pc], rel.nreg, rel.nmem, rel.output, rel.rreg, rel.rmem⟩⟩
  all_goals
    cases ran
    exact ⟨_, rfl, ⟨by simp [rel.pc, rel.nreg], by simp [rel.nreg, rel.nmem, size],
      by simp [rel.nreg, rel.nmem], by simp [rel.nreg, rel.output], rel.rreg, rel.rmem⟩⟩

private theorem run_refines {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    (one : value 1 = 1) (negOne : value (-1) = -1)
    (vertices : Array Box) (p : Polygon ℝ) (size : vertices.size = p.vertices.size)
    (encl : ∀ i (hi : i < vertices.size),
      Box.Encloses value vertices[i] (p.vertices[i]'(size ▸ hi)))
    (program : Array Instr) (fuel : Nat) {c : Ram.State Interval} {ref : Ram.State ℝ}
    (rel : Related value c ref) {ts : List Triangle} (ran : run program vertices fuel c = some ts) :
    Ram.run program p fuel ref = some ts := by
  induction fuel generalizing c ref with
  | zero =>
    unfold run at ran
    unfold Ram.run
    rw [← rel.pc]
    cases atPc : program[c.pc]? with
    | none => simp [atPc] at ran
    | some ins => cases ins <;> simp_all [rel.output]
  | succ fuel ih =>
    unfold run at ran
    unfold Ram.run
    rw [← rel.pc]
    cases atPc : program[c.pc]? with
    | none => simp [atPc] at ran
    | some ins =>
      cases ins with
      | halt => simpa [atPc, rel.output] using ran
      | _ =>
        simp only [atPc] at ran ⊢
        obtain ⟨next, went, rest⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨nextRef, wentRef, related⟩ := step_refines ieee one negOne vertices p size encl rel _ went
        simp only [wentRef, Option.bind_some]
        exact ih related rest

/-- A completed fixed-width final-stage run emits the identical triangles
as the exact final-stage interpreter on the same input and table. -/
theorem guardedFinishBoxes_refines {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    (one : value 1 = 1) (negOne : value (-1) = -1)
    (vertices : Array Box) (p : Polygon ℝ) (size : vertices.size = p.vertices.size)
    (encl : ∀ i (hi : i < vertices.size),
      Box.Encloses value vertices[i] (p.vertices[i]'(size ▸ hi)))
    (table : Chazelle.Final.TrapTable) {ts : List Triangle}
    (ran : guardedFinishBoxes vertices table = some ts) :
    Barish.runFinal p table = some ts := by
  unfold guardedFinishBoxes at ran
  rw [size] at ran
  unfold Barish.runFinal Barish.runTableWith
  apply run_refines ieee one negOne vertices p size encl _ _ _ ran
  exact ⟨rfl, rfl, rfl, rfl, fun _ => Interval.zero_sound ieee, fun _ => Interval.zero_sound ieee⟩

private theorem triangulates_of_runFinal (p : Polygon ℝ) (simple : p.Simple)
    {table : Chazelle.Final.TrapTable} (valid : Chazelle.Final.IsTrapTable (Barish.polygon p) table)
    {ts : List Triangle} (exactRun : Barish.runFinal p table = some ts) :
    (Barish.polygon p).Triangulates ts := by
  obtain ⟨result, steps, exec, enough, validTriangles⟩ := Barish.finalTable_correct p simple valid
  have expected := Barish.runTableWith_correct p Chazelle.Final.finalStmt table exec enough
  rw [Barish.runFinal, expected] at exactRun
  rwa [← Option.some.inj exactRun]

theorem guardedFinishBoxes_correct {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    (one : value 1 = 1) (negOne : value (-1) = -1)
    (vertices : Array Box) (p : Polygon ℝ) (simple : p.Simple) (size : vertices.size = p.vertices.size)
    (encl : ∀ i (hi : i < vertices.size),
      Box.Encloses value vertices[i] (p.vertices[i]'(size ▸ hi)))
    (table : Chazelle.Final.TrapTable) (valid : Chazelle.Final.IsTrapTable (Barish.polygon p) table)
    {ts : List Triangle} (ran : guardedFinishBoxes vertices table = some ts) :
    (Barish.polygon p).Triangulates ts :=
  triangulates_of_runFinal p simple valid
    (guardedFinishBoxes_refines ieee one negOne vertices p size encl table ran)

theorem guardedFinishBoxes_native_correct (vertices : Array Box)
    (p : Polygon ℝ) (simple : p.Simple) (size : vertices.size = p.vertices.size)
    (encl : ∀ i (hi : i < vertices.size),
      Box.Encloses Interval.modelValue vertices[i] (p.vertices[i]'(size ▸ hi)))
    (table : Chazelle.Final.TrapTable) (valid : Chazelle.Final.IsTrapTable (Barish.polygon p) table)
    {ts : List Triangle} (ran : guardedFinishBoxes vertices table = some ts) :
    (Barish.polygon p).Triangulates ts :=
  guardedFinishBoxes_correct Interval.nativeContract Interval.modelValue_one
    Interval.modelValue_neg_one vertices p simple size encl table valid ran

private theorem pointBoxes_enclose {value : Float → ℝ} (xs : List (Point Float)) (boxes : List Box)
    (ran : xs.mapM Box.point = some boxes) :
    List.Forall₂ (fun p box => Box.Encloses value box (Box.coords value p)) xs boxes := by
  induction xs generalizing boxes with
  | nil => cases ran; exact .nil
  | cons x xs ih =>
    simp only [List.mapM_cons] at ran
    obtain ⟨box, hx, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨tail, ht, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact .cons (Box.point_sound hx) (ih _ ht)

theorem guardedFinish_refines {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    (one : value 1 = 1) (negOne : value (-1) = -1)
    (vertices : Array (Point Float)) (p : Polygon ℝ)
    (coords : vertices.map (Box.coords value) = p.vertices)
    (table : Chazelle.Final.TrapTable) {ts : List Triangle}
    (ran : guardedFinish vertices table = some ts) :
    Barish.runFinal p table = some ts := by
  obtain ⟨boxes, read, finished⟩ := Option.bind_eq_some_iff.mp ran
  have good := pointBoxes_enclose (value := value) _ _ read
  have size : boxes.toArray.size = vertices.size := by simpa using good.length_eq.symm
  refine guardedFinishBoxes_refines ieee one negOne boxes.toArray p (by simp [← coords, size]) ?_ table finished
  intro i hi
  have hv : i < vertices.size := size ▸ hi
  simpa [← coords] using good.get (i := i) (by simpa using hv) (by simpa using hi)

theorem guardedFinish_correct {value : Float → ℝ} (ieee : Interval.RoundingContract value)
    (one : value 1 = 1) (negOne : value (-1) = -1)
    (vertices : Array (Point Float)) (p : Polygon ℝ) (simple : p.Simple)
    (coords : vertices.map (Box.coords value) = p.vertices)
    (table : Chazelle.Final.TrapTable) (valid : Chazelle.Final.IsTrapTable (Barish.polygon p) table)
    {ts : List Triangle} (ran : guardedFinish vertices table = some ts) :
    (Barish.polygon p).Triangulates ts :=
  triangulates_of_runFinal p simple valid
    (guardedFinish_refines ieee one negOne vertices p coords table ran)

theorem guardedFinish_native_correct (vertices : Array (Point Float))
    (p : Polygon ℝ) (simple : p.Simple)
    (coords : vertices.map (Box.coords Interval.modelValue) = p.vertices)
    (table : Chazelle.Final.TrapTable) (valid : Chazelle.Final.IsTrapTable (Barish.polygon p) table)
    {ts : List Triangle} (ran : guardedFinish vertices table = some ts) :
    (Barish.polygon p).Triangulates ts :=
  guardedFinish_correct Interval.nativeContract Interval.modelValue_one
    Interval.modelValue_neg_one vertices p simple coords table valid ran

-- Table for the triangle (0,0), (2,1), (0,3).
#guard guardedFinish #[⟨0, 0⟩, ⟨2, 1⟩, ⟨0, 3⟩] [⟨2, 0, 1, 0⟩, ⟨2, 1, 2, 1⟩] ==
  some [(0, 1, 2)]

-- The middle height ranges over a finite interval disjoint from the other two heights.
#guard guardedFinishBoxes #[⟨0, 0⟩, ⟨⟨2, 2, by decide, by decide⟩, ⟨1, 1.125, by decide, by decide⟩⟩,
    ⟨0, ⟨3, 3, by decide, by decide⟩⟩] [⟨2, 0, 1, 0⟩, ⟨2, 1, 2, 1⟩] == some [(0, 1, 2)]

end Seidel.IEEE.Binary64
