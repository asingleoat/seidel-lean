import Seidel.DivisionFree.Driver
import Seidel.DivisionFree.Input

namespace Seidel.IEEE.Binary64

open Chazelle.Polygon (Triangle)

def prepareInputExact := DivisionFree.prepareInput

theorem prepareInputExact_eq_some_iff (vertices : Array RawPoint) (P : DivisionFree.Input) :
    prepareInputExact vertices = some P ↔
      List.Forall₂ (fun b p => decodePoint b = some p) vertices.toList P.vertices.toList :=
  DivisionFree.prepareInput_eq_some_iff vertices P

section Executable

variable {M : Type → Type} [Monad M]

/-- Run phased triangulation on finite binary64 vertices already decoded
to grid coordinates. All sweep and final-stage operations are division-free. -/
def triangulatePreparedExact (P : DivisionFree.Input) (draw : (k : Nat) → M (Fin (k + 2))) :
    M (Option (List Triangle)) :=
  DivisionFree.triangulateSeidel P.sweep draw

/-- Decode binary64 words and return triangles by original vertex index. -/
def triangulateExact (vertices : Array RawPoint) (draw : (k : Nat) → M (Fin (k + 2))) :
    M (Option (List Triangle)) :=
  match prepareInputExact vertices with
  | some P => triangulatePreparedExact P draw
  | none => pure none

/-- The exact dyadic implementation remains available as a reference. -/
def triangulateNativeExact (vertices : Array (Point Float)) (draw : (k : Nat) → M (Fin (k + 2))) :
    M (Option (List Triangle)) :=
  triangulateExact (vertices.map floatBits) draw

end Executable

/-- Every permutation of the input edge IDs yields a conforming triangulation
of the original finite binary64 coordinates. -/
theorem triangulatePreparedExact_order_correct (P : DivisionFree.Input) (simple : P.original.Simple)
    (phases : List Nat) {order : List P.sweep.Index}
    (perm : order.Perm (List.finRange P.sweep.vertices.size)) (total : phases.sum = order.length) :
    ∃ ts, DivisionFree.triangulatePhased P.sweep phases order = some ts ∧ P.original.Triangulates ts := by
  obtain ⟨ts, ran, geometry⟩ :=
    DivisionFree.triangulatePhased_correct DivisionFree.scalarEmbedding P.sweep
      (P.sweep_simple simple) phases perm total
  rw [P.interpretedSweep, Barish.shearPolygon_triangulates_iff] at geometry
  exact ⟨ts, ran, geometry⟩

/-- Every bounded-draw outcome triangulates the original input values,
including when multiple vertices have the same height. -/
theorem triangulatePreparedExact_correct (P : DivisionFree.Input) (simple : P.original.Simple)
    {result : Option (List Triangle)}
    (mem : result ∈ triangulatePreparedExact P (fun k => List.finRange (k + 2))) :
    ∃ ts, result = some ts ∧ P.original.Triangulates ts := by
  obtain ⟨ts, ran, geometry⟩ :=
    DivisionFree.triangulateSeidel_correct DivisionFree.scalarEmbedding P.sweep (P.sweep_simple simple) mem
  rw [P.interpretedSweep, Barish.shearPolygon_triangulates_iff] at geometry
  exact ⟨ts, ran, geometry⟩

/-- The decoder consumes exactly the provided words in boundary order.
If they describe a simple polygon, every draw outcome triangulates it. -/
theorem triangulateExact_correct (vertices : Array RawPoint) {P : DivisionFree.Input}
    (decoded : List.Forall₂ (fun b p => decodePoint b = some p) vertices.toList P.vertices.toList)
    (simple : P.original.Simple) {result : Option (List Triangle)}
    (mem : result ∈ triangulateExact vertices (fun k => List.finRange (k + 2))) :
    ∃ ts, result = some ts ∧ P.original.Triangulates ts := by
  have prepared := (prepareInputExact_eq_some_iff vertices P).mpr decoded
  rw [triangulateExact, prepared] at mem
  exact triangulatePreparedExact_correct P simple mem

theorem triangulateNativeExact_correct (vertices : Array (Point Float)) {P : DivisionFree.Input}
    (decoded : List.Forall₂ (fun b p => decodePoint b = some p)
      (vertices.map floatBits).toList P.vertices.toList)
    (simple : P.original.Simple) {result : Option (List Triangle)}
    (mem : result ∈ triangulateNativeExact vertices (fun k => List.finRange (k + 2))) :
    ∃ ts, result = some ts ∧ P.original.Triangulates ts :=
  triangulateExact_correct (vertices.map floatBits) decoded simple mem

end Seidel.IEEE.Binary64
