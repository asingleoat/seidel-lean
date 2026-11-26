import Seidel.PhaseExecution
import Seidel.RationalHeightGap
import Seidel.ShearTransport

namespace Seidel.Barish

open Chazelle.Polygon (Triangle)

/-- The unsheared input interpreted as a closed polygon in the real plane. -/
noncomputable def originalPolygon (P : PolygonInput ℝ) : Chazelle.Polygon :=
  ⟨List.ofFn fun i : P.Index => point (P.vertex i)⟩

@[simp] theorem originalPolygon_n (P : PolygonInput ℝ) :
    (originalPolygon P).n = P.vertices.size := by simp [originalPolygon, Chazelle.Polygon.n]

theorem polygon_sweepPolygon (P : PolygonInput ℝ) {gap : ℝ} (valid : P.HeightGap gap) :
    polygon (P.sweepPolygon valid) = shearPolygon (P.coefficient gap) (originalPolygon P) := by
  apply congrArg Chazelle.Polygon.mk
  apply List.ext_getElem
  · simp [originalPolygon]
  · intro i h₁ h₂
    simp [originalPolygon, Chazelle.Core.shearPt, PolygonInput.tilt, point]

theorem sweepPolygon_simple (P : PolygonInput ℝ) {gap : ℝ} (valid : P.HeightGap gap)
    (simple : (originalPolygon P).Simple) : (P.sweepPolygon valid).Simple := by
  apply simple_of_polygon
  rw [polygon_sweepPolygon]
  exact (shearPolygon_simple_iff _ _).mpr simple

theorem sweepPolygon_triangulates_iff (P : PolygonInput ℝ) {gap : ℝ} (valid : P.HeightGap gap)
    (ts : List Triangle) :
    (polygon (P.sweepPolygon valid)).Triangulates ts ↔ (originalPolygon P).Triangulates ts := by
  rw [polygon_sweepPolygon, shearPolygon_triangulates_iff]

section Driver

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {M : Type → Type} [Monad M]

/-- Run Seidel on a boundary allowing repeated heights. A certified
positive gap permits linear preprocessing before the randomized phases. -/
def triangulateWithHeightGap (P : PolygonInput K) {gap : K} (valid : P.HeightGap gap)
    (draw : (n : Nat) → M (Fin (n + 2))) : M (Option (List Triangle)) :=
  triangulateSeidel (P.sweepPolygon valid) draw

/-- Exact field implementation for repeated heights. Sorting a copy of
the heights provides a safe concrete shear for all simple inputs. -/
def triangulateLex (P : PolygonInput K) (draw : (n : Nat) → M (Fin (n + 2))) :
    M (Option (List Triangle)) :=
  triangulateSeidel P.lexSweep draw

/-- The rational input path computes a safe gap in linear time from
the input denominators. Execute it over the rationals or interpret
the same rational input in another exact ordered field. -/
def triangulateRationalLex (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : PolygonInput ℚ) (draw : (n : Nat) → M (Fin (n + 2))) :
    M (Option (List Triangle)) :=
  triangulateSeidel (P.rationalLexSweep (K := K)) draw

end Driver

/-- The triangles refer to the coordinates before shearing. -/
theorem triangulateWithHeightGap_correct (P : PolygonInput ℝ) {gap : ℝ} (valid : P.HeightGap gap)
    (simple : (originalPolygon P).Simple) {result : Option (List Triangle)}
    (mem : result ∈ triangulateWithHeightGap P valid (fun k => List.finRange (k + 2))) :
    ∃ ts, result = some ts ∧ (originalPolygon P).Triangulates ts := by
  obtain ⟨ts, output, geometry⟩ := triangulateSeidel_correct (P.sweepPolygon valid)
    (sweepPolygon_simple P valid simple) mem
  exact ⟨ts, output, (sweepPolygon_triangulates_iff P valid ts).mp geometry⟩

theorem triangulateLex_correct (P : PolygonInput ℝ)
    (simple : (originalPolygon P).Simple) {result : Option (List Triangle)}
    (mem : result ∈ triangulateLex P (fun k => List.finRange (k + 2))) :
    ∃ ts, result = some ts ∧ (originalPolygon P).Triangulates ts :=
  triangulateWithHeightGap_correct P P.sortedHeightGap_valid simple mem

theorem triangulateRationalLex_correct (P : PolygonInput ℚ)
    (simple : (originalPolygon P.ofRational).Simple) {result : Option (List Triangle)}
    (mem : result ∈ triangulateRationalLex ℝ P (fun k => List.finRange (k + 2))) :
    ∃ ts, result = some ts ∧ (originalPolygon P.ofRational).Triangulates ts :=
  triangulateWithHeightGap_correct P.ofRational P.ofRational_heightGap simple mem

/-- Add the charge for the denominator and coordinate-bound scans, field
embedding, and shear. The rational input model allows reading a normalized
denominator and a cast into the sweep field as primitive operations. -/
def triangulateRationalLexMetered (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Type → Type} [Monad M] (P : PolygonInput ℚ) (draw : (n : Nat) → M (Fin (n + 2))) :
    M (Option (List Triangle × Nat × Nat)) :=
  let allowance := 64 * (P.vertices.size + 1)
  (Option.map fun (ts, time, space) => (ts, time + allowance, space + allowance)) <$>
    triangulateSeidelMetered (P.rationalLexSweep (K := K)) draw

theorem triangulateRationalLexMetered_outputs (P : PolygonInput ℚ)
    (simple : (originalPolygon (P.ofRational (K := ℝ))).Simple) :
    (triangulateRationalLexMetered ℝ P (fun k => List.finRange (k + 2))).map (Option.map Prod.fst) =
      triangulateRationalLex ℝ P (fun k => List.finRange (k + 2)) := by
  let Q := P.rationalLexSweep (K := ℝ)
  let outcomes := triangulateSeidelMetered Q (fun k => List.finRange (k + 2))
  let allowance := 64 * (P.vertices.size + 1)
  let add := fun out : Option (List Triangle × Nat × Nat) =>
    out.map (fun (ts, time, space) => (ts, time + allowance, space + allowance))
  change (outcomes.map add).map (Option.map Prod.fst) = _
  have erases : (outcomes.map add).map (Option.map Prod.fst) = outcomes.map (Option.map Prod.fst) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro out _
    rcases out with _ | ⟨_, _, _⟩ <;> rfl
  rw [erases]
  exact triangulateSeidelMetered_outputs Q (sweepPolygon_simple P.ofRational P.ofRational_heightGap simple)

private theorem sum_add_charge {A : Type} (outcomes : List (Option A))
    (succeeds : ∀ out ∈ outcomes, out.isSome) (bill : A → Nat) (add : Nat) :
    (outcomes.map (fun out => (out.map (fun r => bill r + add)).getD 0)).sum =
      (outcomes.map (fun out => (out.map bill).getD 0)).sum + add * outcomes.length := by
  induction outcomes with
  | nil => simp
  | cons out rest ih =>
    have found := succeeds out (by simp)
    have tail : ∀ q ∈ rest, Option.isSome q := fun q mem => succeeds q (List.mem_cons_of_mem _ mem)
    cases out with
    | none => simp at found
    | some item =>
      simp only [List.map_cons, List.sum_cons, Option.map_some, Option.getD_some, List.length_cons,
        Nat.mul_succ, ih tail]
      omega

/-- The full rational input path preserves Seidel's expected time and peak
space bounds including the linear preprocessing reservation. -/
theorem triangulateRationalLexMetered_expectations_le (P : PolygonInput ℚ)
    (simple : (originalPolygon (P.ofRational (K := ℝ))).Simple) :
    let outcomes := triangulateRationalLexMetered ℝ P (fun k => List.finRange (k + 2))
    let n := P.vertices.size
    let allowance := 64 * (n + 1)
    (((outcomes.map (fun out => (out.map (fun x => x.2.1)).getD 0)).sum : Nat) : ℚ) / n.factorial ≤
      29154 * (n + 1 : Nat) * (logStar2 n + 1 : Nat) + allowance ∧
    (((outcomes.map (fun out => (out.map (fun x => x.2.2)).getD 0)).sum : Nat) : ℚ) / n.factorial ≤
      2048 * (1 + 14 * (n : ℚ)) + 768 * ((n : ℚ) + 1) + allowance := by
  let Q := P.rationalLexSweep (K := ℝ)
  let outcomes := triangulateSeidelMetered Q (fun k => List.finRange (k + 2))
  let allowance := 64 * (P.vertices.size + 1)
  let add := fun out : Option (List Triangle × Nat × Nat) =>
    out.map (fun (ts, time, space) => (ts, time + allowance, space + allowance))
  have size : Q.vertices.size = P.vertices.size := by simp [Q, PolygonInput.rationalLexSweep]
  have admissible : Q.Simple := sweepPolygon_simple P.ofRational P.ofRational_heightGap simple
  have succeeds : ∀ out ∈ outcomes, (out : Option (List Triangle × Nat × Nat)).isSome := by
    intro out mem
    obtain ⟨triangles, time, space, rfl, _⟩ := triangulateSeidelMetered_correct Q admissible mem
    rfl
  have count : outcomes.length = P.vertices.size.factorial := by
    change ((Q.drawEdgeOrder (fun k => List.finRange (k + 2))).map (triangulateMeteredOrder Q)).length = _
    rw [List.length_map, Q.drawEdgeOrder_uniform.length_eq, List.length_permutations, List.length_finRange, size]
  have paid (bill : List Triangle × Nat × Nat → Nat) :
      (((outcomes.map (fun out => (out.map (fun r => bill r + allowance)).getD 0)).sum : Nat) : ℚ) /
        P.vertices.size.factorial =
      (((outcomes.map (fun out => (out.map bill).getD 0)).sum : Nat) : ℚ) / P.vertices.size.factorial + allowance := by
    have nonzero : (P.vertices.size.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [sum_add_charge outcomes succeeds, count, Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ nonzero]
  have project (bill : List Triangle × Nat × Nat → Nat)
      (increment : ∀ ts time space, bill (ts, time + allowance, space + allowance) = bill (ts, time, space) + allowance) :
      ((outcomes.map add).map (fun q => (q.map bill).getD 0)) =
        outcomes.map (fun q => (q.map (fun r => bill r + allowance)).getD 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro out _
    rcases out with _ | ⟨ts, time, space⟩
    · rfl
    · exact increment ts time space
  have limits := triangulateSeidelMetered_expectations_le Q admissible
  dsimp only at limits
  rw [size] at limits
  constructor
  · change ((((outcomes.map add).map (fun out => (out.map (fun r => r.2.1)).getD 0)).sum : Nat) : ℚ) /
      P.vertices.size.factorial ≤ _
    rw [project (fun r => r.2.1) (by intros; rfl), paid (fun r => r.2.1)]
    exact add_le_add limits.1 le_rfl
  · change ((((outcomes.map add).map (fun out => (out.map (fun r => r.2.2)).getD 0)).sum : Nat) : ℚ) /
      P.vertices.size.factorial ≤ _
    rw [project (fun r => r.2.2) (by intros; rfl), paid (fun r => r.2.2)]
    exact add_le_add limits.2 le_rfl

end Seidel.Barish
