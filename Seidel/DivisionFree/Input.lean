import Seidel.DivisionFree.Embedding
import Seidel.DivisionFree.Radix
import Seidel.DivisionFree.Scalar
import Seidel.IEEE.GuardedInput
import Seidel.HeightPerturbation
import Seidel.ShearTransport
import Seidel.BarishBridge

namespace Seidel.DivisionFree

open IEEE.Binary64 (RawPoint decodePoint decodeUnits decodeUnits_bound pointKey pointKey_eq pointValue
  distinctWords distinctWords_sound)

/-- Finite binary64 coordinates in units of the smallest positive subnormal. -/
def GridBound (p : Point Int) : Prop := p.x.natAbs < 2 ^ 2098 ∧ p.y.natAbs < 2 ^ 2098

/-- A decoded boundary in input order, before choosing sweep coordinates. -/
structure Input extends PolygonInput Int where
  bounded : ∀ i : Fin vertices.size, GridBound vertices[i]

private theorem decodePoint_bound {b : RawPoint} {p : Point Int} (h : decodePoint b = some p) :
    GridBound p := by
  cases hx : decodeUnits b.x <;> cases hy : decodeUnits b.y <;> simp [decodePoint, hx, hy] at h
  subst p
  exact ⟨decodeUnits_bound hx, decodeUnits_bound hy⟩

private theorem mapM_decode_iff (xs : List RawPoint) (ps : List (Point Int)) :
    xs.mapM decodePoint = some ps ↔ List.Forall₂ (fun b p => decodePoint b = some p) xs ps := by
  induction xs generalizing ps with
  | nil => cases ps <;> simp
  | cons x rest ih =>
    cases decoded : decodePoint x with
    | none => cases ps <;> simp [List.mapM_cons, decoded, Option.bind]
    | some p =>
      cases ps with
      | nil =>
        cases tail : rest.mapM decodePoint <;> simp [List.mapM_cons, decoded, tail, Option.bind]
      | cons q tail =>
        simp only [List.mapM_cons, decoded, bind, Option.bind, List.forall₂_cons, Option.some.injEq]
        rw [← ih tail]
        cases rest.mapM decodePoint <;> simp

private theorem decoded_bounds {xs : List RawPoint} {ps : List (Point Int)}
    (h : List.Forall₂ (fun b p => decodePoint b = some p) xs ps) :
    ∀ p ∈ ps, GridBound p := by
  induction h with
  | nil => simp
  | cons h t ih => simpa only [List.forall_mem_cons] using And.intro (decodePoint_bound h) ih

private def distinctVertices (xs : List RawPoint) : Bool := distinctWords xs.toArray

private theorem distinctVertices_iff {xs : List RawPoint} {ps : List (Point Int)}
    (decoded : List.Forall₂ (fun b p => decodePoint b = some p) xs ps) :
    distinctVertices xs = true ↔ Function.Injective (fun i : Fin ps.toArray.size => ps.toArray[i]) := by
  let R (k : Nat) (p : Point Int) := ∃ b : RawPoint, pointKey b = k ∧ decodePoint b = some p
  have unique : Relator.BiUnique R := by
    constructor
    · rintro _ _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
      exact (pointKey_eq ha hb).mpr rfl
    · rintro _ _ _ ⟨a, rfl, ha⟩ ⟨b, eq, hb⟩
      exact (pointKey_eq ha hb).mp eq.symm
  have keys : List.Forall₂ R (xs.map pointKey) ps :=
    List.forall₂_map_left_iff.mpr (decoded.imp fun b _ h => ⟨b, rfl, h⟩)
  have same : (xs.map pointKey).Nodup ↔ ps.Nodup := List.rel_nodup unique keys
  let index : Fin ps.toArray.size ≃ Fin ps.length := finCongr (by simp)
  have reads : (fun i : Fin ps.toArray.size => ps.toArray[i]) =
      (fun i : Fin ps.length => ps[i.val]) ∘ index := by
    funext i
    simp [index]
  rw [distinctVertices, distinctWords_sound, List.toList_toArray, same, List.nodup_iff_injective_getElem,
    reads, index.injective_comp]

/-- The radix part of the input check classifies each 128-bit key at most 128 times. -/
theorem inputKeyClassifications_le (vertices : Array RawPoint) :
    radixClassifications 128 (vertices.toList.map pointKey) ≤ 128 * vertices.size := by
  simpa using radixClassifications_le 128 (vertices.toList.map pointKey)

/-- Read finite bit patterns and reject duplicate geometric positions, including signed-zero aliases. -/
def prepareInput (vertices : Array RawPoint) : Option Input :=
  let words := vertices.toList
  match read : words.mapM decodePoint with
  | none => none
  | some ps =>
    let coordinates := ps.toArray
    if enough : 3 ≤ coordinates.size then
      if distinct : distinctVertices words = true then
        some ⟨⟨coordinates, enough, (distinctVertices_iff ((mapM_decode_iff _ _).mp read)).mp distinct⟩, fun i =>
          decoded_bounds ((mapM_decode_iff _ _).mp read) _ (by
            change ps.toArray[i.val] ∈ ps
            simpa only [coordinates, List.toList_toArray] using Array.getElem_mem_toList (xs := coordinates) i.isLt)⟩
      else none
    else none

/-- All and only the specified finite coordinates, in order, pass the promised input checks. -/
theorem prepareInput_eq_some_iff (vertices : Array RawPoint) (P : Input) :
    prepareInput vertices = some P ↔
      List.Forall₂ (fun b p => decodePoint b = some p) vertices.toList P.vertices.toList := by
  rw [← mapM_decode_iff]
  unfold prepareInput
  dsimp only
  split
  · simp_all
  · rename_i ps read
    conv_rhs => rw [read, Option.some.injEq]
    split
    · rename_i enough
      split
      · rename_i distinct
        rw [Option.some.injEq]
        constructor
        · intro h
          simpa only [List.toList_toArray] using
            congrArg (fun Q : Input => Q.vertices.toList) h
        · intro h
          subst ps
          cases P with
          | mk base bounds =>
            cases base
            simp
      · rename_i repeats
        constructor
        · rintro ⟨⟩
        · intro h
          subst ps
          exact (repeats ((distinctVertices_iff ((mapM_decode_iff _ _).mp read)).mpr
            (by simpa using P.distinct))).elim
    · rename_i tooShort
      constructor
      · rintro ⟨⟩
      · intro h
        subst ps
        exact (tooShort (by simpa using P.atLeastThree)).elim

noncomputable def scalarEmbedding : Embedding Scalar ℝ :=
  ⟨Scalar.toRealHom, Scalar.toRealHom_strict⟩

namespace Input

private def scaled (u : Int) (precision : Nat) : Scalar :=
  Scalar.ofDyadic (Dyadic.ofIntWithPrec u precision)

/-- The integer numerator of a sheared height, with common dyadic precision 3174. -/
def heightKey (p : Point Int) : Int := p.y * 2 ^ 2100 + p.x

def sweepPoint (p : Point Int) : Point Scalar :=
  ⟨scaled p.x 1074, scaled (heightKey p) 3174⟩

private theorem scaled_real (u : Int) (p : Nat) :
    scalarEmbedding (scaled u p) = (u : ℝ) * 2 ^ (-(p : ℤ)) := by
  change ((Dyadic.ofIntWithPrec u p).toRat : ℝ) = _
  rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  push_cast
  rfl

private theorem scaled_lt_iff (u v : Int) (p : Nat) : scaled u p < scaled v p ↔ u < v := by
  rw [← scalar_lt scalarEmbedding, scaled_real, scaled_real,
    mul_lt_mul_iff_left₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _), Int.cast_lt]

set_option exponentiation.threshold 5000 in
private theorem heightKey_lt_of_y_lt {p q : Point Int} (hp : GridBound p) (hq : GridBound q)
    (h : p.y < q.y) : heightKey p < heightKey q := by
  have upper : p.x < (2 : Int) ^ 2098 := by
    have hx := hp.1
    have : p.x ≤ (p.x.natAbs : Int) := Int.le_natAbs
    omega
  have lower : -((2 : Int) ^ 2098) < q.x := by
    have hx := hq.1
    have : -q.x ≤ ((-q.x).natAbs : Int) := Int.le_natAbs
    rw [Int.natAbs_neg] at this
    omega
  have enough : 2 * (2 : Int) ^ 2098 ≤ 2 ^ 2100 := by decide
  have gap := Int.mul_le_mul_of_nonneg_right (show p.y + 1 ≤ q.y by omega)
    (show (0 : Int) ≤ 2 ^ 2100 by decide)
  rw [add_mul, one_mul] at gap
  unfold heightKey
  omega

/-- Comparing machine heights is exactly lexicographic comparison of the decoded coordinates. -/
theorem sweepPoint_lt_iff {p q : Point Int} (hp : GridBound p) (hq : GridBound q) :
    (sweepPoint p).y < (sweepPoint q).y ↔ p.y < q.y ∨ (p.y = q.y ∧ p.x < q.x) := by
  change scaled _ _ < scaled _ _ ↔ _
  rw [scaled_lt_iff]
  rcases lt_trichotomy p.y q.y with lo | eq | hi
  · exact iff_of_true (heightKey_lt_of_y_lt hp hq lo) (.inl lo)
  · simp only [heightKey, eq, lt_self_iff_false, false_or, true_and, add_lt_add_iff_left]
  · exact iff_of_false (not_lt_of_gt (heightKey_lt_of_y_lt hq hp hi)) (by omega)

private theorem sweepPoint_heights (P : Input) :
    Function.Injective fun i : Fin P.vertices.size => (sweepPoint P.vertices[i]).y := by
  intro i j eq
  have ij := mt (sweepPoint_lt_iff (P.bounded i) (P.bounded j)).mpr (not_lt_of_ge eq.ge)
  have ji := mt (sweepPoint_lt_iff (P.bounded j) (P.bounded i)).mpr (not_lt_of_ge eq.le)
  have y : P.vertices[i].y = P.vertices[j].y :=
    le_antisymm (le_of_not_gt fun h => ji (.inl h)) (le_of_not_gt fun h => ij (.inl h))
  have x : P.vertices[i].x = P.vertices[j].x :=
    le_antisymm (le_of_not_gt fun h => ji (.inr ⟨y.symm, h⟩)) (le_of_not_gt fun h => ij (.inr ⟨y, h⟩))
  exact P.distinct (congrArg₂ Point.mk x y)

/-- The fixed shear resolves equal heights and preserves original vertex indices. -/
def sweep (P : Input) : Polygon Scalar where
  vertices := P.vertices.map sweepPoint
  atLeastThree := by simpa using P.atLeastThree
  heights := by
    intro i j same
    change ((P.vertices.map sweepPoint)[i.val]).y = ((P.vertices.map sweepPoint)[j.val]).y at same
    simp only [Array.getElem_map] at same
    have equal := P.sweepPoint_heights (a₁ := i.cast (by simp)) (a₂ := j.cast (by simp)) same
    exact Fin.ext (congrArg (fun k : Fin P.vertices.size => k.val) equal)

/-- The closed-polygon specification in the exact original binary64 coordinates. -/
noncomputable def original (P : Input) : Chazelle.Polygon :=
  ⟨P.vertices.toList.map fun p => Barish.point (pointValue ℝ p)⟩

set_option exponentiation.threshold 4096 in
private theorem interpretedPoint (p : Point Int) :
    Barish.point (mapPoint scalarEmbedding (sweepPoint p)) =
      Barish.shearPoint ((2 : ℝ) ^ (-(2100 : ℤ))) (Barish.point (pointValue ℝ p)) := by
  change (scalarEmbedding (scaled p.x 1074), scalarEmbedding (scaled (heightKey p) 3174)) = _
  rw [scaled_real, scaled_real]
  simp only [Chazelle.Core.shearPt, Barish.point, IEEE.Binary64.pointValue, IEEE.Binary64.value,
    IEEE.Binary64.quantum, heightKey, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have combine : (2 : ℝ) ^ (-(3174 : ℤ)) =
      (2 : ℝ) ^ (-(1074 : ℤ)) * (2 : ℝ) ^ (-(2100 : ℤ)) := by
    rw [← zpow_add₀ (by norm_num)]
    rfl
  have cancel : (2 : ℝ) ^ (2100 : ℕ) * (2 : ℝ) ^ (-(2100 : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    norm_num
  simp only [zpow_neg, zpow_natCast, zpow_ofNat] at combine cancel ⊢
  rw [combine]
  apply Prod.ext
  · rfl
  · dsimp
    linear_combination (p.y : ℝ) * ((2 : ℝ) ^ 1074)⁻¹ * cancel

theorem interpretedSweep (P : Input) :
    Barish.polygon (mapPolygon scalarEmbedding P.sweep) =
      Barish.shearPolygon ((2 : ℝ) ^ (-(2100 : ℤ))) P.original := by
  apply congrArg Chazelle.Polygon.mk
  apply List.ext_getElem
  · simp [original, sweep]
  · intro i left right
    simp [sweep, mapPolygon, Polygon.vertex, original]
    exact interpretedPoint _

theorem sweep_simple (P : Input) (simple : P.original.Simple) :
    (mapPolygon scalarEmbedding P.sweep).Simple := by
  apply Barish.simple_of_polygon
  rw [interpretedSweep]
  exact (Barish.shearPolygon_simple_iff _ _).mpr simple

end Input
end Seidel.DivisionFree
