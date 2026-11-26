import Seidel.PolygonInterior
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

namespace Seidel

open scoped BigOperators

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def bit (p : Prop) [Decidable p] : ZMod 2 := if p then 1 else 0

private theorem spansHeight_blend (s : Segment K) {a b u : K}
    (ha : s.SpansHeight a) (hb : s.SpansHeight b) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    s.SpansHeight ((1 - u) * a + u * b) := by
  have hv : 0 ≤ 1 - u := sub_nonneg.mpr hu'
  constructor
  · calc
      s.lower.y = (1 - u) * s.lower.y + u * s.lower.y := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha.1 hv) (mul_le_mul_of_nonneg_left hb.1 hu)
  · calc
      _ ≤ (1 - u) * s.upper.y + u * s.upper.y :=
        add_le_add (mul_le_mul_of_nonneg_left ha.2 hv) (mul_le_mul_of_nonneg_left hb.2 hu)
      _ = s.upper.y := by ring

/-- Relative left-right order is constant on the common closed height range
when two closed segments are disjoint. -/
private theorem xAt_lt_of_disjoint_on_overlap (s t : Segment K)
    (avoid : ∀ {r}, t.OnSegment r → ¬ s.OnSegment r)
    {a b : K} (sa : s.SpansHeight a) (ta : t.SpansHeight a)
    (sb : s.SpansHeight b) (tb : t.SpansHeight b) (left : s.xAt a < t.xAt a) :
    s.xAt b < t.xAt b := by
  have separated {y : K} (hs : s.SpansHeight y) (ht : t.SpansHeight y) : s.xAt y ≠ t.xAt y :=
    fun eq => avoid ((t.onSegment_pointAt y).mpr ht) ⟨hs.1, hs.2, eq.symm⟩
  rcases lt_trichotomy (s.xAt b) (t.xAt b) with ordered | equal | reversed
  · exact ordered
  · exact (separated sb tb equal).elim
  · obtain ⟨u, hu, hu', meet⟩ := Segment.xAt_reversal left reversed
    exact (separated (spansHeight_blend s sa sb hu.le hu'.le)
      (spansHeight_blend t ta tb hu.le hu'.le) meet).elim

omit [Field K] [IsStrictOrderedRing K] in
private theorem halfOpen_bit {lo hi y : K} (span : lo < hi) :
    bit (lo ≤ y ∧ y < hi) = bit (lo ≤ y) - bit (hi ≤ y) := by
  by_cases hiY : hi ≤ y
  · simp [bit, hiY, span.le.trans hiY, not_lt_of_ge hiY]
  · simp [bit, hiY, lt_of_not_ge hiY]

omit [Field K] [IsStrictOrderedRing K] in
private theorem halfOpen_delta {lo hi a b : K} (span : lo < hi) (order : a ≤ b) :
    bit (lo ≤ b ∧ b < hi) - bit (lo ≤ a ∧ a < hi) =
      bit (a < lo ∧ lo ≤ b) + bit (a < hi ∧ hi ≤ b) := by
  have step (y : K) : bit (y ≤ b) - bit (y ≤ a) = bit (a < y ∧ y ≤ b) := by
    by_cases ya : y ≤ a
    · simp [bit, ya, ya.trans order, not_lt_of_ge ya]
    · simp [bit, ya, lt_of_not_ge ya]
  rw [halfOpen_bit span, halfOpen_bit span]
  calc
    _ = (bit (lo ≤ b) - bit (lo ≤ a)) - (bit (hi ≤ b) - bit (hi ≤ a)) := by ring
    _ = _ := by rw [step lo, step hi, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

private def endpointBit (path : Segment K) (v : Point K) : ZMod 2 :=
  bit (path.lower.y < v.y ∧ v.y ≤ path.upper.y ∧ v.x < path.xAt v.y)

/-- While a query moves upward along a segment avoiding an input edge,
its crossing bit changes only at the input edge's qualifying endpoints. -/
private theorem crossing_delta (s path : Segment K)
    (avoid : ∀ {r}, path.OnSegment r → ¬ s.OnSegment r) :
    bit (s.CrossesLeftRay path.upper) - bit (s.CrossesLeftRay path.lower) =
      endpointBit path s.lower + endpointBit path s.upper := by
  let onLeft : Prop := ∃ y, s.SpansHeight y ∧ path.SpansHeight y ∧ s.xAt y < path.xAt y
  have useLeft {y : K} (hs : s.SpansHeight y) (hp : path.SpansHeight y) :
      s.xAt y < path.xAt y ↔ onLeft := by
    constructor
    · exact fun side => ⟨y, hs, hp, side⟩
    · rintro ⟨a, ha, ha', side⟩
      exact xAt_lt_of_disjoint_on_overlap s path avoid ha ha' hs hp side
  have cross {q : Point K} (hq : path.OnSegment q) :
      s.CrossesLeftRay q ↔ s.lower.y ≤ q.y ∧ q.y < s.upper.y ∧ onLeft := by
    unfold Segment.CrossesLeftRay
    constructor
    · rintro ⟨lo, hi, left⟩
      exact ⟨lo, hi, (useLeft ⟨lo, hi.le⟩ ⟨hq.1, hq.2.1⟩).mp (hq.2.2 ▸ left)⟩
    · rintro ⟨lo, hi, left⟩
      exact ⟨lo, hi, hq.2.2.symm ▸ (useLeft ⟨lo, hi.le⟩ ⟨hq.1, hq.2.1⟩).mpr left⟩
  have endpoint {q : Point K} (hq : s.OnSegment q) :
      (path.lower.y < q.y ∧ q.y ≤ path.upper.y ∧ q.x < path.xAt q.y) ↔
        path.lower.y < q.y ∧ q.y ≤ path.upper.y ∧ onLeft := by
    constructor
    · rintro ⟨lo, hi, left⟩
      exact ⟨lo, hi, (useLeft ⟨hq.1, hq.2.1⟩ ⟨lo.le, hi⟩).mp (hq.2.2 ▸ left)⟩
    · rintro ⟨lo, hi, left⟩
      exact ⟨lo, hi, hq.2.2.symm ▸ (useLeft ⟨hq.1, hq.2.1⟩ ⟨lo.le, hi⟩).mpr left⟩
  have first := cross (path.onSegment_at_endpoint (Or.inl rfl))
  have last := cross (path.onSegment_at_endpoint (Or.inr rfl))
  have low := endpoint (s.onSegment_at_endpoint (Or.inl rfl))
  have high := endpoint (s.onSegment_at_endpoint (Or.inr rfl))
  by_cases left : onLeft
  · simpa only [endpointBit, bit, first, last, low, high, left, and_true] using
      halfOpen_delta s.lower_lt_upper path.lower_lt_upper.le
  · simp only [endpointBit, bit, first, last, low, high, left, and_false, ↓reduceIte, sub_zero, add_zero]

namespace Polygon

private theorem filterLength_zmod {A : Type} {n : Nat} (f : Fin n → A)
    (p : A → Prop) [DecidablePred p] :
    (((List.ofFn f).filter fun s => decide (p s)).length : ZMod 2) = ∑ i, bit (p (f i)) := by
  have asSum (xs : List A) :
      ((xs.filter fun s => decide (p s)).length : ZMod 2) = (xs.map fun s => bit (p s)).sum := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      by_cases h : p e
      · simp [h, bit, ih, Nat.cast_succ, add_comm]
      · simp [h, bit, ih]
  rw [asSum, List.map_ofFn, List.sum_ofFn]
  rfl

omit [IsStrictOrderedRing K] in
private theorem rayIntersectionCount_zmod (P : Polygon K) (q : Point K) :
    (P.rayIntersectionCount q : ZMod 2) = ∑ i : P.Index, bit ((P.edge i).CrossesLeftRay q) :=
  filterLength_zmod P.edge (·.CrossesLeftRay q)

omit [IsStrictOrderedRing K] in
theorem rightRayIntersectionCount_zmod (P : Polygon K) (q : Point K) :
    (P.rightRayIntersectionCount q : ZMod 2) = ∑ i : P.Index,
      (if (P.edge i).lower.y ≤ q.y ∧ q.y < (P.edge i).upper.y ∧ q.x < (P.edge i).xAt q.y
      then 1 else 0) :=
  filterLength_zmod P.edge (fun s => s.lower.y ≤ q.y ∧ q.y < s.upper.y ∧ q.x < s.xAt q.y)

omit [Field K] [IsStrictOrderedRing K] in
private theorem sum_endpoint_bits (P : Polygon K) (f : Point K → ZMod 2) :
    (∑ i : P.Index, (f (P.edge i).lower + f (P.edge i).upper)) = 0 := by
  have pointwise (i : P.Index) :
      f (P.edge i).lower + f (P.edge i).upper = f (P.vertex i) + f (P.vertex (P.next i)) := by
    unfold edge Segment.between
    split
    · rfl
    · exact add_comm ..
  rw [Finset.sum_congr rfl (fun i _ => pointwise i), Finset.sum_add_distrib]
  have cycle : (∑ i : P.Index, f (P.vertex (P.next i))) = ∑ i : P.Index, f (P.vertex i) :=
    Fintype.sum_bijective P.next (Finite.injective_iff_bijective.mp P.next_injective) _ _ (fun _ => rfl)
  rw [cycle]
  exact ZModModule.add_self _

omit [Field K] [IsStrictOrderedRing K] in
private theorem active_height_sum (P : Polygon K) (y : K) :
    (∑ i : P.Index, bit ((P.edge i).lower.y ≤ y ∧ y < (P.edge i).upper.y)) = 0 := by
  calc
    _ = ∑ i : P.Index, (bit ((P.edge i).lower.y ≤ y) + bit ((P.edge i).upper.y ≤ y)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [halfOpen_bit (P.edge i).lower_lt_upper, ZModModule.sub_eq_add]
    _ = 0 := P.sum_endpoint_bits (fun v => bit (v.y ≤ y))

/-- The crossing parity is constant along every closed segment disjoint from
the polygon boundary. Cyclic vertex contributions cancel in pairs, including
at query heights that equal a vertex height. -/
theorem parity_along_segment (P : Polygon K) (path : Segment K)
    (off : ∀ {q}, path.OnSegment q → ¬ P.Boundary q) :
    P.rayIntersectionCount path.lower % 2 = P.rayIntersectionCount path.upper % 2 := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [rayIntersectionCount_zmod, rayIntersectionCount_zmod]
  symm
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i : P.Index, (endpointBit path (P.edge i).lower + endpointBit path (P.edge i).upper) := by
      apply Finset.sum_congr rfl
      intro i _
      exact crossing_delta (P.edge i) path (fun ht hs => off ht ⟨P.edge i, List.mem_ofFn.mpr ⟨i, rfl⟩, hs⟩)
    _ = 0 := P.sum_endpoint_bits (endpointBit path)

omit [IsStrictOrderedRing K] in
/-- Past all segment intercepts, a full horizontal sweep meets an even
number of polygon edges under the half-open endpoint convention. -/
theorem even_far_right (P : Polygon K) (q : Point K) (far : ∀ s ∈ P.edges, s.xAt q.y < q.x) :
    P.rayIntersectionCount q % 2 = 0 := by
  have zero : (P.rayIntersectionCount q : ZMod 2) = 0 := by
    rw [rayIntersectionCount_zmod]
    calc
      _ = ∑ i : P.Index, bit ((P.edge i).lower.y ≤ q.y ∧ q.y < (P.edge i).upper.y) := by
        apply Finset.sum_congr rfl
        intro i _
        have left := far (P.edge i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
        simp [Segment.CrossesLeftRay, left]
      _ = 0 := P.active_height_sum q.y
  exact (ZMod.natCast_eq_natCast_iff' _ 0 2).mp (by simpa using zero)

omit [IsStrictOrderedRing K] in
/-- Either horizontal ray gives the same polygon parity off its boundary. -/
theorem parity_eq_right (P : Polygon K) (q : Point K) (off : ¬ P.Boundary q) :
    P.rayIntersectionCount q % 2 = P.rightRayIntersectionCount q % 2 := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  apply sub_eq_zero.mp
  rw [ZModModule.sub_eq_add, rayIntersectionCount_zmod, rightRayIntersectionCount, edges, filterLength_zmod,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ i : P.Index, bit ((P.edge i).lower.y ≤ q.y ∧ q.y < (P.edge i).upper.y) := by
      apply Finset.sum_congr rfl
      intro i _
      let s := P.edge i
      by_cases active : s.lower.y ≤ q.y ∧ q.y < s.upper.y
      · have ne : s.xAt q.y ≠ q.x := fun eq => off ⟨s, List.mem_ofFn.mpr ⟨i, rfl⟩,
          active.1, active.2.le, eq.symm⟩
        rcases lt_or_gt_of_ne ne with left | right
        · simp [bit, Segment.CrossesLeftRay, ← show s = P.edge i from rfl, active.1, active.2, left, left.not_gt]
        · simp [bit, Segment.CrossesLeftRay, ← show s = P.edge i from rfl, active.1, active.2, right, right.not_gt]
      · change bit (s.CrossesLeftRay q) + bit (s.lower.y ≤ q.y ∧ q.y < s.upper.y ∧ q.x < s.xAt q.y) =
          bit (s.lower.y ≤ q.y ∧ q.y < s.upper.y)
        simp only [Segment.CrossesLeftRay, ← and_assoc, bit, active, false_and, ↓reduceIte, add_zero]
    _ = 0 := P.active_height_sum q.y

/-- Every live open trapezoid is entirely inside or entirely outside the
polygon, according to the half-open crossing rule. -/
theorem same_cell_parity (P : Polygon K) {m : TrapezoidMap K} (realizes : m.Realizes P.edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c) {p q : Point K}
    (pIn : c.Interior p) (qIn : c.Interior q) :
    P.rayIntersectionCount p % 2 = P.rayIntersectionCount q % 2 := by
  have upwards {a b : Point K} (ha : c.Interior a) (hb : c.Interior b) (higher : a.y < b.y) :
      P.rayIntersectionCount a % 2 = P.rayIntersectionCount b % 2 := by
    let path : Segment K := ⟨a, b, higher⟩
    apply P.parity_along_segment path
    intro r hr boundary
    obtain ⟨u, lo, hi, eq⟩ := (path.onSegment_iff_blend r).mp hr
    exact realizes.interiorOff live (eq ▸ c.interior_blend ha hb lo hi) (Or.inl boundary)
  rcases lt_trichotomy p.y q.y with higher | level | lower
  · exact upwards pIn qIn higher
  · rw [P.same_slice_rayIntersectionCount realizes live pIn qIn level]
  · exact (upwards qIn pIn lower).symm

/-- Membership in the open polygon is a property of the whole live cell. -/
theorem same_cell_inside (P : Polygon K) {m : TrapezoidMap K} (realizes : m.Realizes P.edges)
    {id : CellId} {c : Trapezoid K} (live : m.cell? id = some c) {p q : Point K}
    (pIn : c.Interior p) (qIn : c.Interior q) : P.Inside p ↔ P.Inside q := by
  have away {r : Point K} (hr : c.Interior r) : ¬ P.Boundary r :=
    fun onBoundary => realizes.interiorOff live hr (Or.inl onBoundary)
  simp only [Inside, away pIn, away qIn, P.same_cell_parity realizes live pIn qIn]

end Polygon
end Seidel
