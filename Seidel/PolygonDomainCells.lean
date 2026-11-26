import Seidel.PolygonDomainSides
import Seidel.OrientationBridge

namespace Seidel.PolygonDomain

open Set Filter Topology
open Chazelle.Visibility Chazelle.Jordan Chazelle.Mountain

private theorem xAt_combo (s : Segment ℝ) (a b x y : ℝ) (hab : a + b = 1) :
    s.xAt (a*x+b*y) = a*s.xAt x+b*s.xAt y := by
  unfold Segment.xAt
  rw [show b = 1 - a by linarith]
  simp only [div_eq_mul_inv]
  ring

theorem bounded_cell_convex {c : Trapezoid ℝ} {b t : Point ℝ} {l r : Segment ℝ}
    (bot : c.bottom = some b) (top : c.top = some t)
    (left : c.left = some l) (right : c.right = some r) :
    Convex ℝ (Barish.cellSet c) := by
  intro x hx y hy a z ha hz sum
  simp only [Barish.cellSet, mem_ofPred_eq, Barish.ofPoint, Trapezoid.Interior, Trapezoid.OpenSlice,
    bot, top, left, right, Option.elim, Chazelle.Geometry.add_snd, Chazelle.Geometry.smul_snd,
    Chazelle.Geometry.add_fst, Chazelle.Geometry.smul_fst] at hx hy ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact combo_lt hx.1 hy.1 ha hz sum
  · exact combo_gt hx.2.1 hy.2.1 ha hz sum
  · rw [xAt_combo l _ _ _ _ sum]
    exact combo_lt_combo hx.2.2.1 hy.2.2.1 ha hz sum
  · rw [xAt_combo r _ _ _ _ sum]
    exact combo_lt_combo hx.2.2.2 hy.2.2.2 ha hz sum

private theorem edgeX_of_between {P : Chazelle.Polygon} {i : Nat}
    (nh : NonHoriz P i) (y : ℝ) :
    edgeX P i y = (Segment.between (Barish.ofPoint (P.vtx i))
      (Barish.ofPoint (P.vtx ((i+1)%P.n))) nh).xAt y := by
  let a := P.vtx i
  let b := P.vtx ((i+1)%P.n)
  have ne : a.2 ≠ b.2 := nh
  change a.1 + (y - a.2) * ((b.1-a.1)/(b.2-a.2)) =
    (Segment.between (Barish.ofPoint a) (Barish.ofPoint b) nh).xAt y
  unfold Segment.between
  split_ifs
  · simp only [Segment.xAt, Barish.ofPoint]
    simp only [div_eq_mul_inv]
    ring
  · simp only [Segment.xAt, Barish.ofPoint]
    field_simp [sub_ne_zero.mpr ne, sub_ne_zero.mpr ne.symm]
    ring

private theorem ofPoint_x (p : Chazelle.Point) : (Barish.ofPoint p).x = p.1 := rfl
private theorem ofPoint_y (p : Chazelle.Point) : (Barish.ofPoint p).y = p.2 := rfl

private theorem offset_enters {P : Chazelle.Polygon} {i : Nat} {c : Trapezoid ℝ}
    {b t : Point ℝ} {r : Segment ℝ} (nh : NonHoriz P i)
    (bot : c.bottom = some b) (top : c.top = some t)
    (left : c.left = some (Segment.between (Barish.ofPoint (P.vtx i))
      (Barish.ofPoint (P.vtx ((i+1)%P.n))) nh))
    (right : c.right = some r) {edges : List (Segment ℝ)} {V : Point ℝ → Prop}
    (bounds : c.BoundsFrom edges V) {q : Chazelle.Point} (hq : q ∈ Barish.cellSet c) :
    ∃ u ∈ Ioo (0 : ℝ) 1, ∀ sign : ℝ,
      sign * ((P.vtx ((i+1)%P.n)).2 - (P.vtx i).2) < 0 →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        offset (P.vtx i) (P.vtx ((i+1)%P.n)) u (sign * δ) ∈ Barish.cellSet c := by
  let a := P.vtx i
  let d := P.vtx ((i+1)%P.n)
  let w : Chazelle.Point := (edgeX P i q.2, q.2)
  have inC : b.y < q.2 ∧ q.2 < t.y ∧ edgeX P i q.2 < q.1 ∧ q.1 < r.xAt q.2 := by
    simpa only [Barish.cellSet, mem_ofPred_eq, Trapezoid.Interior, Trapezoid.OpenSlice,
      bot, top, left, right, Option.elim, ← edgeX_of_between nh, ofPoint_x, ofPoint_y] using hq
  have spans := bounds.strictHeight (Or.inl left)
    (show c.BetweenWalls q.2 by simpa [Trapezoid.BetweenWalls, bot, top] using ⟨inC.1, inC.2.1⟩)
  have low : edgeBot P i = (Segment.between (Barish.ofPoint a) (Barish.ofPoint d) nh).lower.y := by
    change min a.2 d.2 = _
    unfold Segment.between
    split_ifs with h
    · change min a.2 d.2 = a.2
      exact min_eq_left (le_of_lt h)
    · change min a.2 d.2 = d.2
      exact min_eq_right (le_of_not_gt h)
  have high : edgeTop P i = (Segment.between (Barish.ofPoint a) (Barish.ofPoint d) nh).upper.y := by
    change max a.2 d.2 = _
    unfold Segment.between
    split_ifs with h
    · change max a.2 d.2 = d.2
      exact max_eq_right (le_of_lt h)
    · change max a.2 d.2 = a.2
      exact max_eq_left (le_of_not_gt h)
  obtain ⟨u, hu, base⟩ := (openEdgePt_iff_edgeX nh (p := w)).mpr
    ⟨⟨low ▸ spans.1, high ▸ spans.2⟩, rfl⟩
  refine ⟨u, hu, ?_⟩
  intro sign toward
  let Z : Set Chazelle.Point := {p | b.y < p.2 ∧ p.2 < t.y ∧ p.1 < r.xAt p.2}
  have cont : Continuous (fun p : Chazelle.Point => r.xAt p.2) := by
    unfold Segment.xAt
    fun_prop
  have opened : IsOpen Z := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter (isOpen_lt continuous_fst cont))
  have inZ : Chazelle.Geometry.lerp a d u ∈ Z := by
    rw [← base]
    exact ⟨inC.1, inC.2.1, inC.2.2.1.trans inC.2.2.2⟩
  have different : d.2 ≠ a.2 := fun eq => nh eq.symm
  have det_x (p : Chazelle.Point) :
      Chazelle.det a d p = (d.2-a.2)*(edgeX P i p.2-p.1) := by
    change Chazelle.det a d p = (d.2-a.2)*(a.1 + (p.2-a.2)*((d.1-a.1)/(d.2-a.2))-p.1)
    unfold Chazelle.det
    field_simp [sub_ne_zero.mpr different]
    ring
  filter_upwards [eventually_offset_mem sign opened inZ, self_mem_nhdsWithin] with δ stays pos
  let p := offset a d u (sign*δ)
  have side : edgeX P i p.2 < p.1 := by
    by_contra! le
    have bad : (sign * (d.2-a.2)) * (edgeX P i p.2-p.1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg toward.le (sub_nonneg.mpr le)
    have nz : sign ≠ 0 := fun eq => by simp [eq] at toward
    have positive : 0 < (sign * sign) * (δ * sqLen a d) :=
      mul_pos (mul_self_pos.mpr nz) (mul_pos pos (sqLen_pos (fun eq => different (congrArg Prod.snd eq).symm)))
    have det := congrArg (fun v : ℝ => sign * v) ((det_x p).symm.trans (det_offset a d u (sign * δ)))
    linarith only [bad, positive, show
      (sign * (d.2-a.2)) * (edgeX P i p.2-p.1) = (sign * sign) * (δ * sqLen a d) by
        simpa only [mul_assoc] using det]
  simpa only [Barish.cellSet, mem_ofPred_eq, Trapezoid.Interior, Trapezoid.OpenSlice,
    bot, top, left, right, Option.elim, ← edgeX_of_between nh, ofPoint_x, ofPoint_y] using
    (show b.y < p.2 ∧ p.2 < t.y ∧ edgeX P i p.2 < p.1 ∧ p.1 < r.xAt p.2 from
      ⟨stays.1, stays.2.1, side, stays.2.2⟩)

/-- A bounded open cell next to a supported ring edge is filled exactly when
the edge's oriented domain side points into that cell. The hypotheses use
ordinary geometric boundaries, independently of the table reader. -/
theorem cell_selected {d : PolygonDomain} (ok : d.Valid) {P : Chazelle.Polygon} {i : Nat}
    (hi : i < P.n) (nh : NonHoriz P i) {c : Trapezoid ℝ} {b t : Point ℝ} {r : Segment ℝ}
    (bot : c.bottom = some b) (top : c.top = some t)
    (left : c.left = some (Segment.between (Barish.ofPoint (P.vtx i))
      (Barish.ofPoint (P.vtx ((i+1)%P.n))) nh))
    (right : c.right = some r) {edges : List (Segment ℝ)} {V : Point ℝ → Prop}
    (bounds : c.BoundsFrom edges V) (off : ∀ p ∈ Barish.cellSet c, p ∉ d.boundary)
    {q : Chazelle.Point} (hq : q ∈ Barish.cellSet c)
    (interiorSign : ℝ)
    (kind : (P = d.outer ∧ interiorSign = orient P) ∨ (P ∈ d.holes ∧ interiorSign = -orient P)) :
    q ∈ d.filled ↔ interiorSign * ((P.vtx ((i+1)%P.n)).2 - (P.vtx i).2) < 0 := by
  classical
  obtain ⟨u, hu, enters⟩ := offset_enters nh bot top left right bounds hq
  have sides : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      offset (P.vtx i) (P.vtx ((i+1)%P.n)) u (interiorSign * δ) ∈ d.filled ∧
      offset (P.vtx i) (P.vtx ((i+1)%P.n)) u (-(interiorSign * δ)) ∉ d.filled := by
    rcases kind with ⟨rfl, rfl⟩ | ⟨member, rfl⟩
    · exact sides_outer ok hi hu
    · simpa only [neg_mul, neg_neg] using sides_hole ok member hi hu
  have same {p : Chazelle.Point} (hp : p ∈ Barish.cellSet c) :=
    same_filled ok (bounded_cell_convex bot top left right).isPreconnected off hq hp
  constructor
  · intro qin
    by_contra! other
    have nz : interiorSign ≠ 0 := by
      rcases kind with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [orient_ne_zero]
    have gap : (P.vtx ((i+1)%P.n)).2 - (P.vtx i).2 ≠ 0 := sub_ne_zero.mpr (Ne.symm nh)
    have reverse : (-interiorSign) * ((P.vtx ((i+1)%P.n)).2 - (P.vtx i).2) < 0 := by
      rw [neg_mul, neg_neg_iff_pos]
      exact lt_of_le_of_ne other (mul_ne_zero nz gap).symm
    obtain ⟨δ, located, _, outside⟩ := ((enters _ reverse).and sides).exists
    rw [neg_mul] at located
    exact outside ((same located).mp qin)
  · intro yes
    obtain ⟨δ, located, inside, _⟩ := ((enters _ yes).and sides).exists
    exact (same located).mpr inside

end Seidel.PolygonDomain
