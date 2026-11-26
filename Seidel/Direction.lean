import Seidel.History
import Seidel.SegmentOrder
import Mathlib.Algebra.Order.Ring.Abs

namespace Seidel

def Point.advance {K : Type} [Ring K] (q d : Point K) (ε : K) : Point K :=
  ⟨q.x + ε * d.x, q.y + ε * d.y⟩

theorem Segment.orient_advance {K : Type} [CommRing K] [LT K] (s : Segment K)
    (q d : Point K) (ε : K) :
    s.orient (q.advance d ε) = s.orient q + ε * s.orientDir d := by
  unfold Point.advance Segment.orient Segment.orientDir
  dsimp
  ring

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem affine_stays_pos {u v : K} (hu : 0 < u) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ → 0 < u + ε * v := by
  have hd : 0 < |v| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  refine ⟨u / (|v| + 1), div_pos hu hd, ?_⟩
  intro ε he hδ
  have hsmall : |ε * v| < u := by
    rw [abs_mul, abs_of_pos he]
    exact (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) he).trans
      ((lt_div_iff₀ hd).mp hδ)
  calc
    0 = u + -u := by simp
    _ < u + ε * v := add_lt_add_right (abs_lt.mp hsmall).1 _

/-- A small positive step preserves a strict sign. At a tie, the sign agrees
with the directional coefficient. This applies over the executable field ℚ. -/
theorem affine_sign_eventually (u v : K) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ →
      (0 < u + ε * v ↔ 0 < u ∨ u = 0 ∧ 0 < v) ∧
      (u + ε * v < 0 ↔ u < 0 ∨ u = 0 ∧ v < 0) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · obtain ⟨δ, hδ, hs⟩ := affine_stays_pos (v := -v) (neg_pos.mpr hu)
    refine ⟨δ, hδ, fun ε he heδ => ?_⟩
    have hneg : u + ε * v < 0 := by
      apply neg_pos.mp
      simpa only [neg_add, mul_neg] using hs ε he heδ
    simp [hneg, hneg.not_gt, hu, hu.not_gt, hu.ne]
  · refine ⟨1, zero_lt_one, fun ε he _ => ?_⟩
    have hn (x : K) : ε * x < 0 ↔ x < 0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (b := x) (c := 0) he)
    simp [mul_pos_iff_of_pos_left he, hn]
  · obtain ⟨δ, hδ, hs⟩ := affine_stays_pos (v := v) hu
    refine ⟨δ, hδ, fun ε he heδ => ?_⟩
    have hp := hs ε he heδ
    simp [hp, hp.not_gt, hu, hu.not_gt, hu.ne']

theorem Node.select_eventually (node : Node K) (q d : Point K) (pointTie : Node K → Option Nat)
    (noXTie : ∀ s l r, pointTie (.x s l r) = none)
    (noFlatYTie : d.y = 0 → ∀ h l r, pointTie (.y h l r) = none) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ →
      node.select (q.advance d ε) pointTie some =
        node.select q (Node.tieAlong d) some := by
  cases node with
  | sink => exact ⟨1, zero_lt_one, fun _ _ _ => rfl⟩
  | y y below above =>
    obtain ⟨δ, hδ, hsign⟩ := affine_sign_eventually (q.y - y) d.y
    refine ⟨δ, hδ, fun ε he hd => ?_⟩
    have shift : (q.advance d ε).y - y = q.y - y + ε * d.y := by
      unfold Point.advance
      dsimp
      ring
    have hlt : (q.advance d ε).y < y ↔ q.y < y ∨ q.y = y ∧ d.y < 0 := by
      rw [← sub_neg, shift, (hsign ε he hd).2, sub_neg, sub_eq_zero]
    have hgt : y < (q.advance d ε).y ↔ y < q.y ∨ q.y = y ∧ 0 < d.y := by
      rw [← sub_pos, shift, (hsign ε he hd).1, sub_pos, sub_eq_zero]
    rcases lt_trichotomy q.y y with lower | rfl | upper
    · simp [Node.select, hlt, lower]
    · rcases lt_trichotomy d.y 0 with below | flat | above
      · simp [Node.select, Node.tieAlong, Option.bind, hlt, below]
      · simp [Node.select, Node.tieAlong, Option.bind, hlt, hgt, flat, noFlatYTie flat]
      · simp [Node.select, Node.tieAlong, Option.bind, hlt, hgt, above, above.not_gt]
    · simp [Node.select, hlt, hgt, upper, upper.not_gt, upper.ne']
  | x s left right =>
    obtain ⟨δ, hδ, hsign⟩ := affine_sign_eventually (s.orient q) (s.orientDir d)
    refine ⟨δ, hδ, fun ε he hd => ?_⟩
    have pos := (hsign ε he hd).1
    have neg := (hsign ε he hd).2
    rcases lt_trichotomy (s.orient q) 0 with below | tie | above
    · simp [Node.select, s.orient_advance, pos, neg, below, below.not_gt, below.ne]
    · rcases lt_trichotomy (s.orientDir d) 0 with leftNeg | flat | leftPos
      · have step := mul_neg_of_pos_of_neg he leftNeg
        simp [Node.select, Node.tieAlong, Option.bind, s.orient_advance, tie,
          leftNeg, leftNeg.not_gt, step, step.not_gt]
      · simp [Node.select, Node.tieAlong, Option.bind, s.orient_advance, tie, flat, noXTie]
      · simp [Node.select, Node.tieAlong, Option.bind, s.orient_advance, tie, he, leftPos]
    · simp [Node.select, s.orient_advance, pos, above]

namespace TrapezoidMap

private theorem walk_eventually (m : TrapezoidMap K) (q d : Point K) (id fuel : Nat)
    (pointTie : Node K → Option Nat) (noXTie : ∀ s l r, pointTie (.x s l r) = none)
    (noFlatYTie : d.y = 0 → ∀ h l r, pointTie (.y h l r) = none) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ →
      m.walk (q.advance d ε) pointTie id fuel =
        m.walk q (Node.tieAlong d) id fuel := by
  induction fuel generalizing id with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ => rfl⟩
  | succ fuel ih =>
    cases hn : m.nodes[id]? with
    | none => exact ⟨1, zero_lt_one, fun _ _ _ => by simp [walk, hn]⟩
    | some node =>
      obtain ⟨δ, hδ, hselect⟩ := node.select_eventually q d pointTie noXTie noFlatYTie
      cases hnext : node.select q (Node.tieAlong d) some with
      | none =>
        refine ⟨δ, hδ, fun ε he hd => ?_⟩
        have hq := (hselect ε he hd).trans hnext
        rw [m.walk_at_node (q.advance d ε) pointTie hn,
          m.walk_at_node q (Node.tieAlong d) hn]
        cases node <;> simp [hq, hnext, Option.bind]
      | some next =>
        obtain ⟨τ, hτ, htail⟩ := ih next
        refine ⟨min δ τ, lt_min hδ hτ, fun ε he hemin => ?_⟩
        have hh := lt_min_iff.mp hemin
        have hq := (hselect ε he hh.1).trans hnext
        have hr := htail ε he hh.2
        rw [m.walk_at_node (q.advance d ε) pointTie hn,
          m.walk_at_node q (Node.tieAlong d) hn]
        cases node <;> simp [hq, hnext, hr, Option.bind]

/-- Directional point location equals ordinary strict point location at every
sufficiently small positive step along the ray, starting at the same node. -/
theorem locateAlongFrom_eventually (m : TrapezoidMap K) (id : Nat) (q d : Point K) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ →
      m.locateFrom id (q.advance d ε) = m.locateAlongFrom id q d :=
  m.walk_eventually q d id m.nodes.size (fun _ => none) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- A nonhorizontal directional query agrees with upper-tie point location
at every sufficiently small positive step. -/
theorem locateAlongFrom_eventually_up (m : TrapezoidMap K) (id : Nat) (q d : Point K)
    (nonhorizontal : d.y ≠ 0) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ →
      m.locateUpFrom id (q.advance d ε) = m.locateAlongFrom id q d :=
  m.walk_eventually q d id m.nodes.size _ (fun _ _ _ => rfl) (fun h => (nonhorizontal h).elim)

end TrapezoidMap

end Seidel
