import Seidel.Geometry
import Mathlib.Tactic.Ring

namespace Seidel
namespace Segment

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Any intersection of the closed segments is an endpoint of both. -/
def NonCrossing (s t : Segment K) : Prop :=
  ∀ q, s.OnSegment q → t.OnSegment q →
    (q = s.lower ∨ q = s.upper) ∧ (q = t.lower ∨ q = t.upper)

omit [IsStrictOrderedRing K] in
theorem NonCrossing.symm {s t : Segment K} (h : s.NonCrossing t) : t.NonCrossing s := by
  intro q ht hs
  exact (h q hs ht).symm

def StrictHeight (s : Segment K) (y : K) : Prop :=
  s.lower.y < y ∧ y < s.upper.y

omit [IsStrictOrderedRing K] in
theorem xAt_affine (s : Segment K) (a b u : K) :
    s.xAt (a + u * (b - a)) = s.xAt a + u * (s.xAt b - s.xAt a) := by
  simp only [xAt, div_eq_mul_inv]
  ring

omit [IsStrictOrderedRing K] in
theorem xAt_ne_of_nonCrossing {s t : Segment K} (h : s.NonCrossing t) {y : K}
    (hs : s.StrictHeight y) (ht : t.StrictHeight y) : s.xAt y ≠ t.xAt y := by
  intro he
  let q : Point K := ⟨s.xAt y, y⟩
  have ends := (h q ⟨hs.1.le, hs.2.le, rfl⟩ ⟨ht.1.le, ht.2.le, he⟩).1
  rcases ends with e | e
  · exact hs.1.ne (congrArg Point.y e).symm
  · exact hs.2.ne (congrArg Point.y e)

private theorem mix_mem {lo hi a b u : K} (ha₁ : lo < a) (ha₂ : a < hi)
    (hb₁ : lo ≤ b) (hb₂ : b ≤ hi) (hu₀ : 0 < u) (hu₁ : u < 1) :
    lo < (1 - u) * a + u * b ∧ (1 - u) * a + u * b < hi := by
  have hv : 0 < 1 - u := sub_pos.mpr hu₁
  constructor
  · calc
      lo = (1 - u) * lo + u * lo := by ring
      _ < (1 - u) * a + u * b :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha₁ hv) (mul_le_mul_of_nonneg_left hb₁ hu₀.le)
  · calc
      (1 - u) * a + u * b < (1 - u) * hi + u * hi :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha₂ hv) (mul_le_mul_of_nonneg_left hb₂ hu₀.le)
      _ = hi := by ring

/-- Reversing the order of two supporting lines forces their intersection
at an interior affine combination of the two sample heights. -/
theorem xAt_reversal {s t : Segment K} {a b : K}
    (ha : s.xAt a < t.xAt a) (hb : t.xAt b < s.xAt b) :
    ∃ u : K, 0 < u ∧ u < 1 ∧
      s.xAt ((1 - u) * a + u * b) = t.xAt ((1 - u) * a + u * b) := by
  let da := t.xAt a - s.xAt a
  let db := s.xAt b - t.xAt b
  have hda : 0 < da := sub_pos.mpr ha
  have hdb : 0 < db := sub_pos.mpr hb
  have hsum : 0 < da + db := add_pos hda hdb
  let u := da / (da + db)
  have hu₀ : 0 < u := div_pos hda hsum
  have hu₁ : u < 1 := (div_lt_one₀ hsum).mpr (lt_add_of_pos_right _ hdb)
  refine ⟨u, hu₀, hu₁, ?_⟩
  rw [show (1 - u) * a + u * b = a + u * (b - a) by ring, xAt_affine, xAt_affine]
  apply sub_eq_zero.mp
  calc
    _ = u * (da + db) - da := by dsimp [da, db]; ring
    _ = 0 := by rw [show u * (da + db) = da from div_mul_cancel₀ _ hsum.ne', sub_self]

/-- A strict horizontal order at an interior height persists weakly at a
shared endpoint height. Reversal would yield an interior intersection. -/
theorem xAt_le_on_closed_overlap {s t : Segment K} (h : s.NonCrossing t) {a b : K}
    (hsa : s.StrictHeight a) (hta : t.StrictHeight a)
    (hsb : s.lower.y ≤ b ∧ b ≤ s.upper.y) (htb : t.lower.y ≤ b ∧ b ≤ t.upper.y)
    (ha : s.xAt a < t.xAt a) : s.xAt b ≤ t.xAt b := by
  by_contra! hb
  obtain ⟨u, hu₀, hu₁, meet⟩ := xAt_reversal ha hb
  exact xAt_ne_of_nonCrossing h (mix_mem hsa.1 hsa.2 hsb.1 hsb.2 hu₀ hu₁)
    (mix_mem hta.1 hta.2 htb.1 htb.2 hu₀ hu₁) meet

/-- The strict order of two noncrossing segments is fixed throughout their
common open height range. -/
theorem xAt_order_on_overlap {s t : Segment K} (h : s.NonCrossing t) {a b : K}
    (hsa : s.StrictHeight a) (hta : t.StrictHeight a)
    (hsb : s.StrictHeight b) (htb : t.StrictHeight b)
    (ha : s.xAt a < t.xAt a) : s.xAt b < t.xAt b :=
  lt_of_le_of_ne (xAt_le_on_closed_overlap h hsa hta ⟨hsb.1.le, hsb.2.le⟩ ⟨htb.1.le, htb.2.le⟩ ha)
    (xAt_ne_of_nonCrossing h hsb htb)

end Segment
end Seidel
