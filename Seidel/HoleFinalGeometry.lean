import Chazelle.Mountain.Pieces

namespace Seidel.HoleFinal
open Chazelle Chazelle.Mountain

private theorem lex_antisymm {p q : Chazelle.Point} (h : ylexLE p q) (h' : ylexLE q p) :
    p = q := by
  rcases h with h | ⟨hy, hx⟩ <;> rcases h' with h' | ⟨hy', hx'⟩
  · exact (h.asymm h').elim
  · exact (h.ne hy'.symm).elim
  · exact (h'.ne hy.symm).elim
  · exact Prod.ext (le_antisymm hx hx') hy

private theorem lex_trans {p q r : Chazelle.Point} (h : ylexLE p q) (h' : ylexLE q r) :
    ylexLE p r := by
  rcases h with h | ⟨hy, hx⟩ <;> rcases h' with h' | ⟨hy', hx'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (hy' ▸ h)
  · exact Or.inl (hy ▸ h')
  · exact Or.inr ⟨hy.trans hy', hx.trans hx'⟩

private theorem common_of_ordered (P : Chazelle.Polygon) (hn : 3 ≤ P.n) (σ : ℝ)
    (inc : ∀ i j, i < j → j < P.n → ylexLT (P.vtx i) (P.vtx j))
    (side : ∀ i, 0 < i → i + 1 < P.n →
      0 < σ * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx i))
    {i j : Nat} (hij : i < j) (hj : j < P.n) {q : Chazelle.Point}
    (hiQ : q ∈ P.edge i) (hjQ : q ∈ P.edge j) : q ∈ P.commonEndpoints i j := by
  have hi : i + 1 < P.n := by omega
  have si : (i + 1) % P.n = i + 1 := Nat.mod_eq_of_lt hi
  change q ∈ Chazelle.segment _ _ at hiQ hjQ
  rw [si] at hiQ
  change (q = _ ∨ q = _) ∧ (q = _ ∨ q = _)
  rw [si]
  by_cases jmid : j + 1 < P.n
  · have sj := Nat.mod_eq_of_lt jmid
    rw [sj] at hjQ ⊢
    have le₁ := ylexLE_of_mem_segment (ylexLE_of_ylexLT (inc j (j+1) (by omega) jmid)) hjQ
    rw [Geometry.segment_comm] at hiQ
    have le₂ := ylexLE_of_mem_segment' (ylexLE_of_ylexLT (inc i (i+1) (by omega) hi)) hiQ
    by_cases same : i+1 = j
    · rw [same] at le₂ ⊢
      exact ⟨Or.inr (lex_antisymm le₂ le₁), Or.inl (lex_antisymm le₂ le₁)⟩
    · exact (not_ylexLE_of_ylexLT (inc (i+1) j (by omega) hj) (lex_trans le₁ le₂)).elim
  · have je : j = P.n - 1 := by omega
    have sj : (j + 1) % P.n = 0 := by rw [show j+1 = P.n by omega, Nat.mod_self]
    rw [sj, je] at hjQ ⊢
    let d (p : Chazelle.Point) := σ * det (P.vtx (P.n - 1)) (P.vtx 0) p
    have dz : d q = 0 := by simp [d, Geometry.det_eq_zero_of_mem_segment hjQ]
    have nonnegative (k : Nat) (hk : k < P.n) : 0 ≤ d (P.vtx k) := by
      by_cases first : k = 0
      · simp [first, d]
      by_cases last : k = P.n - 1
      · simp [last, d]
      exact (side k (by omega) (by omega)).le
    have endpoint (k : Nat) (hk : k < P.n) (h : d (P.vtx k) = 0) :
        P.vtx k = P.vtx (P.n - 1) ∨ P.vtx k = P.vtx 0 := by
      by_cases first : k = 0
      · exact Or.inr (congrArg P.vtx first)
      by_cases last : k = P.n - 1
      · exact Or.inl (congrArg P.vtx last)
      exact ((side k (by omega) (by omega)).ne' h).elim
    obtain ⟨t, t₀, t₁, hq⟩ := Geometry.mem_segment_iff_lerp.mp hiQ
    rcases t₀.eq_or_lt with h | h
    · rw [← h, Geometry.lerp_zero] at hq
      exact ⟨Or.inl hq, hq ▸ endpoint i (by omega) (hq ▸ dz)⟩
    rcases t₁.eq_or_lt with h' | h'
    · rw [h', Geometry.lerp_one] at hq
      exact ⟨Or.inr hq, hq ▸ endpoint (i+1) hi (hq ▸ dz)⟩
    have affine : d q = (1-t) * d (P.vtx i) + t * d (P.vtx (i+1)) := by
      rw [hq]
      unfold d
      rw [Geometry.det_lerp]
      ring
    have strict : 0 < d q := by
      rw [affine]
      by_cases first : i = 0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (nonnegative i (by omega)))
          (mul_pos h (side (i+1) (by omega) (by omega)))
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (side i (by omega) hi))
          (mul_nonneg t₀ (nonnegative (i+1) hi))
    exact (strict.ne' dz).elim

/-- A chain that increases strictly in sweep order and stays strictly on one
side of its closing base is a simple monotone mountain. Both base endpoints
may have the same original height as other vertices on the chain. -/
theorem mountain_of_chain (P : Chazelle.Polygon) (hn : 3 ≤ P.n) (σ : ℝ)
    (ordered : ∀ i, i + 1 < P.n → ylexLT (P.vtx i) (P.vtx (i+1)))
    (side : ∀ i, 0 < i → i + 1 < P.n →
      0 < σ * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx i)) : IsMountain P := by
  have inc (i j : Nat) (hij : i < j) (hj : j < P.n) : ylexLT (P.vtx i) (P.vtx j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases next : i = j
      · exact next ▸ ordered j hj
      · exact ylexLT_trans (ih (by omega) (by omega)) (ordered j hj)
  refine ⟨⟨hn, ?_, ?_⟩, ordered⟩
  · intro i j hi hj eq
    rcases lt_trichotomy i j with h | h | h
    · exact (ylexLT_irrefl _ (eq ▸ inc i j h hj)).elim
    · exact h
    · exact (ylexLT_irrefl _ (eq ▸ inc j i h hi)).elim
  · intro i j hi hj ne
    ext q
    constructor
    · rintro ⟨h₁,h₂⟩
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact common_of_ordered P hn σ inc side lt hj h₁ h₂
      · exact And.symm (common_of_ordered P hn σ inc side lt hi h₂ h₁)
    · rintro ⟨h₁,h₂⟩
      constructor
      · rcases h₁ with rfl | rfl
        · exact Geometry.left_mem_segment _ _
        · exact Geometry.right_mem_segment _ _
      · rcases h₂ with rfl | rfl
        · exact Geometry.left_mem_segment _ _
        · exact Geometry.right_mem_segment _ _

end Seidel.HoleFinal
