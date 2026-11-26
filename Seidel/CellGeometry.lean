import Seidel.Direction
import Mathlib.Algebra.Order.Field.Basic

namespace Seidel

def Point.blend {K : Type} [Ring K] (a b : Point K) (u : K) : Point K :=
  ⟨(1 - u) * a.x + u * b.x, (1 - u) * a.y + u * b.y⟩

private structure AffineForm (K : Type) where
  xCoeff : K
  yCoeff : K
  offset : K

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def AffineForm.eval {R : Type} [Ring R] (f : AffineForm R) (p : Point R) : R :=
  f.xCoeff * p.x + f.yCoeff * p.y + f.offset

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem AffineForm.eval_blend (f : AffineForm K) (a b : Point K) (u : K) :
    f.eval (a.blend b u) = (1 - u) * f.eval a + u * f.eval b := by
  simp only [eval, Point.blend]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem AffineForm.eval_advance (f : AffineForm K) (q d : Point K) (ε : K) :
    f.eval (q.advance d ε) = f.eval q + ε * (f.xCoeff * d.x + f.yCoeff * d.y) := by
  simp only [eval, Point.advance]
  ring

private def orientationForm {R : Type} [Ring R] [LT R] (s : Segment R) : AffineForm R :=
  ⟨-(s.upper.y - s.lower.y), s.upper.x - s.lower.x,
    (s.upper.y - s.lower.y) * s.lower.x - (s.upper.x - s.lower.x) * s.lower.y⟩

private def AffineForm.neg {R : Type} [Ring R] (f : AffineForm R) : AffineForm R :=
  ⟨-f.xCoeff, -f.yCoeff, -f.offset⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem AffineForm.eval_neg (f : AffineForm K) (q : Point K) :
    f.neg.eval q = -f.eval q := by
  simp only [neg, eval]
  ring

omit [IsStrictOrderedRing K] in
private theorem orientationForm_eval (s : Segment K) (q : Point K) :
    (orientationForm s).eval q = s.orient q := by
  simp only [orientationForm, AffineForm.eval, Segment.orient]
  ring

private def cellForms {R : Type} [Ring R] [LT R] (c : Trapezoid R) : List (AffineForm R) :=
  (c.bottom.toList.map fun p => ⟨0, 1, -p.y⟩) ++
    (c.top.toList.map fun p => ⟨0, -1, p.y⟩) ++
    (c.left.toList.map fun s => (orientationForm s).neg) ++
    (c.right.toList.map orientationForm)

private theorem positive_lower (p q : Point K) :
    0 < (AffineForm.mk 0 1 (-p.y)).eval q ↔ p.y < q.y := by
  simp [AffineForm.eval]

private theorem positive_upper (p q : Point K) :
    0 < (AffineForm.mk 0 (-1) p.y).eval q ↔ q.y < p.y := by
  simp [AffineForm.eval]

private theorem interior_iff_forms (c : Trapezoid K) (q : Point K) :
    c.Interior q ↔ ∀ f ∈ cellForms c, 0 < f.eval q := by
  rcases c with ⟨bottom, top, left, right⟩
  cases bottom <;> cases top <;> cases left <;> cases right <;>
    simp [Trapezoid.Interior, Trapezoid.OpenSlice, cellForms, positive_lower, positive_upper,
      AffineForm.eval_neg, orientationForm_eval, Segment.orient_pos_iff, Segment.orient_neg_iff]

/-- A point in the closed half-plane intersection on at least one finite facet. -/
def Trapezoid.OnFacet (c : Trapezoid K) (q : Point K) : Prop :=
  (∀ f ∈ cellForms c, 0 ≤ f.eval q) ∧ ∃ f ∈ cellForms c, f.eval q = 0

/-- All four bounds with weak inequalities. For a cell with nonempty interior
these give its closed trapezoid. -/
def Trapezoid.WeakInterior (c : Trapezoid K) (q : Point K) : Prop :=
  c.bottom.elim True (fun p => p.y ≤ q.y) ∧ c.top.elim True (fun p => q.y ≤ p.y) ∧
    c.left.elim True (fun s => s.xAt q.y ≤ q.x) ∧ c.right.elim True (fun s => q.x ≤ s.xAt q.y)

private theorem nonnegative_lower (p q : Point K) :
    0 ≤ (AffineForm.mk 0 1 (-p.y)).eval q ↔ p.y ≤ q.y := by
  simp [AffineForm.eval]

private theorem nonnegative_upper (p q : Point K) :
    0 ≤ (AffineForm.mk 0 (-1) p.y).eval q ↔ q.y ≤ p.y := by
  simp [AffineForm.eval]

private theorem weakInterior_iff_forms (c : Trapezoid K) (q : Point K) :
    c.WeakInterior q ↔ ∀ f ∈ cellForms c, 0 ≤ f.eval q := by
  have left (s : Segment K) : s.orient q ≤ 0 ↔ s.xAt q.y ≤ q.x := by
    rw [← not_lt, s.orient_pos_iff, not_lt]
  have right (s : Segment K) : 0 ≤ s.orient q ↔ q.x ≤ s.xAt q.y := by
    rw [← not_lt, s.orient_neg_iff, not_lt]
  rcases c with ⟨bottom, top, lo, hi⟩
  cases bottom <;> cases top <;> cases lo <;> cases hi <;>
    simp [Trapezoid.WeakInterior, cellForms, nonnegative_lower, nonnegative_upper,
      AffineForm.eval_neg, orientationForm_eval, left, right]

theorem Trapezoid.onFacet_iff (c : Trapezoid K) (q : Point K) :
    c.OnFacet q ↔ c.WeakInterior q ∧ ¬ c.Interior q := by
  rw [OnFacet, weakInterior_iff_forms, interior_iff_forms]
  constructor
  · rintro ⟨hall, f, hf, he⟩
    exact ⟨hall, fun h => (h f hf).ne' he⟩
  · rintro ⟨hall, hnot⟩
    push Not at hnot
    obtain ⟨f, hf, hnonpos⟩ := hnot
    exact ⟨hall, f, hf, le_antisymm hnonpos (hall f hf)⟩

theorem Trapezoid.weakInterior_of_interior (c : Trapezoid K) {q : Point K} (h : c.Interior q) :
    c.WeakInterior q := by
  rw [weakInterior_iff_forms]
  exact fun f hf => ((interior_iff_forms c q).mp h f hf).le

theorem Trapezoid.interior_blend_to_weak (c : Trapezoid K) {a b : Point K} {u : K}
    (ha : c.Interior a) (hb : c.WeakInterior b) (hu : 0 ≤ u) (hu' : u < 1) :
    c.Interior (a.blend b u) := by
  rw [interior_iff_forms] at ha ⊢
  rw [weakInterior_iff_forms] at hb
  intro f hf
  rw [AffineForm.eval_blend]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu') (ha f hf)) (mul_nonneg hu (hb f hf))

omit [IsStrictOrderedRing K] in
theorem Trapezoid.weakInterior_split (c : Trapezoid K) (p q : Point K) (hp : c.Interior p) :
    (WeakInterior { c with top := some p } q ↔ c.WeakInterior q ∧ q.y ≤ p.y) ∧
    (WeakInterior { c with bottom := some p } q ↔ c.WeakInterior q ∧ p.y ≤ q.y) := by
  rcases hp with ⟨bot, top, _⟩
  constructor
  · constructor
    · rintro ⟨qbot, h, qleft, qright⟩
      refine ⟨⟨qbot, ?_, qleft, qright⟩, h⟩
      cases ht : c.top with
      | none => trivial
      | some upper => exact h.trans (show p.y < upper.y by simpa [ht] using top).le
    · rintro ⟨⟨qbot, _, qleft, qright⟩, h⟩
      exact ⟨qbot, h, qleft, qright⟩
  · constructor
    · rintro ⟨h, qtop, qleft, qright⟩
      refine ⟨⟨?_, qtop, qleft, qright⟩, h⟩
      cases hb : c.bottom with
      | none => trivial
      | some lower => exact (show lower.y < p.y by simpa [hb] using bot).le.trans h
    · rintro ⟨⟨_, qtop, qleft, qright⟩, h⟩
      exact ⟨h, qtop, qleft, qright⟩

private theorem positive_forms_stay (fs : List (AffineForm K)) (q d : Point K)
    (h : ∀ f ∈ fs, 0 < f.eval q) :
    ∃ radius : K, 0 < radius ∧ ∀ ε : K, 0 < ε → ε < radius → ∀ f ∈ fs, 0 < f.eval (q.advance d ε) := by
  induction fs with
  | nil => exact ⟨1, zero_lt_one, fun _ _ _ _ hf => False.elim (List.not_mem_nil hf)⟩
  | cons head tail ih =>
    have hhead := h head List.mem_cons_self
    obtain ⟨first, hf, hForHead⟩ :=
      affine_sign_eventually (head.eval q) (head.xCoeff * d.x + head.yCoeff * d.y)
    obtain ⟨rest, hr, hForTail⟩ := ih fun f hm => h f (List.mem_cons_of_mem _ hm)
    refine ⟨min first rest, lt_min hf hr, fun ε hε hδ f hm => ?_⟩
    have ht := lt_min_iff.mp hδ
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [AffineForm.eval_advance]
      exact (hForHead ε hε ht.1).1.mpr (Or.inl hhead)
    · exact hForTail ε hε ht.2 f hm

/-- Test the interior along a short positive ray. At a tied half-plane test
the slope of its affine form determines which side the ray enters. -/
def Trapezoid.entersAlong {R : Type} [Ring R] [LinearOrder R] (c : Trapezoid R) (q d : Point R) : Bool :=
  (cellForms c).all fun f =>
    decide (0 < f.eval q ∨ (f.eval q = 0 ∧ 0 < f.xCoeff * d.x + f.yCoeff * d.y))

theorem Trapezoid.entersAlong_iff (c : Trapezoid K) (q d : Point K) :
    c.entersAlong q d = true ↔
      ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → c.Interior (q.advance d ε) := by
  let inside (f : AffineForm K) := 0 < f.eval q ∨ f.eval q = 0 ∧ 0 < f.xCoeff * d.x + f.yCoeff * d.y
  have sign (f : AffineForm K) : ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ →
      (0 < f.eval (q.advance d ε) ↔ inside f) := by
    obtain ⟨δ, hd, agreement⟩ := affine_sign_eventually (f.eval q) (f.xCoeff * d.x + f.yCoeff * d.y)
    exact ⟨δ, hd, fun ε he small => by rw [AffineForm.eval_advance]; exact (agreement ε he small).1⟩
  have test : c.entersAlong q d = true ↔ ∀ f ∈ cellForms c, inside f := by
    simp [Trapezoid.entersAlong, inside, List.all_eq_true]
  rw [test]
  constructor
  · intro sides
    have common (fs : List (AffineForm K)) :
        ∃ δ : K, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ∀ f ∈ fs,
          (0 < f.eval (q.advance d ε) ↔ inside f) := by
      induction fs with
      | nil => exact ⟨1, zero_lt_one, by simp⟩
      | cons head tail ih =>
        obtain ⟨a, ha, first⟩ := sign head
        obtain ⟨b, hb, rest⟩ := ih
        refine ⟨min a b, lt_min ha hb, fun ε he small f mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | later
        · exact first ε he (lt_min_iff.mp small).1
        · exact rest ε he (lt_min_iff.mp small).2 f later
    obtain ⟨r, hr, same⟩ := common (cellForms c)
    exact ⟨r, hr, fun ε he small => (interior_iff_forms _ _).mpr
      (fun f hf => (same ε he small f hf).mpr (sides f hf))⟩
  · rintro ⟨r, hr, enters⟩ f mem
    obtain ⟨δ, hd, same⟩ := sign f
    obtain ⟨ε, he, small⟩ := exists_between (lt_min hr hd)
    exact (same ε he (lt_min_iff.mp small).2).mp
      ((interior_iff_forms _ _).mp (enters ε he (lt_min_iff.mp small).1) f mem)

theorem Trapezoid.interior_stays_along (c : Trapezoid K) (q d : Point K) (h : c.Interior q) :
    ∃ radius : K, 0 < radius ∧ ∀ ε : K, 0 < ε → ε < radius → c.Interior (q.advance d ε) := by
  obtain ⟨radius, hp, hall⟩ := positive_forms_stay (cellForms c) q d ((interior_iff_forms c q).mp h)
  exact ⟨radius, hp, fun ε hε hδ => (interior_iff_forms c _).mpr (hall ε hε hδ)⟩

/-- The interior test of a fixed cell is constant on a sufficiently short
open ray, including when the base point is on its boundary. -/
theorem Trapezoid.interior_stable_along (c : Trapezoid K) (q d : Point K) :
    ∃ radius : K, 0 < radius ∧ ∀ ε τ : K, 0 < ε → ε < radius → 0 < τ → τ < radius →
      (c.Interior (q.advance d ε) ↔ c.Interior (q.advance d τ)) := by
  have stable (fs : List (AffineForm K)) :
      ∃ radius : K, 0 < radius ∧ ∀ ε τ : K, 0 < ε → ε < radius → 0 < τ → τ < radius →
        ∀ f ∈ fs, (0 < f.eval (q.advance d ε) ↔ 0 < f.eval (q.advance d τ)) := by
    induction fs with
    | nil => exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ h => (List.not_mem_nil h).elim⟩
    | cons f fs ih =>
      obtain ⟨r, hr, hf⟩ := affine_sign_eventually (f.eval q) (f.xCoeff * d.x + f.yCoeff * d.y)
      obtain ⟨t, ht, hfs⟩ := ih
      refine ⟨min r t, lt_min hr ht, fun ε τ he her hτ hτr g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · simp only [AffineForm.eval_advance]
        exact ((hf ε he (lt_min_iff.mp her).1).1).trans ((hf τ hτ (lt_min_iff.mp hτr).1).1).symm
      · exact hfs ε τ he (lt_min_iff.mp her).2 hτ (lt_min_iff.mp hτr).2 g hg
  obtain ⟨r, hr, hs⟩ := stable (cellForms c)
  refine ⟨r, hr, fun ε τ he her hτ hτr => ?_⟩
  simp only [interior_iff_forms]
  exact ⟨fun h f hf => (hs ε τ he her hτ hτr f hf).mp (h f hf),
    fun h f hf => (hs ε τ he her hτ hτr f hf).mpr (h f hf)⟩

/-- A ray entering a cell from a vertex or wall starts in its closed
trapezoid. This uses only field operations and order, including over ℚ. -/
theorem Trapezoid.weakInterior_of_ray (c : Trapezoid K) (q d : Point K) {radius : K}
    (hr : 0 < radius) (enters : ∀ ε : K, 0 < ε → ε < radius → c.Interior (q.advance d ε)) :
    c.WeakInterior q := by
  rw [weakInterior_iff_forms]
  intro f hf
  by_contra! negative
  obtain ⟨δ, hδ, stable⟩ := affine_sign_eventually (f.eval q) (f.xCoeff * d.x + f.yCoeff * d.y)
  let cap := min radius δ
  have cap_pos : 0 < cap := lt_min hr hδ
  have two_pos : (0 : K) < 2 := by simp
  let ε := cap / 2
  have eps_pos : 0 < ε := div_pos cap_pos two_pos
  have eps_lt : ε < cap := (div_lt_iff₀ two_pos).mpr (by
    rw [mul_two]
    exact lt_add_of_pos_right _ cap_pos)
  have inside := enters ε eps_pos (eps_lt.trans_le (min_le_left _ _))
  have pos := (interior_iff_forms c _).mp inside f hf
  have stillNeg := (stable ε eps_pos (eps_lt.trans_le (min_le_right _ _))).2.mpr (Or.inl negative)
  exact (not_lt_of_gt pos) (by rw [AffineForm.eval_advance]; exact stillNeg)

private theorem blend_pos {a b u : K} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 < (1 - u) * a + u * b := by
  rcases eq_or_lt_of_le hu' with rfl | hlt
  · simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) ha) (mul_nonneg hu hb.le)

/-- Strict interior is convex over the input field, including ℚ. -/
theorem Trapezoid.interior_blend (c : Trapezoid K) {a b : Point K} {u : K}
    (ha : c.Interior a) (hb : c.Interior b) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    c.Interior (a.blend b u) := by
  rw [interior_iff_forms] at ha hb ⊢
  intro f hf
  rw [AffineForm.eval_blend]
  exact blend_pos (ha f hf) (hb f hf) hu hu'

/-- The open segment between the two wall origins is interior when they
are in the closed cell and share no lateral facet. -/
theorem Trapezoid.interior_blend_wall_origins (c : Trapezoid K) {a b : Point K}
    (bottom : c.bottom = some a) (top : c.top = some b) (height : a.y < b.y)
    (ha : c.WeakInterior a) (hb : c.WeakInterior b)
    (left : c.left.elim True (fun s => s.xAt a.y < a.x ∨ s.xAt b.y < b.x))
    (right : c.right.elim True (fun s => a.x < s.xAt a.y ∨ b.x < s.xAt b.y))
    {u : K} (hu : 0 < u) (hu' : u < 1) : c.Interior (a.blend b u) := by
  have hasStrict (f : AffineForm K) (hf : f ∈ cellForms c) : 0 < f.eval a ∨ 0 < f.eval b := by
    simp only [cellForms, bottom, top, Option.toList, List.map_cons, List.map_nil, List.append_assoc] at hf
    rcases List.mem_append.mp hf with first | remaining
    · obtain rfl := List.mem_singleton.mp first
      exact Or.inr ((positive_lower a b).mpr height)
    · rcases List.mem_append.mp remaining with second | lateral
      · obtain rfl := List.mem_singleton.mp second
        exact Or.inl ((positive_upper b a).mpr height)
      · rcases List.mem_append.mp lateral with leftBound | rightBound
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp leftBound
          have key : c.left = some t := (Option.mem_toList (o := c.left)).mp ht
          simpa only [AffineForm.eval_neg, orientationForm_eval, neg_pos, Segment.orient_neg_iff]
            using (show t.xAt a.y < a.x ∨ t.xAt b.y < b.x by simpa [key] using left)
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp rightBound
          have key : c.right = some t := (Option.mem_toList (o := c.right)).mp ht
          simpa only [orientationForm_eval, Segment.orient_pos_iff]
            using (show a.x < t.xAt a.y ∨ b.x < t.xAt b.y by simpa [key] using right)
  apply (interior_iff_forms c _).mpr
  intro f hf
  have weakA := (weakInterior_iff_forms c a).mp ha f hf
  have weakB := (weakInterior_iff_forms c b).mp hb f hf
  have weight := sub_pos.mpr hu'
  rw [AffineForm.eval_blend]
  rcases hasStrict f hf with posA | posB
  · exact add_pos_of_pos_of_nonneg (mul_pos weight posA) (mul_nonneg hu.le weakB)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg weight.le weakA) (mul_pos hu posB)

/-- A segment from the interior to its complement meets a finite facet. -/
theorem Trapezoid.exists_facet_on_exit (c : Trapezoid K) {a b : Point K}
    (ha : c.Interior a) (hb : ¬ c.Interior b) :
    ∃ u : K, 0 < u ∧ u ≤ 1 ∧ c.OnFacet (a.blend b u) := by
  rw [interior_iff_forms] at ha hb
  push Not at hb
  let exit (f : AffineForm K) : K := f.eval a / (f.eval a - f.eval b)
  let roots := (cellForms c).filterMap fun f => if f.eval b ≤ 0 then some (exit f) else none
  have root_mem (u : K) : u ∈ roots ↔
      ∃ f ∈ cellForms c, f.eval b ≤ 0 ∧ u = exit f := by
    simp only [roots, List.mem_filterMap]
    constructor
    · rintro ⟨f, hf, hr⟩
      split at hr
      · exact ⟨f, hf, by assumption, (Option.some.inj hr).symm⟩
      · contradiction
    · rintro ⟨f, hf, hfb, rfl⟩
      exact ⟨f, hf, by simp [hfb]⟩
  have nonempty : roots ≠ [] := by
    obtain ⟨f, hf, hfb⟩ := hb
    have hm : exit f ∈ roots := (root_mem _).mpr ⟨f, hf, hfb, rfl⟩
    intro hnil
    simp [hnil] at hm
  obtain ⟨u, hmin⟩ : ∃ u, roots.min? = some u := by
    cases hroot : roots.min? with
    | none => exact False.elim (nonempty (List.min?_eq_none_iff.mp hroot))
    | some u => exact ⟨u, rfl⟩
  obtain ⟨hm, hle⟩ := List.min?_eq_some_iff.mp hmin
  obtain ⟨f, hf, hfb, rfl⟩ := (root_mem u).mp hm
  have denom (g : AffineForm K) (hg : g ∈ cellForms c) (hgb : g.eval b ≤ 0) :
      0 < g.eval a - g.eval b := sub_pos.mpr (hgb.trans_lt (ha g hg))
  have hu : 0 < exit f := div_pos (ha f hf) (denom f hf hfb)
  have hu' : exit f ≤ 1 := (div_le_iff₀ (denom f hf hfb)).mpr (by simpa using hfb)
  refine ⟨exit f, hu, hu', ?_, f, hf, ?_⟩
  · intro g hg
    rw [AffineForm.eval_blend]
    by_cases hgb : g.eval b ≤ 0
    · have hit : exit g ∈ roots := (root_mem _).mpr ⟨g, hg, hgb, rfl⟩
      have hprod : exit f * (g.eval a - g.eval b) ≤ g.eval a :=
        (le_div_iff₀ (denom g hg hgb)).mp (hle _ hit)
      calc
        0 ≤ g.eval a - exit f * (g.eval a - g.eval b) := sub_nonneg.mpr hprod
        _ = (1 - exit f) * g.eval a + exit f * g.eval b := by ring
    · exact (blend_pos (ha g hg) (lt_of_not_ge hgb) hu.le hu').le
  · have hprod : exit f * (f.eval a - f.eval b) = f.eval a :=
      div_mul_cancel₀ _ (denom f hf hfb).ne'
    rw [AffineForm.eval_blend]
    calc
      _ = f.eval a - exit f * (f.eval a - f.eval b) := by ring
      _ = 0 := by rw [hprod, sub_self]

end Seidel
