import Seidel.HeightPerturbation
import Seidel.Direction
import Mathlib.Tactic.FieldSimp

namespace Seidel.SymbolicWall

open PolygonInput (heightLex tilt)

variable {K : Type} [Field K] [LinearOrder K]

/-- Compare two field values, recording all three possible outcomes. -/
def order (x y : K) : Ordering :=
  if x < y then .lt else if y < x then .gt else .eq

private def orient (a b h : Point K) : K :=
  (b.x - a.x) * (h.y - a.y) - (b.y - a.y) * (h.x - a.x)

private def finishSign (value : K) (paid : Nat) : Ordering × Nat :=
  if value < 0 then (.lt, paid + 1)
  else if 0 < value then (.gt, paid + 2) else (.eq, paid + 2)

private theorem finishSign_spec (value : K) (paid : Nat) :
    (finishSign value paid).1 = order value 0 ∧ (finishSign value paid).2 ≤ paid + 2 := by
  unfold finishSign order
  split_ifs <;> simp

/-- Compare two lexicographically upward supporting lines at the wall
origin's sheared height, counting scalar arithmetic and comparisons.
The two orientation determinants use seven operations each. Forming a
coefficient uses two differences, two products, and a subtraction.
Testing whether the constant coefficient vanishes costs one comparison. -/
def compareAtWithCost (a b c d h : Point K) : Ordering × Nat :=
  let s := orient a b h
  let t := orient c d h
  let u := s * (d.y - c.y) - t * (b.y - a.y)
  let paid := 2 * 7 + 5 + 1
  if u = 0 then
    finishSign (s * (d.x - c.x) - t * (b.x - a.x)) (paid + 5)
  else finishSign u paid

/-- Compare the abscissae of the two lexicographically upward supports
`ab` and `cd` at the sheared height of the wall origin `h`. -/
def compareAt (a b c d h : Point K) : Ordering := (compareAtWithCost a b c d h).1

theorem compareAtWithCost_le (a b c d h : Point K) :
    (compareAtWithCost a b c d h).2 ≤ 27 := by
  unfold compareAtWithCost
  dsimp only
  split
  · exact (finishSign_spec _ _).2
  · exact ((finishSign_spec _ _).2).trans (by decide)

/-- Abscissa of the supporting line through the two sheared points at the
sheared wall origin's height. -/
def tiltedXAt (ε : K) (a b h : Point K) : K :=
  let p := tilt ε a
  let q := tilt ε b
  p.x + (q.x - p.x) * ((tilt ε h).y - p.y) / (q.y - p.y)

theorem tiltedXAt_eq_xAt (ε : K) (a b h : Point K) (asc : (tilt ε a).y < (tilt ε b).y) :
    tiltedXAt ε a b h = (Segment.mk (tilt ε a) (tilt ε b) asc).xAt (tilt ε h).y := rfl

variable [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem height_sub (ε : K) (a b : Point K) :
    (tilt ε b).y - (tilt ε a).y = (b.y - a.y) + ε * (b.x - a.x) := by
  simp only [tilt]
  ring

private theorem height_eventually {a b : Point K} (asc : heightLex a b) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ → (tilt ε a).y < (tilt ε b).y := by
  obtain ⟨δ, pos, above⟩ := affine_sign_eventually (b.y - a.y) (b.x - a.x)
  refine ⟨δ, pos, fun ε he small => ?_⟩
  rw [← sub_pos, height_sub, (above ε he small).1]
  rcases asc with h | ⟨h, h'⟩
  · exact Or.inl (sub_pos.mpr h)
  · exact Or.inr ⟨sub_eq_zero.mpr h.symm, sub_pos.mpr h'⟩

private theorem offset_mul_height (ε : K) (a b h : Point K) (asc : (tilt ε a).y < (tilt ε b).y) :
    (tiltedXAt ε a b h - h.x) * ((tilt ε b).y - (tilt ε a).y) = orient a b h := by
  have nonzero := (sub_pos.mpr asc).ne'
  unfold tiltedXAt
  dsimp only
  field_simp [nonzero]
  simp only [tilt, orient]
  ring

private theorem order_affine_eventually (u v : K) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ →
      order (u + ε * v) 0 = (if u = 0 then order v 0 else order u 0) := by
  obtain ⟨δ, pos, below⟩ := affine_sign_eventually u v
  refine ⟨δ, pos, fun ε he small => ?_⟩
  obtain ⟨positive, negative⟩ := below ε he small
  simp only [order, negative, positive]
  by_cases zero : u = 0 <;> simp [zero]

private theorem order_of_scaled_sub {x y scale numerator : K} (pos : 0 < scale)
    (cleared : (x - y) * scale = numerator) : order x y = order numerator 0 := by
  rw [← cleared]
  have negative : (x-y) * scale < 0 ↔ x < y := by
    calc
      _ ↔ (x-y) * scale < 0 * scale := by simp
      _ ↔ x-y < 0 := mul_lt_mul_iff_left₀ pos
      _ ↔ x < y := sub_neg
  have positive : 0 < (x-y) * scale ↔ y < x := by
    rw [mul_pos_iff_of_pos_right pos, sub_pos]
  simp [order, negative, positive]

/-- Every sufficiently small positive realisation of the shear makes the
executable comparison equal to the comparison of interpolated abscissae.
Both lines are oriented using the original lexicographic endpoint order.
The statement includes originally horizontal edges and equality of hits. -/
theorem compareAt_eventually {a b c d : Point K} (s : heightLex a b) (t : heightLex c d)
    (h : Point K) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ →
      compareAt a b c d h = order (tiltedXAt ε a b h) (tiltedXAt ε c d h) := by
  let u := orient a b h * (d.y - c.y) - orient c d h * (b.y - a.y)
  let v := orient a b h * (d.x - c.x) - orient c d h * (b.x - a.x)
  obtain ⟨rs, ps, hs⟩ := height_eventually s
  obtain ⟨rt, pt, ht⟩ := height_eventually t
  obtain ⟨r, p, signs⟩ := order_affine_eventually u v
  refine ⟨min (min rs rt) r, lt_min (lt_min ps pt) p, fun ε he small => ?_⟩
  obtain ⟨both, hr⟩ := lt_min_iff.mp small
  obtain ⟨smallS, smallT⟩ := lt_min_iff.mp both
  have as := hs ε he smallS
  have at' := ht ε he smallT
  let A := (tilt ε b).y - (tilt ε a).y
  let B := (tilt ε d).y - (tilt ε c).y
  have cleared : (tiltedXAt ε a b h - tiltedXAt ε c d h) * (A*B) = u + ε*v := by
    calc
      _ = ((tiltedXAt ε a b h - h.x)*A)*B - ((tiltedXAt ε c d h - h.x)*B)*A := by ring
      _ = orient a b h * B - orient c d h * A := by
        rw [show (tiltedXAt ε a b h - h.x)*A = _ from offset_mul_height ε a b h as,
          show (tiltedXAt ε c d h - h.x)*B = _ from offset_mul_height ε c d h at']
      _ = _ := by dsimp only [A, B, u, v]; rw [height_sub, height_sub]; ring
  rw [order_of_scaled_sub (mul_pos (sub_pos.mpr as) (sub_pos.mpr at')) cleared, signs ε he hr]
  unfold compareAt compareAtWithCost
  change (if u = 0 then finishSign v 25 else finishSign u 20).1 = _
  split <;> exact (finishSign_spec _ _).1

private def upward (a b : Point K) : Point K × Point K :=
  if a.y < b.y ∨ (a.y = b.y ∧ a.x < b.x) then (a,b) else (b,a)

/-- The same wall comparison for supports presented in arbitrary boundary order. -/
def compareEdgesAt (a b c d h : Point K) : Ordering :=
  let s := upward a b
  let t := upward c d
  compareAt s.1 s.2 t.1 t.2 h

/-- Allow three field comparisons per pair to put its endpoints in
lexicographic order, and charge the branch taken by the wall test. -/
def compareEdgesAtWithCost (a b c d h : Point K) : Ordering × Nat :=
  let s := upward a b
  let t := upward c d
  let result := compareAtWithCost s.1 s.2 t.1 t.2 h
  (result.1, 6 + result.2)

omit [IsStrictOrderedRing K] in
theorem compareEdgesAtWithCost_spec (a b c d h : Point K) :
    (compareEdgesAtWithCost a b c d h).1 = compareEdgesAt a b c d h ∧
      (compareEdgesAtWithCost a b c d h).2 ≤ 33 := by
  refine ⟨rfl, Nat.add_le_add_left (compareAtWithCost_le _ _ _ _ h) 6⟩

private theorem tiltedXAt_swap {ε : K} (a b h : Point K) (asc : (tilt ε a).y < (tilt ε b).y) :
    tiltedXAt ε a b h = tiltedXAt ε b a h := by
  unfold tiltedXAt
  dsimp only
  field_simp [sub_ne_zero.mpr asc.ne, sub_ne_zero.mpr asc.ne']
  ring

private theorem upward_spec {a b : Point K} (ne : a ≠ b) (h : Point K) :
    heightLex (upward a b).1 (upward a b).2 ∧ ∀ ε : K,
      (tilt ε (upward a b).1).y < (tilt ε (upward a b).2).y →
        tiltedXAt ε (upward a b).1 (upward a b).2 h = tiltedXAt ε a b h := by
  unfold upward
  split
  · exact ⟨by assumption, fun _ _ => rfl⟩
  · rename_i reverse
    refine ⟨?_, fun ε lt => tiltedXAt_swap b a h lt⟩
    rcases lt_trichotomy a.y b.y with low | eq | high
    · exact (reverse (Or.inl low)).elim
    · refine Or.inr ⟨eq.symm, ?_⟩
      rcases lt_trichotomy a.x b.x with left | same | right
      · exact (reverse (Or.inr ⟨eq, left⟩)).elim
      · exact (ne (by cases a; cases b; simp_all)).elim
      · exact right
    · exact Or.inl high

/-- The comparison is independent of the order in which each supporting
edge appears in the input. -/
theorem compareEdgesAt_eventually {a b c d : Point K} (s : a ≠ b) (t : c ≠ d) (h : Point K) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ →
      compareEdgesAt a b c d h = order (tiltedXAt ε a b h) (tiltedXAt ε c d h) := by
  obtain ⟨hs, sameS⟩ := upward_spec s h
  obtain ⟨ht, sameT⟩ := upward_spec t h
  obtain ⟨rs, ps, first⟩ := height_eventually hs
  obtain ⟨rt, pt, second⟩ := height_eventually ht
  obtain ⟨r, p, both⟩ := compareAt_eventually hs ht h
  refine ⟨min (min rs rt) r, lt_min (lt_min ps pt) p, fun ε he small => ?_⟩
  obtain ⟨smaller, hr⟩ := lt_min_iff.mp small
  obtain ⟨left, right⟩ := lt_min_iff.mp smaller
  unfold compareEdgesAt
  rw [both ε he hr, sameS ε (first ε he left), sameT ε (second ε he right)]

private theorem commonThreshold {ι : Type} (queries : List ι) (agrees : ι → K → Prop)
    (threshold : ∀ q ∈ queries, ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ → agrees q ε) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ → ∀ q ∈ queries, agrees q ε := by
  induction queries with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons first rest ih =>
    obtain ⟨head, head_pos, head_agrees⟩ := threshold first List.mem_cons_self
    obtain ⟨tail, tail_pos, tail_agrees⟩ :=
      ih (fun q hq => threshold q (List.mem_cons_of_mem _ hq))
    refine ⟨min head tail, lt_min head_pos tail_pos, fun ε pos small q hq => ?_⟩
    obtain ⟨head_small, tail_small⟩ := lt_min_iff.mp small
    rcases List.mem_cons.mp hq with rfl | mem
    · exact head_agrees ε pos head_small
    · exact tail_agrees ε pos tail_small q mem

/-- One positive threshold works for all wall origins and support pairs in
a finite input. Every smaller positive shear realizes every comparison. -/
theorem compareEdgesAt_uniform {n : Nat} (vertices : Fin n → Point K) (next : Fin n → Fin n)
    (distinct : ∀ i, vertices i ≠ vertices (next i)) :
    ∃ δ : K, 0 < δ ∧ ∀ ε : K, 0 < ε → ε < δ → ∀ i j h : Fin n,
      compareEdgesAt (vertices i) (vertices (next i)) (vertices j) (vertices (next j)) (vertices h) =
        order (tiltedXAt ε (vertices i) (vertices (next i)) (vertices h))
          (tiltedXAt ε (vertices j) (vertices (next j)) (vertices h)) := by
  let ids := List.finRange n
  let queries := ids.flatMap fun i => ids.flatMap fun j => ids.map fun h => (i, j, h)
  let agrees (q : Fin n × Fin n × Fin n) (ε : K) :=
    compareEdgesAt (vertices q.1) (vertices (next q.1)) (vertices q.2.1)
        (vertices (next q.2.1)) (vertices q.2.2) =
      order (tiltedXAt ε (vertices q.1) (vertices (next q.1)) (vertices q.2.2))
        (tiltedXAt ε (vertices q.2.1) (vertices (next q.2.1)) (vertices q.2.2))
  obtain ⟨δ, positive, spec⟩ := commonThreshold queries agrees
    (fun q _ => compareEdgesAt_eventually (distinct q.1) (distinct q.2.1) (vertices q.2.2))
  refine ⟨δ, positive, fun ε pos small i j h => spec ε pos small (i, j, h) ?_⟩
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩⟩⟩

end Seidel.SymbolicWall
