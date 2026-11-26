import Seidel.IEEE.GuardedInput
import Seidel.IEEE.GuardedHistory
import Seidel.IEEE.IntervalAddModel
import Seidel.BarishBridge
import Seidel.ShearTransport
import Mathlib.Data.List.Forall2

namespace Seidel.IEEE.Binary64

/-- Original boundary order, with a certified sweep-coordinate box at each vertex ID. -/
structure GuardedSweep where
  points : Array (Point Float)
  boxes : Array Box
  lowest : Nat
  shear : Float

private def orderWord (f : Float) : UInt64 :=
  let sign : UInt64 := 0x8000000000000000
  let w := f.toBits
  if w == sign then sign else if w < sign then w ^^^ sign else ~~~w

-- Stable least-significant-bit partitions put x inside y. Both signs of zero
-- share a key. Only the permutation of vertex IDs is reordered.
private def radixOrder {α : Type} (bit : α → Nat → Bool) : Nat → List α → List α
  | 0, ids => ids
  | width + 1, ids =>
    let buckets := (radixOrder bit width ids).partition (bit · width)
    buckets.2 ++ buckets.1

private theorem mem_radixOrder {α : Type} (bit : α → Nat → Bool) (width : Nat)
    (ids : List α) (i : α) : i ∈ radixOrder bit width ids ↔ i ∈ ids := by
  induction width with
  | zero => rfl
  | succ width ih =>
    simp only [radixOrder, List.partition_eq_filter_filter, List.mem_append, List.mem_filter, ih,
      Function.comp_apply, Bool.not_eq_true']
    cases bit i width <;> simp

open private wordBit from Seidel.IEEE.GuardedInput

private def sweepOrder (points : Array (Point Float)) : List (Fin points.size) :=
  let words := points.map fun p => (orderWord p.x, orderWord p.y)
  radixOrder (fun i k =>
    let w := words[i.val]'(by simp [words])
    if k < 64 then wordBit w.1 k else wordBit w.2 (k - 64))
    128 (List.finRange points.size)

private theorem mem_sweepOrder (points : Array (Point Float)) (i : Fin points.size) :
    i ∈ sweepOrder points := (mem_radixOrder ..).mpr (List.mem_finRange i)

private def shearBox (ε : Option Float) (p : Point Float) : Option Box := do
  let b ← Box.point p
  match ε with
  | none => return b
  | some e =>
    let k ← Interval.point e
    let shift ← k.mul b.x
    let y ← b.y.add shift
    return ⟨b.x, y⟩

private noncomputable abbrev realPoint (e : Float) :=
  GuardedNode.sweepPoint Interval.modelValue (Interval.modelValue e)

private theorem shearBox_sound {ε : Option Float} {p : Point Float} {b : Box}
    (ran : shearBox ε p = some b) :
    b.Encloses Interval.modelValue (realPoint (ε.getD 0) p) := by
  obtain ⟨orig, hp, ran⟩ := Option.bind_eq_some_iff.mp ran
  have h := Box.point_sound (value := Interval.modelValue) hp
  cases ε with
  | none =>
    cases ran
    simpa [realPoint, GuardedNode.sweepPoint, Box.coords] using h
  | some e =>
    obtain ⟨k, hk, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨shift, hs, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨y, hy, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    exact ⟨h.1, Interval.add_sound Interval.nativeContract h.2
      (Interval.mul_sound Interval.nativeContract (Interval.point_sound hk) h.1 hs) hy⟩

private def adjacent {α : Type} (before : α → α → Bool) : List α → Bool
  | a :: b :: tail => before a b && adjacent before (b :: tail)
  | _ => true

private def before (points : Array (Point Float)) (boxes : Array Box)
    (i j : Fin points.size) : Bool :=
  guardedHeightLess points[i] points[j] == some true &&
    (do
      let a ← boxes[i.val]?
      let b ← boxes[j.val]?
      a.y.less b.y) == some true

private def trySweep (points : Array (Point Float)) (first : Fin points.size)
    (rest : List (Fin points.size)) (ε : Option Float) : Option GuardedSweep := do
  let bs ← points.toList.mapM (shearBox ε)
  let boxes := bs.toArray
  if adjacent (before points boxes) (first :: rest) then
    return ⟨points, boxes, first.val, ε.getD 0⟩
  else none

/-- Try exact input heights first, then a fixed set of positive binary64 shears.
A candidate is accepted only if every consecutive lexicographic pair has
strictly separated height intervals. -/
def prepareSweep (points : Array (Point Float)) : Option GuardedSweep :=
  if validGuardedInput points then
    match sweepOrder points with
    | [] => none
    | first :: rest =>
      [none, some 0.25, some (Float.ofBits 0x3f70000000000000),
       some (Float.ofBits 0x3ef0000000000000), some (Float.ofBits 0x3df0000000000000),
       some (Float.ofBits 0x3bf0000000000000), some (Float.ofBits 0x37f0000000000000),
       some (Float.ofBits 0x2ff0000000000000), some (Float.ofBits 0x1ff0000000000000)].findSome?
        (trySweep points first rest)
  else none

namespace GuardedSweep

/-- Real coordinates of the sweep, indexed in the original boundary order. -/
noncomputable def vertex (s : GuardedSweep) (i : Nat) : Point ℝ :=
  realPoint s.shear (s.points[i]?.getD ⟨0, 0⟩)

structure Valid (input : Array (Point Float)) (s : GuardedSweep) : Prop where
  points : s.points = input
  checked : validGuardedInput input = true
  size : s.boxes.size = input.size
  enclosed : ∀ {i : Nat} {b}, s.boxes[i]? = some b →
    b.Encloses Interval.modelValue (s.vertex i)
  height : ∀ {i j : Nat} {a b}, input[i]? = some a → input[j]? = some b →
    ((s.vertex i).y < (s.vertex j).y ↔ Interval.modelValue a.y < Interval.modelValue b.y ∨
      Interval.modelValue a.y = Interval.modelValue b.y ∧ Interval.modelValue a.x < Interval.modelValue b.x)
  distinct : ∀ {i j : Nat} {a b}, input[i]? = some a → input[j]? = some b →
    (s.vertex i).y = (s.vertex j).y → i = j
  lowest_lt : s.lowest < input.size
  lowest_le : ∀ {i : Nat}, i < input.size → (s.vertex s.lowest).y ≤ (s.vertex i).y

theorem Valid.coord {input : Array (Point Float)} {s : GuardedSweep} (h : Valid input s)
    {i p} (hp : input[i]? = some p) :
    s.vertex i = GuardedNode.sweepPoint Interval.modelValue (Interval.modelValue s.shear) p := by
  simp [vertex, h.points, hp]

/-- Original binary64 coordinates in boundary order, for the closed-polygon specification. -/
noncomputable def original (input : Array (Point Float)) : Chazelle.Polygon :=
  ⟨input.toList.map fun p => Barish.point (Box.coords Interval.modelValue p)⟩

namespace Valid

variable {input : Array (Point Float)} {s : GuardedSweep} (h : Valid input s)

/-- The successful height check supplies the distinct-height invariant of
the exact polygon used by the map and final stages. -/
noncomputable def polygon : Seidel.Polygon ℝ where
  vertices := input.map (realPoint s.shear)
  atLeastThree := by
    have checked := h.checked
    simp only [validGuardedInput, Bool.and_eq_true, decide_eq_true_eq] at checked
    simpa using checked.1.1
  heights := by
    intro i j same
    have hi : i.val < input.size := by simpa using i.isLt
    have hj : j.val < input.size := by simpa using j.isLt
    apply Fin.ext
    apply h.distinct (Array.getElem?_eq_getElem hi) (Array.getElem?_eq_getElem hj)
    rw [h.coord (Array.getElem?_eq_getElem hi), h.coord (Array.getElem?_eq_getElem hj)]
    simpa [realPoint] using same

@[simp] theorem polygon_size : h.polygon.vertices.size = input.size := by
  simp [polygon]

theorem polygon_vertex (i : h.polygon.Index) : h.polygon.vertex i = s.vertex i.val := by
  have bound : i.val < input.size := by simpa using i.isLt
  rw [h.coord (Array.getElem?_eq_getElem bound)]
  change (input.map (realPoint s.shear))[i.val] = _
  exact Array.getElem_map ..

theorem boxes_size : s.boxes.size = h.polygon.vertices.size := h.size.trans h.polygon_size.symm

theorem boxes_enclose (i : Nat) (hi : i < s.boxes.size) :
    Box.Encloses Interval.modelValue s.boxes[i] (h.polygon.vertices[i]'(h.boxes_size ▸ hi)) := by
  have bound : i < h.polygon.vertices.size := h.boxes_size ▸ hi
  rw [show h.polygon.vertices[i] = s.vertex i from h.polygon_vertex ⟨i, bound⟩]
  exact h.enclosed (Array.getElem?_eq_getElem hi)

/-- The geometric reference for this exact sweep is an affine shear of the
original polygon, with vertex IDs preserved. -/
theorem interpretedSweep :
    Barish.polygon h.polygon = Barish.shearPolygon (Interval.modelValue s.shear) (original input) := by
  apply congrArg Chazelle.Polygon.mk
  apply List.ext_getElem
  · simp [original, polygon]
  · intro i left right
    simp [polygon, Polygon.vertex, original]
    rfl

theorem polygon_simple (simple : (original input).Simple) : h.polygon.Simple := by
  apply Barish.simple_of_polygon
  rw [h.interpretedSweep]
  exact (Barish.shearPolygon_simple_iff _ _).mpr simple

end Valid
end GuardedSweep

private theorem mapped_boxes {points : List (Point Float)} {boxes : List Box} {ε : Option Float}
    (ran : points.mapM (shearBox ε) = some boxes) :
    List.Forall₂ (fun p b => b.Encloses Interval.modelValue (realPoint (ε.getD 0) p))
      points boxes := by
  induction points generalizing boxes with
  | nil => cases ran; constructor
  | cons p ps ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨b, hb, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨bs, hbs, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    exact .cons (shearBox_sound hb) (ih hbs)

private theorem adjacent_pairwise {α : Type} {r : α → α → Prop} {test : α → α → Bool}
    (sound : ∀ {a b}, test a b = true → r a b)
    (trans : ∀ {a b c}, r a b → r b c → r a c) :
    ∀ {xs}, adjacent test xs = true → xs.Pairwise r
  | [], _ => .nil
  | [_], _ => by simp
  | a :: b :: tail, ran => by
    obtain ⟨ab, tailOk⟩ := Bool.and_eq_true_iff.mp ran
    have ab := sound ab
    have pw := @adjacent_pairwise α r test sound trans (b :: tail) tailOk
    apply List.pairwise_cons.mpr
    refine ⟨?_, pw⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ab
    · exact trans ab ((List.pairwise_cons.mp pw).1 c hc)

private theorem pair_cases {α : Type} {r : α → α → Prop} {xs : List α}
    (pw : xs.Pairwise r) {i j : α} (hi : i ∈ xs) (hj : j ∈ xs) :
    i = j ∨ r i j ∨ r j i := by
  induction pw with
  | nil => contradiction
  | @cons a tail head _ ih =>
    by_cases ia : i = a
    · by_cases ja : j = a
      · exact .inl (ia.trans ja.symm)
      · exact .inr (.inl (ia ▸ head j ((List.mem_cons.mp hj).resolve_left ja)))
    · by_cases ja : j = a
      · exact .inr (.inr (ja ▸ head i ((List.mem_cons.mp hi).resolve_left ia)))
      · exact ih ((List.mem_cons.mp hi).resolve_left ia) ((List.mem_cons.mp hj).resolve_left ja)

private def LexBefore (a b : Point Float) : Prop :=
  Interval.modelValue a.y < Interval.modelValue b.y ∨
    Interval.modelValue a.y = Interval.modelValue b.y ∧ Interval.modelValue a.x < Interval.modelValue b.x

private theorem lex_trans {a b c : Point Float} (ab : LexBefore a b) (bc : LexBefore b c) :
    LexBefore a c := by
  rcases ab with h | ⟨h, hx⟩ <;> rcases bc with k | ⟨k, kx⟩
  · exact .inl (h.trans k)
  · exact .inl (h.trans_eq k)
  · exact .inl (h.trans_lt k)
  · exact .inr ⟨h.trans k, hx.trans kx⟩

private theorem lex_irrefl (a : Point Float) : ¬ LexBefore a a := by simp [LexBefore]

private theorem trySweep_sound (points : Array (Point Float)) (first : Fin points.size)
    (rest : List (Fin points.size)) (ε : Option Float) {s : GuardedSweep}
    (checked : validGuardedInput points = true)
    (covers : ∀ i : Fin points.size, i ∈ first :: rest)
    (ran : trySweep points first rest ε = some s) : s.Valid points := by
  obtain ⟨bs, mapped, ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · rename_i ordered
    cases ran
    let e := ε.getD 0
    let h (i : Fin points.size) := (realPoint e points[i]).y
    let r (i j : Fin points.size) := LexBefore points[i] points[j] ∧ h i < h j
    have enc := mapped_boxes mapped
    have sz : bs.toArray.size = points.size := by simpa using enc.length_eq.symm
    have box (i : Fin points.size) :
        (bs.toArray[i.val]'(sz.symm ▸ i.isLt)).Encloses Interval.modelValue (realPoint e points[i]) := by
      simpa [e] using enc.get (i := i.val) (by simp)
        (by simpa using (sz.symm ▸ i.isLt : i.val < bs.toArray.size))
    have pw : (first :: rest).Pairwise r := by
      apply adjacent_pairwise (test := before points bs.toArray) _ _ ordered
      · intro a b tested
        obtain ⟨hl, hy⟩ := Bool.and_eq_true_iff.mp tested
        have hl := beq_iff_eq.mp hl
        have hy := beq_iff_eq.mp hy
        simp only [Array.getElem?_eq_getElem (sz.symm ▸ a.isLt : a.val < bs.toArray.size),
          Array.getElem?_eq_getElem (sz.symm ▸ b.isLt : b.val < bs.toArray.size)] at hy
        exact ⟨(guardedHeightLess_sound Interval.nativeContract hl).mp rfl,
          (Interval.less_sound Interval.nativeContract (box a).2 (box b).2 hy).mp rfl⟩
      · intro a b c ab bc
        exact ⟨lex_trans ab.1 bc.1, ab.2.trans bc.2⟩
    have compare (i j : Fin points.size) := pair_cases pw (covers i) (covers j)
    let s : GuardedSweep := ⟨points, bs.toArray, first, e⟩
    have y (i : Fin points.size) : (s.vertex i.val).y = h i := by
      simp [s, h, GuardedSweep.vertex]
    refine ⟨rfl, checked, sz, ?_, ?_, ?_, first.isLt, ?_⟩
    · intro i b hb
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      have hi' : i < points.size := sz ▸ hi
      simpa [GuardedSweep.vertex, Array.getElem?_eq_getElem hi'] using box ⟨i, hi'⟩
    · intro i j a b ha hb
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp ha
      obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      let u : Fin points.size := ⟨i, hi⟩
      let v : Fin points.size := ⟨j, hj⟩
      change (s.vertex u.val).y < (s.vertex v.val).y ↔ LexBefore points[u] points[v]
      rw [y, y]
      rcases compare u v with eq | uv | vu
      · simp [eq, lex_irrefl]
      · exact iff_of_true uv.2 uv.1
      · exact iff_of_false vu.2.not_gt (fun uv => lex_irrefl _ (lex_trans uv vu.1))
    · intro i j a b ha hb eq
      obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp ha
      obtain ⟨hj, _⟩ := Array.getElem?_eq_some_iff.mp hb
      let u : Fin points.size := ⟨i, hi⟩
      let v : Fin points.size := ⟨j, hj⟩
      have same : h u = h v := (y u).symm.trans (eq.trans (y v))
      rcases compare u v with eq | uv | vu
      · exact congrArg Fin.val eq
      · exact (uv.2.ne same).elim
      · exact (vu.2.ne' same).elim
    · intro i hi
      let u : Fin points.size := ⟨i, hi⟩
      change (s.vertex first.val).y ≤ (s.vertex u.val).y
      rw [y, y]
      rcases List.mem_cons.mp (covers u) with same | inTail
      · rw [same]
      · exact ((List.pairwise_cons.mp pw).1 u inTail).2.le
  · contradiction

/-- Every successful preparation encloses the exact shear and realizes the
entire original lexicographic order with pairwise distinct sweep heights. -/
theorem prepareSweep_sound {points : Array (Point Float)} {s : GuardedSweep}
    (ran : prepareSweep points = some s) : s.Valid points := by
  unfold prepareSweep at ran
  split at ran
  · rename_i checked
    cases ordered : sweepOrder points with
    | nil => simp [ordered] at ran
    | cons first rest =>
      rw [ordered] at ran
      obtain ⟨e, _, ran⟩ := List.exists_of_findSome?_eq_some ran
      exact trySweep_sound points first rest e checked
        (fun i => ordered ▸ mem_sweepOrder points i) ran
  · contradiction

#guard (prepareSweep #[⟨0, -0.0⟩, ⟨1, 0⟩, ⟨0, 1⟩]).map GuardedSweep.lowest == some 0
#guard (prepareSweep #[⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩]).map GuardedSweep.lowest == some 2
#guard (prepareSweep #[⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩]).map GuardedSweep.shear == some 0
#guard (prepareSweep #[⟨0, 0⟩, ⟨1, 1⟩, ⟨-0.0, 0⟩]).isNone

end Seidel.IEEE.Binary64
