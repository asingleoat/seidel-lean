import Seidel.IEEE.GuardedDomain
import Seidel.IEEE.GuardedGraphRef
import Chazelle.Final.Transfer

namespace Seidel.IEEE.Binary64

open Chazelle.Mountain (ylexLE ylexLT ylexLE_refl ylexLE_of_ylexLT ylexLT_trichotomy orient)

namespace PolygonRings

@[simp] theorem points_toList (r : PolygonRings) :
    r.points.toList = r.outer.toList ++ r.holes.flatMap Array.toList := by
  obtain ⟨outer, holes⟩ := r
  change (holes.foldl (· ++ ·) outer).toList = outer.toList ++ holes.flatMap Array.toList
  induction holes generalizing outer with
  | nil => simp
  | cons a rest ih => simp [ih, List.append_assoc]

theorem model_vertices (r : PolygonRings) :
    r.model.vertices = (GuardedSweep.original r.points).vertices := by
  simp only [model, PolygonDomain.vertices, GuardedSweep.original, points_toList, List.map_append,
    List.flatMap_map]
  congr 1
  induction r.holes with
  | nil => rfl
  | cons a rest ih => simp only [List.flatMap_cons, List.map_append, ← ih]

end PolygonRings

namespace GuardedDomain

@[simp] theorem original_n (p : Array (Point Float)) : (GuardedSweep.original p).n = p.size := by
  simp [Chazelle.Polygon.n, GuardedSweep.original]

theorem original_vtx {p : Array (Point Float)} {i : Nat} {v : Point Float}
    (read : p[i]? = some v) :
    (GuardedSweep.original p).vtx i = Barish.point (Box.coords Interval.modelValue v) := by
  have own := Array.getElem?_eq_some_iff.mp read
  simp [Chazelle.Polygon.vtx, GuardedSweep.original, List.getD_eq_getElem?_getD,
    Array.getElem?_eq_getElem own.1, own.2]

private theorem le_trans {a b c : Chazelle.Point} (ab : ylexLE a b) (bc : ylexLE b c) :
    ylexLE a c := by
  rcases ab with h | ⟨he, h⟩ <;> rcases bc with g | ⟨ge, g⟩
  · exact Or.inl (h.trans g)
  · exact Or.inl (ge ▸ h)
  · exact Or.inl (he ▸ g)
  · exact Or.inr ⟨he.trans ge, h.trans g⟩

private theorem compared {p : Array (Point Float)} {i j : Nat} {b : Bool}
    (run : GuardedMap.heightLess p i j = some b) :
    b = true ↔ ylexLT ((GuardedSweep.original p).vtx i) ((GuardedSweep.original p).vtx j) := by
  obtain ⟨a, ha, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨v, hv, run⟩ := Option.bind_eq_some_iff.mp run
  rw [original_vtx ha, original_vtx hv]
  exact guardedHeightLess_sound Interval.nativeContract run

theorem minimum_sound {p : Array (Point Float)} {i : Nat}
    (nonempty : 0 < p.size) (run : minimum p = some i) :
    i < p.size ∧ ∀ j < p.size, ylexLE ((GuardedSweep.original p).vtx i) ((GuardedSweep.original p).vtx j) := by
  let v := (GuardedSweep.original p).vtx
  let step := fun low j => (GuardedMap.heightLess p j low).map fun b => if b then j else low
  have scan (xs : List Nat) (low : Nat) (inside : low < p.size) (bounded : ∀ j ∈ xs, j < p.size)
      (ran : xs.foldlM step low = some i) :
      i < p.size ∧ ylexLE (v i) (v low) ∧ ∀ j ∈ xs, ylexLE (v i) (v j) := by
    induction xs generalizing low with
    | nil =>
      cases ran
      exact ⟨inside, ylexLE_refl _, fun _ h => (List.not_mem_nil h).elim⟩
    | cons a xs ih =>
      obtain ⟨next, stepped, tail⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨b, tested, eq⟩ := Option.map_eq_some_iff.mp stepped
      have cmp := compared tested
      have inA := bounded a List.mem_cons_self
      have nextBounds : next < p.size ∧ ylexLE (v next) (v low) ∧ ylexLE (v next) (v a) := by
        cases b
        · subst next
          refine ⟨inside, ylexLE_refl _, ?_⟩
          rcases ylexLT_trichotomy (v a) (v low) with lt | same | gt
          · exact (Bool.false_ne_true (cmp.mpr lt)).elim
          · rw [same]
            exact ylexLE_refl _
          · exact ylexLE_of_ylexLT gt
        · subst next
          exact ⟨inA, ylexLE_of_ylexLT (cmp.mp rfl), ylexLE_refl _⟩
      obtain ⟨inI, first, rest⟩ := ih next nextBounds.1
        (fun j h => bounded j (List.mem_cons_of_mem _ h)) tail
      exact ⟨inI, le_trans first nextBounds.2.1, fun j hj =>
        (List.mem_cons.mp hj).elim (fun e => e ▸ le_trans first nextBounds.2.2) (rest j)⟩
  have same : (List.range p.size).foldlM step 0 = some i := run
  obtain ⟨bound, _, minima⟩ := scan (List.range p.size) 0 nonempty
    (fun _ h => List.mem_range.mp h) same
  exact ⟨bound, fun j h => minima j (List.mem_range.mpr h)⟩

private theorem next_mod (p : Array (Point Float)) {k : Nat} (hk : k < p.size) :
    GuardedMap.nextVertex p.size k = (k + 1) % p.size := by
  unfold GuardedMap.nextVertex
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  · have e : k + 1 = p.size := by omega
    rw [e, Nat.mod_self]

/-- The winding guard reports the orientation of the ring independently of
the other rings and without summing edge areas in floating point. -/
theorem winding_sound {p : Array (Point Float)} {o : Ordering}
    (simple : (GuardedSweep.original p).Simple) (run : winding p = some o) :
    orient (GuardedSweep.original p) = if o = .gt then 1 else -1 := by
  unfold winding at run
  split at run
  · contradiction
  · rename_i enough
    obtain ⟨k, low, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨a, ha, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨b, hb, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨c, hc, sign⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨bound, all⟩ := minimum_sound (by omega : 0 < p.size) low
    apply Chazelle.Final.orient_eq_of_ylexMin simple (k := k)
    · simpa using bound
    · simpa using all
    · rw [original_n, ← next_mod p bound, original_vtx ha, original_vtx hb, original_vtx hc]
      have what := guardedOrientation_sound Interval.nativeContract a b c sign
      rcases what with ⟨rfl, neg⟩ | ⟨rfl, pos⟩
      · simp [Chazelle.det, Barish.point, Box.coords]
        intro other
        nlinarith only [neg, other]
      · simp [Chazelle.det, Barish.point, Box.coords]
        intro other
        nlinarith only [pos, other]

open private appendRing from Seidel.IEEE.GuardedDomain

private def CyclicBlocks (successor : Array Nat) : Prop :=
  ∀ i < successor.size, ∃ off n, 3 ≤ n ∧ off ≤ i ∧ i < off + n ∧
    off + n ≤ successor.size ∧ ∀ j < n,
      successor[off+j]? = some (off + GuardedMap.nextVertex n j)

private theorem append_layout {state next : Array Nat × Array Bool} {p : Array (Point Float)} {outer : Bool}
    (old : CyclicBlocks state.1) (aligned : state.1.size = state.2.size)
    (run : appendRing state p outer = some next) :
      CyclicBlocks next.1 ∧ next.1.size = next.2.size ∧ next.1.size = state.1.size + p.size := by
  obtain ⟨sign, tested, run⟩ := Option.bind_eq_some_iff.mp run
  have three : 3 ≤ p.size := by
    unfold winding at tested
    split at tested
    · contradiction
    · omega
  let chunk := (List.range p.size).toArray.map fun i => state.1.size + GuardedMap.nextVertex p.size i
  have sz : chunk.size = p.size := by simp [chunk]
  cases run
  refine ⟨?_, by simp [aligned], by simp⟩
  change CyclicBlocks (state.1 ++ chunk)
  intro i bound
  simp only [Array.size_append, sz] at bound ⊢
  by_cases before : i < state.1.size
  · obtain ⟨off, n, three, h₁, h₂, endBound, reads⟩ := old i before
    refine ⟨off, n, three, h₁, h₂, by omega, fun j hj => ?_⟩
    rw [Array.getElem?_append_left (show off + j < state.1.size by omega)]
    exact reads j hj
  · refine ⟨state.1.size, p.size, three, by omega, bound, le_rfl, fun j hj => ?_⟩
    rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp [chunk, hj]

private theorem all_layouts {state out : Array Nat × Array Bool}
    (holes : List (Array (Point Float))) (old : CyclicBlocks state.1)
    (aligned : state.1.size = state.2.size)
    (run : holes.foldlM (fun state p => appendRing state p false) state = some out) :
    CyclicBlocks out.1 ∧ out.1.size = out.2.size ∧
      out.1.size = state.1.size + (holes.map Array.size).sum := by
  induction holes generalizing state with
  | nil =>
    cases run
    exact ⟨old, aligned, by simp⟩
  | cons p tail ih =>
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨withRing, aligned, size⟩ := append_layout old aligned first
    obtain ⟨all, finalAligned, finalSize⟩ := ih withRing aligned rest
    exact ⟨all, finalAligned, by simpa only [size, List.map_cons, List.sum_cons, Nat.add_assoc] using finalSize⟩

private theorem points_size (r : PolygonRings) : r.points.size = r.outer.size + (r.holes.map Array.size).sum := by
  obtain ⟨outer, holes⟩ := r
  change (holes.foldl (· ++ ·) outer).size = outer.size + (holes.map Array.size).sum
  induction holes generalizing outer with
  | nil => simp
  | cons h hs ih => simp [ih, Nat.add_assoc]

private theorem next_lt {n i : Nat} (hi : i < n) : GuardedMap.nextVertex n i < n := by
  unfold GuardedMap.nextVertex
  split <;> omega

private theorem next_ne {n i : Nat} (nn : 3 ≤ n) (hi : i < n) : GuardedMap.nextVertex n i ≠ i := by
  unfold GuardedMap.nextVertex
  split <;> omega

private theorem next_next_ne {n i : Nat} (nn : 3 ≤ n) (hi : i < n) :
    GuardedMap.nextVertex n (GuardedMap.nextVertex n i) ≠ i := by
  unfold GuardedMap.nextVertex
  split <;> split <;> omega

private def cycles_spec {p : Polygon ℝ} {successor : Array Nat} (blocks : CyclicBlocks successor)
    (size : successor.size = p.vertices.size) : GuardedMap.SuccessorSpec p successor := by
  have data (i : p.Index) : ∃ j, successor[i.val]? = some j ∧ j < p.vertices.size := by
    have hi : i.val < successor.size := size.symm ▸ i.isLt
    obtain ⟨off, n, three, lo, up, stop, read⟩ := blocks i.val hi
    have k : i.val - off < n := by omega
    have eq : off + (i.val - off) = i.val := by omega
    have nextInside := next_lt k
    exact ⟨_, eq ▸ read (i.val-off) k, by omega⟩
  let next (i : p.Index) : p.Index :=
    ⟨(successor[i.val]?).getD 0, by
      obtain ⟨j, h, hj⟩ := data i
      simpa [h] using hj⟩
  have sure (i : p.Index) : successor[i.val]? = some (next i).val := by
    obtain ⟨j, h, _⟩ := data i
    simp [next, h]
  refine ⟨next, sure, ?_, ?_⟩
  · intro i bad
    have hi : i.val < successor.size := size.symm ▸ i.isLt
    obtain ⟨off, n, three, lo, up, _, read⟩ := blocks i.val hi
    have eq : off + (i.val - off) = i.val := by omega
    have k : i.val - off < n := by omega
    have there : successor[i.val]? = some (off + GuardedMap.nextVertex n (i.val-off)) := by
      simpa only [eq] using read _ k
    have j := Option.some.inj (there.symm.trans (sure i))
    rw [bad] at j
    exact next_ne three k (by omega)
  · intro i bad
    have hi : i.val < successor.size := size.symm ▸ i.isLt
    obtain ⟨off, n, three, lo, up, _, read⟩ := blocks i.val hi
    have eq : off + (i.val - off) = i.val := by omega
    have k : i.val - off < n := by omega
    have there : successor[i.val]? = some (off + GuardedMap.nextVertex n (i.val-off)) := by
      simpa only [eq] using read _ k
    have j := Option.some.inj ((sure i).symm.trans there)
    have after : successor[(next i).val]? =
        some (off + GuardedMap.nextVertex n (GuardedMap.nextVertex n (i.val-off))) := by
      rw [j]
      exact read _ (next_lt k)
    have back := Option.some.inj (after.symm.trans (sure (next i)))
    rw [bad] at back
    exact next_next_ne three k (by omega)

/-- A successful domain preparation supplies a globally certified sweep
and the successor function of the individual boundary cycles. -/
theorem prepare_cycles {r : PolygonRings} {d : GuardedDomain} (run : prepare r = some d) :
    ∃ ready : d.sweep.Valid r.points, Nonempty (GuardedMap.SuccessorSpec ready.polygon d.successor) ∧
      d.interiorLeft.size = r.points.size ∧ d.holeCount = r.holes.length := by
  obtain ⟨s, swept, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨outer, compiled, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨out, extended, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  have empty : CyclicBlocks #[] := by simp [CyclicBlocks]
  obtain ⟨outerBlocks, aligned, size⟩ := append_layout empty rfl compiled
  obtain ⟨blocks, filled, fullSize⟩ := all_layouts r.holes outerBlocks aligned extended
  let ready := prepareSweep_sound swept
  have count : out.1.size = r.points.size := by simpa [points_size, size] using fullSize
  exact ⟨ready, ⟨cycles_spec blocks (count.trans ready.polygon_size.symm)⟩, filled.symm.trans count, rfl⟩

/-- Read a compiled edge in its original ring and recover the ring's
guarded winding, including the reversal of side for a hole. -/
structure RingEdge (p : Array (Point Float)) (outer : Bool) (source target : Point Float)
    (left : Bool) : Prop where
  edge : ∃ k, p[k]? = some source ∧ p[GuardedMap.nextVertex p.size k]? = some target
  side : ∃ sign, winding p = some sign ∧ left = ((sign == .gt) == outer)

private def Matches (points : Array (Point Float)) (state : Array Nat × Array Bool)
    (outer : Array (Point Float)) (holes : List (Array (Point Float))) : Prop :=
  state.1.size = points.size ∧ state.2.size = points.size ∧
  ∀ i < points.size, ∃ j a b left,
    state.1[i]? = some j ∧ state.2[i]? = some left ∧
    points[i]? = some a ∧ points[j]? = some b ∧
      (RingEdge outer true a b left ∨ ∃ h ∈ holes, RingEdge h false a b left)

private theorem matches_initial {p : Array (Point Float)} {state : Array Nat × Array Bool}
    (run : appendRing (#[], #[]) p true = some state) : Matches p state p [] := by
  obtain ⟨sign, hsign, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  refine ⟨by simp, by simp, fun i hi => ?_⟩
  let j := GuardedMap.nextVertex p.size i
  have hj : j < p.size := next_lt hi
  let a := p[i]
  let b := p[j]
  refine ⟨j, a, b, _, ?_, ?_, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj,
    Or.inl ⟨⟨i, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj⟩, ⟨sign, hsign, rfl⟩⟩⟩
  · simp [j, hi]
  · simp [hi]

private theorem matches_append {points ring outer : Array (Point Float)}
    {state out : Array Nat × Array Bool} {holes : List (Array (Point Float))}
    (matched : Matches points state outer holes) (run : appendRing state ring false = some out) :
    Matches (points ++ ring) out outer (holes ++ [ring]) := by
  obtain ⟨sign, hsign, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨sx, sy, reads⟩ := matched
  let edges := (List.range ring.size).toArray.map fun i => state.1.size + GuardedMap.nextVertex ring.size i
  let flags := Array.replicate ring.size ((sign == .gt) == false)
  cases run
  change Matches (points ++ ring) (state.1 ++ edges, state.2 ++ flags) outer (holes ++ [ring])
  refine ⟨by simp [sx, edges], by simp [sy, flags], fun i hi => ?_⟩
  by_cases hOld : i < points.size
  · obtain ⟨j, a, b, left, suc, side, ha, hb, hRing⟩ := reads i hOld
    have hj := (Array.getElem?_eq_some_iff.mp hb).1
    refine ⟨j, a, b, left, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [Array.getElem?_append_left (sx.symm ▸ hOld)]
    · rwa [Array.getElem?_append_left (sy.symm ▸ hOld)]
    · rwa [Array.getElem?_append_left hOld]
    · rwa [Array.getElem?_append_left hj]
    · rcases hRing with out | ⟨h, mem, ho⟩
      · exact Or.inl out
      · exact Or.inr ⟨h, List.mem_append_left _ mem, ho⟩
  · let k := i - points.size
    have hk : k < ring.size := by simp only [Array.size_append] at hi; omega
    let l := GuardedMap.nextVertex ring.size k
    have hl : l < ring.size := next_lt hk
    have eq : i = points.size + k := by dsimp [k]; omega
    refine ⟨points.size + l, ring[k], ring[l], _, ?_, ?_, ?_, ?_,
      Or.inr ⟨ring, by simp, ⟨⟨k, Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem hl⟩,
        ⟨sign, hsign, rfl⟩⟩⟩⟩
    · rw [Array.getElem?_append_right (by omega), sx]
      change edges[k]? = _
      simp [edges, hk, l, sx]
    · rw [Array.getElem?_append_right (by omega), sy]
      change flags[k]? = _
      simp [flags, hk]
    · rw [Array.getElem?_append_right (by omega)]
      exact Array.getElem?_eq_getElem hk
    · rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact Array.getElem?_eq_getElem hl

private theorem matches_fold {p outer : Array (Point Float)} {state out : Array Nat × Array Bool}
    {initial : List (Array (Point Float))} (tail : List (Array (Point Float)))
    (good : Matches p state outer initial)
    (run : tail.foldlM (fun st ring => appendRing st ring false) state = some out) :
    Matches (tail.foldl (· ++ ·) p) out outer (initial ++ tail) := by
  induction tail generalizing p state initial with
  | nil => cases run; simpa using good
  | cons ring tail ih =>
    obtain ⟨next, step, rest⟩ := Option.bind_eq_some_iff.mp run
    simpa [List.append_assoc] using ih (matches_append good step) rest

theorem prepare_edge {r : PolygonRings} {d : GuardedDomain} (run : prepare r = some d)
    {i : Nat} (hi : i < r.points.size) :
  ∃ j a b left, d.successor[i]? = some j ∧ d.interiorLeft[i]? = some left ∧
    r.points[i]? = some a ∧ r.points[j]? = some b ∧
      (RingEdge r.outer true a b left ∨ ∃ h ∈ r.holes, RingEdge h false a b left) := by
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨outer, init, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨out, done, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  have matched := matches_fold r.holes (matches_initial init) done
  simpa [PolygonRings.points] using matched.2.2 i hi

end GuardedDomain

end Seidel.IEEE.Binary64
