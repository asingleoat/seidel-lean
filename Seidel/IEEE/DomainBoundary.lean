import Seidel.IEEE.GuardedDomainRef
import Seidel.PolygonDomainCoverage
import Chazelle.Jordan.Winding

namespace Seidel.IEEE.Binary64

namespace PolygonRings

/-- Order all domain boundary edges with the filled region on the left.
Vertex indices address the concatenation of the exterior and interior rings. -/
def signedRing (offset : Nat) (vertices : Array (Point Float)) (outer : Bool) :
    Option (List (Nat × Nat)) := do
  let winding ← GuardedDomain.winding vertices
  return (List.range vertices.size).map fun i =>
    let a := offset + i
    let b := offset + GuardedMap.nextVertex vertices.size i
    if (winding == .gt) == outer then (a, b) else (b, a)

private def signedHoles (offset : Nat) :
    List (Array (Point Float)) → Option (List (Nat × Nat))
  | [] => some []
  | h :: hs => do
    let here ← signedRing offset h false
    let rest ← signedHoles (offset + h.size) hs
    return here ++ rest

def signedBoundary (rings : PolygonRings) : Option (List (Nat × Nat)) := do
  let outer ← signedRing 0 rings.outer true
  let holes ← signedHoles rings.outer.size rings.holes
  return outer ++ holes

end PolygonRings

namespace PolygonRings

open Chazelle.Jordan (windInd windSum)
open Chazelle.Mountain (orient)
open private next_mod from Seidel.IEEE.GuardedDomainRef

/-- The contribution of a directed edge list, evaluated at the flat vertices. -/
noncomputable def boundaryWind (p : Chazelle.Polygon) (es : List (Nat × Nat))
    (q : Chazelle.Point) : ℤ :=
  (es.map fun e => windInd q (p.vtx e.1) (p.vtx e.2)).sum

private theorem wind_append (p : Chazelle.Polygon) (a b : List (Nat × Nat)) (q : Chazelle.Point) :
    boundaryWind p (a ++ b) q = boundaryWind p a q + boundaryWind p b q := by
  simp [boundaryWind]

private theorem sum_range_eq {G : Type} [AddCommMonoid G] (f : Nat → G) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem read_prefix_ring (prior ring suffix : Array (Point Float)) {i : Nat}
    (hi : i < ring.size) :
    (GuardedSweep.original (prior ++ ring ++ suffix)).vtx (prior.size + i) =
      (GuardedSweep.original ring).vtx i := by
  have first : (prior ++ ring ++ suffix)[prior.size + i]? = some ring[i] := by
    rw [Array.getElem?_append_left (by simpa using Nat.add_lt_add_left hi prior.size),
      Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact Array.getElem?_eq_getElem hi
  exact (GuardedDomain.original_vtx first).trans
    (GuardedDomain.original_vtx (Array.getElem?_eq_getElem hi)).symm

private theorem signedRing_wind (prior ring suffix : Array (Point Float)) (q : Chazelle.Point)
    {outer : Bool} (simple : (GuardedSweep.original ring).Simple) {es : List (Nat × Nat)}
    (ran : signedRing prior.size ring outer = some es) :
    (boundaryWind (GuardedSweep.original (prior ++ ring ++ suffix)) es q : ℝ) =
      (if outer then 1 else -1) * orient (GuardedSweep.original ring) *
        (windSum (GuardedSweep.original ring) q : ℝ) := by
  obtain ⟨w, tested, emitted⟩ := Option.bind_eq_some_iff.mp ran
  cases emitted
  have turn := GuardedDomain.winding_sound simple tested
  let p := GuardedSweep.original ring
  let fp := GuardedSweep.original (prior ++ ring ++ suffix)
  have formula : boundaryWind fp
      ((List.range ring.size).map fun i =>
        if (w == .gt) == outer then (prior.size+i, prior.size+GuardedMap.nextVertex ring.size i)
        else (prior.size+GuardedMap.nextVertex ring.size i, prior.size+i)) q =
      (if (w == .gt) == outer then (1 : ℤ) else -1) * windSum p q := by
    unfold boundaryWind
    rw [List.map_map, sum_range_eq]
    unfold windSum
    rw [GuardedDomain.original_n]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i mem
    have hi := Finset.mem_range.mp mem
    have hj : GuardedMap.nextVertex ring.size i < ring.size := by
      rw [next_mod ring hi]
      exact Nat.mod_lt _ (by omega)
    have atI := read_prefix_ring prior ring suffix hi
    have atJ := read_prefix_ring prior ring suffix hj
    have nxt : GuardedMap.nextVertex ring.size i = (i+1)%p.n := by
      rw [GuardedDomain.original_n, next_mod ring hi]
    by_cases forwards : ((w == .gt) == outer) = true
    · simp only [Function.comp_apply, forwards, ite_true, one_mul]
      rw [show fp.vtx (prior.size+i) = p.vtx i from atI,
        show fp.vtx (prior.size+GuardedMap.nextVertex ring.size i) =
          p.vtx (GuardedMap.nextVertex ring.size i) from atJ, nxt]
      rw [show p.n = ring.size from GuardedDomain.original_n ring]
    · simp only [Function.comp_apply, forwards, Bool.false_eq_true, ite_false, neg_mul, one_mul]
      rw [show fp.vtx (prior.size+i) = p.vtx i from atI,
        show fp.vtx (prior.size+GuardedMap.nextVertex ring.size i) =
          p.vtx (GuardedMap.nextVertex ring.size i) from atJ, nxt,
        Chazelle.Jordan.windInd_swap q (p.vtx i) (p.vtx ((i+1)%p.n))]
      rw [show p.n = ring.size from GuardedDomain.original_n ring]
  change (boundaryWind fp _ q : ℝ) = _
  rw [formula, Int.cast_mul, turn]
  cases outer <;> cases w <;> simp [p]

private theorem fold_prefix (prior : Array (Point Float)) (ps : List (Array (Point Float))) :
    ps.foldl (· ++ ·) prior = prior ++ ps.foldl (· ++ ·) #[] := by
  induction ps generalizing prior with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, Array.empty_append]
    rw [ih (prior ++ p), ih p, Array.append_assoc]

private theorem signedHoles_wind (prior : Array (Point Float))
    (ps : List (Array (Point Float))) (q : Chazelle.Point)
    (simple : ∀ p ∈ ps, (GuardedSweep.original p).Simple) {es : List (Nat × Nat)}
    (ran : signedHoles prior.size ps = some es) :
    (boundaryWind (GuardedSweep.original (ps.foldl (· ++ ·) prior)) es q : ℝ) =
      -((ps.map fun p => orient (GuardedSweep.original p) *
        (windSum (GuardedSweep.original p) q : ℝ)).sum) := by
  induction ps generalizing prior es with
  | nil =>
    cases ran
    simp [boundaryWind]
  | cons p ps ih =>
    obtain ⟨front, first, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨rest, tail, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    have hTail := ih (prior ++ p) (fun r hr => simple r (List.mem_cons_of_mem _ hr))
      (by simpa only [Array.size_append] using tail)
    have firstWind := signedRing_wind prior p (ps.foldl (· ++ ·) #[]) q
      (simple p List.mem_cons_self) first
    rw [← fold_prefix] at firstWind
    simp only [List.foldl_cons, wind_append, Int.cast_add, firstWind, hTail, List.map_cons, List.sum_cons,
      Bool.false_eq_true, ite_false]
    ring

/-- The oriented edge list has the winding of the outer ring minus the
winding of the holes, with every ring's winding normalized to its interior. -/
theorem signedBoundary_wind (rings : PolygonRings) (valid : rings.model.Valid)
    {es : List (Nat × Nat)} (ran : rings.signedBoundary = some es) (q : Chazelle.Point) :
    (boundaryWind rings.model.indexedVertices es q : ℝ) =
      orient rings.model.outer * (windSum rings.model.outer q : ℝ) -
        ((rings.model.holes.map fun hole => orient hole * (windSum hole q : ℝ)).sum) := by
  obtain ⟨outer, hOuter, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨holes, hHoles, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  have first := signedRing_wind #[] rings.outer (rings.holes.foldl (· ++ ·) #[]) q valid.1 hOuter
  simp only [Array.empty_append, ← fold_prefix, ite_true, one_mul] at first
  have rest := signedHoles_wind rings.outer rings.holes q
    (fun p mem => (valid.2.1 _ (List.mem_map_of_mem (f := GuardedSweep.original) mem)).1) hHoles
  have coords : rings.model.indexedVertices = GuardedSweep.original rings.points :=
    congrArg Chazelle.Polygon.mk rings.model_vertices
  rw [coords, wind_append, Int.cast_add]
  simp only [points]
  rw [first, rest]
  simp [PolygonRings.model, List.map_map, sub_eq_add_neg, Function.comp_def]

private theorem signedRing_geometry (prior ring suffix : Array (Point Float)) {outer : Bool}
    {es : List (Nat × Nat)} (ran : signedRing prior.size ring outer = some es)
    {a b : Nat} (mem : (a,b) ∈ es) :
    let P := GuardedSweep.original (prior ++ ring ++ suffix)
    let R := GuardedSweep.original ring
    ∃ i < R.n, Chazelle.segment (P.vtx a) (P.vtx b) = R.edge i ∧
      ((P.vtx a = R.vtx i ∧ P.vtx b = R.vtx ((i+1)%R.n)) ∨
       (P.vtx b = R.vtx i ∧ P.vtx a = R.vtx ((i+1)%R.n))) := by
  obtain ⟨w, _, emitted⟩ := Option.bind_eq_some_iff.mp ran
  cases emitted
  obtain ⟨i, hi, equal⟩ := List.mem_map.mp mem
  have base : i < ring.size := List.mem_range.mp hi
  have hj : GuardedMap.nextVertex ring.size i < ring.size := by
    rw [next_mod ring base]
    exact Nat.mod_lt _ (by omega)
  let R := GuardedSweep.original ring
  have a₀ := read_prefix_ring prior ring suffix base
  have atNext := read_prefix_ring prior ring suffix hj
  have j : (i+1)%R.n = GuardedMap.nextVertex ring.size i := by
    rw [GuardedDomain.original_n, next_mod ring base]
  refine ⟨i, by simpa using base, ?_⟩
  dsimp only [R] at j
  dsimp only at equal ⊢
  split_ifs at equal with forward
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    rw [Chazelle.Polygon.edge, j, a₀, atNext]
    exact ⟨rfl, Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    rw [Chazelle.Polygon.edge, j, a₀, atNext, Chazelle.Geometry.segment_comm]
    exact ⟨rfl, Or.inr ⟨rfl,rfl⟩⟩

private theorem signedHoles_geometry (prior : Array (Point Float))
    (ps : List (Array (Point Float))) {es : List (Nat × Nat)}
    (ran : signedHoles prior.size ps = some es) {a b : Nat} (mem : (a,b) ∈ es) :
    let P := GuardedSweep.original (ps.foldl (· ++ ·) prior)
    ∃ R ∈ ps.map GuardedSweep.original, ∃ i < R.n,
      Chazelle.segment (P.vtx a) (P.vtx b) = R.edge i ∧
      ((P.vtx a = R.vtx i ∧ P.vtx b = R.vtx ((i+1)%R.n)) ∨
       (P.vtx b = R.vtx i ∧ P.vtx a = R.vtx ((i+1)%R.n))) := by
  induction ps generalizing prior es with
  | nil => cases ran; cases mem
  | cons p ps ih =>
    obtain ⟨front, first, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨rest, tail, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    rcases List.mem_append.mp mem with inFirst | inRest
    · have h := signedRing_geometry prior p (ps.foldl (· ++ ·) #[]) first inFirst
      dsimp only at h
      rw [← fold_prefix] at h
      exact ⟨GuardedSweep.original p, by simp, h⟩
    · obtain ⟨ring, hr, h⟩ := ih (prior ++ p) (by simpa only [Array.size_append] using tail) inRest
      exact ⟨ring, List.mem_cons_of_mem _ hr, h⟩

theorem signedBoundary_no_foreign (rings : PolygonRings) (valid : rings.model.Valid)
    {es : List (Nat × Nat)} (ran : rings.signedBoundary = some es)
    (a b : Nat) (mem : (a,b) ∈ es) (i : Nat) (hi : i < rings.model.indexedVertices.n)
    (on : rings.model.indexedVertices.vtx i ∈
      Chazelle.segment (rings.model.indexedVertices.vtx a) (rings.model.indexedVertices.vtx b)) :
    rings.model.indexedVertices.vtx i = rings.model.indexedVertices.vtx a ∨
    rings.model.indexedVertices.vtx i = rings.model.indexedVertices.vtx b := by
  obtain ⟨outer, hOuter, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨holes, hHoles, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases ran
  let P := rings.model.indexedVertices
  have coords : P = GuardedSweep.original rings.points := congrArg Chazelle.Polygon.mk rings.model_vertices
  have isRing : ∃ R, (R = rings.model.outer ∨ R ∈ rings.model.holes) ∧ ∃ k < R.n,
      Chazelle.segment (P.vtx a) (P.vtx b) = R.edge k ∧
      ((P.vtx a = R.vtx k ∧ P.vtx b = R.vtx ((k+1)%R.n)) ∨
       (P.vtx b = R.vtx k ∧ P.vtx a = R.vtx ((k+1)%R.n))) := by
    rw [coords]
    rcases List.mem_append.mp mem with atOuter | atHole
    · have h := signedRing_geometry #[] rings.outer (rings.holes.foldl (· ++ ·) #[]) hOuter atOuter
      dsimp only at h
      simp only [Array.empty_append, ← fold_prefix] at h
      exact ⟨rings.model.outer, Or.inl rfl, h⟩
    · obtain ⟨R, hr, data⟩ := signedHoles_geometry rings.outer rings.holes hHoles atHole
      exact ⟨R, Or.inr hr, data⟩
  obtain ⟨R, member, j, fit, segment, ends⟩ := isRing
  change P.vtx i ∈ Chazelle.segment (P.vtx a) (P.vtx b) at on
  rw [segment] at on
  have vertices := PolygonDomain.eq_endpoint_of_vertex_mem_edge valid hi member fit on
  rcases ends with ⟨start, stop⟩ | ⟨start, stop⟩
  · rwa [start, stop]
  · rw [start, stop]
    exact vertices.symm

end PolygonRings

end Seidel.IEEE.Binary64
