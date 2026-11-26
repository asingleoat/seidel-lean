import Seidel.HoleFinal
import Seidel.PolygonDomain

namespace Seidel.HoleFinal
open IEEE.Binary64
open Chazelle.Polygon (Triangle)
open Chazelle.EarClip (subPoly relabelList)
open private reverseWinding from Seidel.HoleFinal



/-- Closure of the nondegenerate mountain associated to an input edge.
A coincident base and opposite chain produce no two-dimensional face. -/
noncomputable def faceRegion (P : Chazelle.Polygon) (ids : Array Nat) : Set Chazelle.Point :=
  if ids.size = 2 then ∅ else (subPoly P ids.toList).filled

private def covered (P : Chazelle.Polygon) (ts : List Triangle) : Set Chazelle.Point :=
  {p | ∃ t ∈ ts, p ∈ P.triSet t}

private def conform (P : Chazelle.Polygon) (s t : Triangle) : Prop :=
  P.triSet s ∩ P.triSet t = convexHull ℝ (P.triVertices s ∩ P.triVertices t)

private def disjointTriangles (P : Chazelle.Polygon) (s t : Triangle) : Prop :=
  Disjoint (interior (P.triSet s)) (interior (P.triSet t))

private structure Mesh (P : Chazelle.Polygon) (ts : List Triangle)
    (region : Set Chazelle.Point) (count : Nat) : Prop where
  valid : ∀ t ∈ ts, P.validTriangle t
  size : ts.length = count
  covers : covered P ts = region
  disjoint : ts.Pairwise (disjointTriangles P)
  conforming : ts.Pairwise (conform P)

private theorem Mesh.subset {P ts region count} (m : Mesh P ts region count)
    {t : Triangle} (ht : t ∈ ts) : P.triSet t ⊆ region := fun _ h =>
  m.covers ▸ (show _ ∈ covered P ts from ⟨t, ht, h⟩)

private theorem empty_mesh (P : Chazelle.Polygon) : Mesh P [] ∅ 0 := by
  exact ⟨by simp, rfl, by ext; simp [covered], .nil, .nil⟩

private theorem original_local (p : Array (Point Float)) (ids : Array Nat) :
    GuardedSweep.original (localPoints p ids) = subPoly (GuardedSweep.original p) ids.toList := by
  unfold GuardedSweep.original localPoints subPoly
  congr 1
  simp only [Array.toList_map, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Chazelle.Polygon.vtx, List.getD_eq_getElem?_getD,
    List.getElem?_map, Array.getElem?_toList]
  cases p[i]? <;> simp [Barish.point, Box.coords]

private theorem lift_geometry (P : Chazelle.Polygon) (ids : Array Nat) (w : Ordering)
    (bounded : ∀ i ∈ ids.toList, i < P.n) {t : Triangle}
    (ht : (subPoly P ids.toList).validTriangle t) :
    P.validTriangle (liftTriangle ids w t) ∧
    P.triVertices (liftTriangle ids w t) = (subPoly P ids.toList).triVertices t := by
  let Q := subPoly P ids.toList
  have hw : Q.validTriangle (reverseWinding w t) := by
    by_cases lt : w = .lt
    · obtain ⟨a,b,c,d⟩ := ht
      exact ⟨by simpa [reverseWinding, lt, Q] using c, by simpa [reverseWinding, lt, Q] using b,
        by simpa [reverseWinding, lt, Q] using a,
        by simpa [reverseWinding, lt, Q, Chazelle.det] using
          (show Chazelle.det (Q.vtx t.2.2) (Q.vtx t.2.1) (Q.vtx t.1) ≠ 0 by
            rw [show Chazelle.det (Q.vtx t.2.2) (Q.vtx t.2.1) (Q.vtx t.1) =
              -Chazelle.det (Q.vtx t.1) (Q.vtx t.2.1) (Q.vtx t.2.2) by unfold Chazelle.det; ring]
            exact neg_ne_zero.mpr d)⟩
    · simpa [reverseWinding, lt] using ht
  have rel : liftTriangle ids w t = relabelList ids.toList (reverseWinding w t) := by
    simp [liftTriangle, relabelList, List.getD_eq_getElem?_getD]
  rw [rel]
  refine ⟨Chazelle.EarClip.validTriangle_relabelList P ids.toList bounded hw, ?_⟩
  rw [Chazelle.EarClip.triVertices_relabelList P ids.toList (by simpa only [Q, Chazelle.EarClip.n_subPoly] using And.intro hw.1 (And.intro hw.2.1 hw.2.2.1))]
  by_cases lt : w = .lt
  · ext x
    simp only [reverseWinding, lt, ↓reduceIte, Chazelle.Polygon.triVertices,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · simp [reverseWinding, lt]

private theorem finishChain_mesh (p : Array (Point Float)) (ids : Array Nat) {ts : List Triangle}
    (ran : finishChain p ids = some ts) :
    Mesh (GuardedSweep.original p) ts (faceRegion (GuardedSweep.original p) ids) (ids.size - 2) := by
  unfold finishChain at ran
  cases ok : ids.all (fun i => decide (i < p.size)) with
  | false => rw [ok] at ran; simp at ran
  | true =>
    rw [ok] at ran
    simp only [guard, ↓reduceIte, pure, bind, Option.bind_some] at ran
    by_cases size : ids.size = 2
    · rw [ite_eq_left size] at ran
      cases ran
      simpa [faceRegion, size] using empty_mesh (GuardedSweep.original p)
    · rw [ite_eq_right size] at ran
      obtain ⟨⟨w, ears⟩, h, out⟩ := Option.bind_eq_some_iff.mp ran
      cases out
      have tri := mountain_correct (localPoints p ids) h
      rw [original_local] at tri
      let P := GuardedSweep.original p
      let Q := subPoly P ids.toList
      have bounded : ∀ i ∈ ids.toList, i < P.n := by
        intro i hi
        have qb := Array.all_eq_true_iff_forall_mem.mp ok i (by simpa using hi)
        simpa [P, GuardedSweep.original, Chazelle.Polygon.n] using qb
      have vertices t (ht : t ∈ ears) := (lift_geometry P ids w bounded (tri.1 t ht)).2
      have sets t (ht : t ∈ ears) : P.triSet (liftTriangle ids w t) = Q.triSet t :=
        congrArg (convexHull ℝ) (vertices t ht)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact (lift_geometry P ids w bounded (tri.1 u hu)).1
      · have cnt := tri.2.1
        simp only [Chazelle.EarClip.n_subPoly, Array.length_toList] at cnt
        simp; omega
      · rw [faceRegion, ite_eq_right size, ← tri.2.2.1]
        ext x
        simp only [covered, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, hq⟩
          exact ⟨t, ht, sets t ht ▸ hq⟩
        · rintro ⟨t, ht, hq⟩
          exact ⟨_, ⟨t, ht, rfl⟩, (sets t ht).symm ▸ hq⟩
      · rw [List.pairwise_map]
        apply tri.2.2.2.1.imp_of_mem
        intro a b ha hb h
        change Disjoint (interior (P.triSet _)) (interior (P.triSet _))
        rwa [sets a ha, sets b hb]
      · rw [List.pairwise_map]
        apply tri.2.2.2.2.imp_of_mem
        intro a b ha hb h
        change P.triSet _ ∩ P.triSet _ = convexHull ℝ (P.triVertices _ ∩ P.triVertices _)
        rwa [sets a ha, sets b hb, vertices a ha, vertices b hb]

/-- Compatibility between distinct faces is stated solely with their closed
regions and the original vertices. It applies to any triangles supported
inside the two faces, independently of stack order or the chosen output. -/
def Compatible (P : Chazelle.Polygon) (a b : Array Nat) : Prop :=
  Disjoint (interior (faceRegion P a)) (interior (faceRegion P b)) ∧
  ∀ s t, P.validTriangle s → P.validTriangle t →
    P.triVertices s ⊆ {p | ∃ i ∈ a.toList, P.vtx i = p} →
    P.triVertices t ⊆ {p | ∃ i ∈ b.toList, P.vtx i = p} →
    P.triSet s ⊆ faceRegion P a → P.triSet t ⊆ faceRegion P b →
    P.triSet s ∩ P.triSet t = convexHull ℝ (P.triVertices s ∩ P.triVertices t)

private theorem lift_supported (P : Chazelle.Polygon) (ids : Array Nat) (w : Ordering)
    {t : Triangle} (ht : (subPoly P ids.toList).validTriangle t) :
    P.triVertices (liftTriangle ids w t) ⊆ {p | ∃ i ∈ ids.toList, P.vtx i = p} := by
  obtain ⟨ha,hb,hc,_⟩ := ht
  simp only [Chazelle.EarClip.n_subPoly, Array.length_toList] at ha hb hc
  have member (i : Nat) (hi : i < ids.size) :
      ∃ j ∈ ids.toList, P.vtx j = P.vtx (ids[i]?.getD 0) := by
    exact ⟨ids[i], by simp, by simp [hi]⟩
  intro q hq
  by_cases sign : w = .lt <;>
    simp only [liftTriangle, reverseWinding, sign, ↓reduceIte, Chazelle.Polygon.triVertices,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hq <;>
    rcases hq with rfl | rfl | rfl <;> first | exact member _ ha | exact member _ hb | exact member _ hc

private theorem finishChain_supported (p : Array (Point Float)) (ids : Array Nat) {ts : List Triangle}
    (ran : finishChain p ids = some ts) {t : Triangle} (ht : t ∈ ts) :
    (GuardedSweep.original p).triVertices t ⊆ {q | ∃ i ∈ ids.toList, (GuardedSweep.original p).vtx i = q} := by
  unfold finishChain at ran
  obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp ran
  split at run
  · cases run; simp at ht
  · obtain ⟨⟨w, ears⟩, executed, out⟩ := Option.bind_eq_some_iff.mp run
    cases out
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have tri := (mountain_correct _ executed).1 u hu
    rw [original_local] at tri
    exact lift_supported _ _ _ tri

def faceUnion (P : Chazelle.Polygon) (faces : List (Array Nat)) : Set Chazelle.Point :=
  {q | ∃ f ∈ faces, q ∈ faceRegion P f}

private theorem batch_data (p : Array (Point Float)) (faces : List (Array Nat))
    {chunks : List (List Triangle)} (ran : faces.mapM (finishChain p) = some chunks) :
    let P := GuardedSweep.original p
    covered P chunks.flatten = faceUnion P faces ∧
    chunks.flatten.length = (faces.map (fun f => f.size - 2)).sum ∧
    ∀ t ∈ chunks.flatten, P.validTriangle t ∧ ∃ f ∈ faces,
      P.triSet t ⊆ faceRegion P f ∧
      P.triVertices t ⊆ {q | ∃ i ∈ f.toList, P.vtx i = q} := by
  induction faces generalizing chunks with
  | nil =>
    cases ran
    simp [covered, faceUnion]
  | cons f fs ih =>
    simp only [List.mapM_cons] at ran
    obtain ⟨head, hh, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨tail, ht, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨c₂,n₂,m₂⟩ := ih ht
    have h₁ := finishChain_mesh p f hh
    simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]
    refine ⟨?_, congrArg₂ (· + ·) h₁.size n₂, ?_⟩
    · ext x
      change (∃ t ∈ head ++ tail.flatten, _) ↔ ∃ i ∈ f :: fs, _
      simp only [List.mem_append, List.mem_cons]
      have C₁ := Set.ext_iff.mp h₁.covers x
      have C₂ := Set.ext_iff.mp c₂ x
      simp only [covered, faceUnion, Set.mem_ofPred_eq] at C₁ C₂
      constructor
      · rintro ⟨t, hm, hx⟩
        rcases hm with h | h
        · exact ⟨f, Or.inl rfl, C₁.mp ⟨t, h, hx⟩⟩
        · obtain ⟨g,hg,hq⟩ := C₂.mp ⟨t, h, hx⟩
          exact ⟨g, Or.inr hg, hq⟩
      · rintro ⟨g, rfl | hg, hx⟩
        · obtain ⟨t, ht, hq⟩ := C₁.mpr hx
          exact ⟨t, Or.inl ht, hq⟩
        · obtain ⟨t, ht, hq⟩ := C₂.mpr ⟨g, hg, hx⟩
          exact ⟨t, Or.inr ht, hq⟩
    · intro t hm
      rcases List.mem_append.mp hm with h | h
      · exact ⟨h₁.valid t h, f, List.mem_cons_self, h₁.subset h, finishChain_supported p f hh h⟩
      · obtain ⟨valid, g, hg, incl⟩ := m₂ t h
        exact ⟨valid, g, List.mem_cons_of_mem _ hg, incl⟩

/-- The output covers precisely the union of the reconstructed mountain
faces and has their total triangle count, even on an arbitrary table. -/
theorem finish_covers (p : Array (Point Float)) (edges : Array (Nat × Nat))
    (table : Chazelle.Final.TrapTable) {faces : List (Array Nat)} {ts : List Triangle}
    (extracted : chains edges table = some faces) (ran : finish p edges table = some ts) :
    {q | ∃ t ∈ ts, q ∈ (GuardedSweep.original p).triSet t} = faceUnion (GuardedSweep.original p) faces ∧
    ts.length = (faces.map (fun f => f.size - 2)).sum ∧
    ∀ t ∈ ts, (GuardedSweep.original p).validTriangle t := by
  unfold finish at ran
  simp only [extracted, bind, Option.bind_some] at ran
  obtain ⟨pieces, computed, out⟩ := Option.bind_eq_some_iff.mp ran
  cases out
  obtain ⟨c,n,m⟩ := batch_data p faces computed
  exact ⟨c,n,fun t h => (m t h).1⟩

private theorem batch_pairwise (p : Array (Point Float)) (faces : List (Array Nat))
    {chunks : List (List Triangle)} (ran : faces.mapM (finishChain p) = some chunks)
    (compatible : faces.Pairwise (Compatible (GuardedSweep.original p))) :
    chunks.flatten.Pairwise (disjointTriangles (GuardedSweep.original p)) ∧
    chunks.flatten.Pairwise (conform (GuardedSweep.original p)) := by
  induction faces generalizing chunks with
  | nil => cases ran; simp
  | cons f fs ih =>
    simp only [List.mapM_cons] at ran
    obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b, hb, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨between, compat⟩ := List.pairwise_cons.mp compatible
    obtain ⟨restD, restC⟩ := ih hb compat
    have first := finishChain_mesh p f ha
    have members := (batch_data p fs hb).2.2
    simp only [List.flatten_cons, List.pairwise_append]
    have cross (u : Triangle) (hu : u ∈ a) (v : Triangle) (hv : v ∈ b.flatten) :
        disjointTriangles (GuardedSweep.original p) u v ∧ conform (GuardedSweep.original p) u v := by
      obtain ⟨valid,vf,mem,sub,supp⟩ := members v hv
      obtain ⟨d, c⟩ := between vf mem
      exact ⟨d.mono (interior_mono (first.subset hu)) (interior_mono sub),
        c u v (first.valid u hu) valid (finishChain_supported p f ha hu) supp (first.subset hu) sub⟩
    exact ⟨⟨first.disjoint, restD, fun u hu v hv => (cross u hu v hv).1⟩,
      ⟨first.conforming, restC, fun u hu v hv => (cross u hu v hv).2⟩⟩

/-- The partition conditions connecting the extracted chains to the geometry
and Euler count of the domain. All three fields precede triangulation. -/
structure Partition (domain : PolygonDomain) (faces : List (Array Nat)) : Prop where
  covers : faceUnion domain.indexedVertices faces = domain.filled
  count : (faces.map (fun f => f.size - 2)).sum + 2 = domain.vertices.length + 2 * domain.holes.length
  compatible : faces.Pairwise (Compatible domain.indexedVertices)

/-- Assemble the checked face triangulations into a conforming triangulation
of a multiply connected region whenever its trapezoid chains form a partition. -/
theorem finish_correct (p : Array (Point Float)) (domain : PolygonDomain)
    (coords : GuardedSweep.original p = domain.indexedVertices)
    (edges : Array (Nat × Nat)) (table : Chazelle.Final.TrapTable)
    {faces : List (Array Nat)} (extracted : chains edges table = some faces)
    (partition : Partition domain faces) {ts : List Triangle} (ran : finish p edges table = some ts) :
    domain.Triangulates ts := by
  obtain ⟨cover, count, valid⟩ := finish_covers p edges table extracted ran
  unfold finish at ran
  simp only [extracted, bind, Option.bind_some] at ran
  obtain ⟨pieces, computed, out⟩ := Option.bind_eq_some_iff.mp ran
  cases out
  have pairs := batch_pairwise p faces computed (coords.symm ▸ partition.compatible)
  rw [coords] at cover valid pairs
  exact ⟨valid, count ▸ partition.count, cover.trans partition.covers, pairs.1, pairs.2⟩

end Seidel.HoleFinal
