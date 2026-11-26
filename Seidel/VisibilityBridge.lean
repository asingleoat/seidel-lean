import Seidel.BarishBridge
import Seidel.PolygonCells
import Chazelle.Final.Interface

namespace Chazelle.Visibility

open Set

/-- The strict blocker definition of an extension, using the ray parameter. -/
def VertexExtension (P : Polygon) (q : Point) : Prop :=
  ∃ i < P.n, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ d : ℝ, 0 < d ∧
    rayPt (P.vtx i) σ d = q ∧
    ∀ t, 0 < t → t < d → rayPt (P.vtx i) σ t ∉ P.boundary

theorem chordUnion_iff_extension {P : Polygon} (hP : P.Simple) {q : Point}
    (inside : q ∈ P.filled \ P.boundary) : q ∈ chordUnion P ↔ VertexExtension P q := by
  constructor
  · rintro ⟨S, ⟨i, σ, hi, hσ, hdir, rfl⟩, hq⟩
    rw [chordSet_eq_image hP hi hdir] at hq
    obtain ⟨d, hd, rfl⟩ := hq
    have pos : 0 < d := by
      refine lt_of_le_of_ne hd.1 ?_
      rintro rfl
      exact inside.2 (by simpa [rayPt] using
        (show P.vtx i ∈ P.boundary from ⟨i, hi, Geometry.left_mem_segment _ _⟩))
    exact ⟨i, hi, σ, hσ, d, pos, rfl, fun t ht htd =>
      ((chord_spec hP hi hdir).2.2 t ht (htd.trans_le hd.2)).2⟩
  · rintro ⟨i, hi, σ, hσ, d, hd, rfl, clear⟩
    have noBoundary : ∀ t ∈ Ioc 0 d, rayPt (P.vtx i) σ t ∉ P.boundary := by
      intro t ht
      rcases ht.2.lt_or_eq with lt | rfl
      · exact clear t ht.1 lt
      · exact inside.2
    have filled := rayPt_mem_interior_of_isPreconnected hP isPreconnected_Ioc noBoundary
      (show d ∈ Ioc 0 d from ⟨hd, le_rfl⟩) inside
    exact rayPt_mem_chordUnion hP hi hσ hd (fun t ht ht' => filled t ⟨ht, ht'.le⟩)

end Chazelle.Visibility

namespace Seidel.Barish

open Chazelle.Visibility

private theorem extension_iff_clear (P : Polygon ℝ) (p q : Seidel.Point ℝ) :
    OnExtension P.edges p q ↔ q.y = p.y ∧
      ∀ x, StrictlyBetween p.x q.x x → ¬ P.Boundary ⟨x, p.y⟩ := by
  constructor
  · rintro ⟨level, clear⟩
    refine ⟨level, ?_⟩
    rintro x between ⟨t, mem, lo, hi, eq⟩
    exact clear ⟨t, mem, ⟨lo, hi⟩, eq ▸ between⟩
  · rintro ⟨level, clear⟩
    refine ⟨level, ?_⟩
    rintro ⟨t, mem, span, between⟩
    exact clear _ between ⟨t, mem, span.1, span.2, rfl⟩

private theorem clearRay (P : Polygon ℝ) (q : Seidel.Point ℝ) (i : P.Index)
    (away : ¬ P.Boundary q) :
    OnExtension P.edges (P.vertex i) q ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ d : ℝ, 0 < d ∧
        rayPt ((polygon P).vtx i.val) σ d = point q ∧
        ∀ t, 0 < t → t < d → rayPt ((polygon P).vtx i.val) σ t ∉ (polygon P).boundary := by
  rw [extension_iff_clear, vtx]
  let p := P.vertex i
  have pOn : P.Boundary p := ⟨P.edge i, List.mem_ofFn.mpr ⟨i, rfl⟩,
    (P.edge i).onSegment_at_endpoint ((P.edge_endpoints i p).mpr (Or.inl rfl))⟩
  constructor
  · rintro ⟨level, clear⟩
    change q.y = p.y at level
    have ne : p.x ≠ q.x := by
      intro eq
      have same : p = q := point_injective (Prod.ext eq level.symm)
      exact away (same ▸ pOn)
    rcases lt_or_gt_of_ne ne with right | left
    · refine ⟨1, Or.inl rfl, q.x - p.x, sub_pos.mpr right, ?_, ?_⟩
      · apply Prod.ext <;> simp [rayPt, point, ← level, p]
      · intro t ht cap hit
        change (p.x + 1 * t, p.y) ∈ (polygon P).boundary at hit
        exact clear _ (Or.inl ⟨by change p.x < p.x + 1*t; linarith,
          by change p.x + 1*t < q.x; linarith⟩) ((boundary_iff P ⟨_,_⟩).mpr hit)
    · refine ⟨-1, Or.inr rfl, p.x - q.x, sub_pos.mpr left, ?_, ?_⟩
      · apply Prod.ext <;> simp [rayPt, point, ← level, p]
      · intro t ht cap hit
        change (p.x + -1 * t, p.y) ∈ (polygon P).boundary at hit
        exact clear _ (Or.inr ⟨by change q.x < p.x + -1*t; linarith,
          by change p.x + -1*t < p.x; linarith⟩) ((boundary_iff P ⟨_,_⟩).mpr hit)
  · rintro ⟨σ, sign, d, pos, eq, clear⟩
    have hx : p.x + σ * d = q.x := congrArg Prod.fst eq
    have hy : p.y = q.y := congrArg Prod.snd eq
    refine ⟨hy.symm, ?_⟩
    intro x between hit
    have hit' := (boundary_iff P _).mp hit
    change (x,p.y) ∈ (polygon P).boundary at hit'
    change StrictlyBetween p.x q.x x at between
    rcases sign with rfl | rfl
    · have t := clear (x - p.x) (by rcases between with h|h <;> linarith) (by rcases between with h|h <;> linarith)
      exact t (by simpa [rayPt, point, p] using hit')
    · have t := clear (p.x - x) (by rcases between with h|h <;> linarith) (by rcases between with h|h <;> linarith)
      exact t (by simpa [rayPt, point, p] using hit')

theorem boundary_chord_iff (P : Polygon ℝ) (hP : P.Simple) (q : Seidel.Point ℝ) (inside : P.Inside q) :
    OnMapBoundary P.edges q ↔ point q ∈ chordUnion (polygon P) := by
  rw [Chazelle.Visibility.chordUnion_iff_extension (simple P hP) ((inside_iff P hP q).mp inside),
    onMapBoundary_iff_vertices]
  constructor
  · rintro (edge | ⟨p, v, ext⟩)
    · exact (inside.1 edge).elim
    obtain ⟨i,rfl⟩ := (P.isVertex_edges _).mp v
    exact ⟨i.val, by simp, (clearRay P q i inside.1).mp ext⟩
  · rintro ⟨j, hj, ray⟩
    let i : P.Index := ⟨j, by simpa using hj⟩
    exact Or.inr ⟨P.vertex i, (P.isVertex_edges _).mpr ⟨i, rfl⟩, (clearRay P q i inside.1).mpr ray⟩

theorem freeRegion_iff (P : Polygon ℝ) (hP : P.Simple) (q : Seidel.Point ℝ) :
    point q ∈ freeRegion (polygon P) ↔ P.Inside q ∧ ¬ OnMapBoundary P.edges q := by
  change (_ ∧ _) ↔ _
  rw [← inside_iff P hP]
  exact and_congr_right (fun h => (boundary_chord_iff P hP q h).not.symm)

end Seidel.Barish

namespace Seidel.Barish

open Set Chazelle.Visibility

theorem edgeX_eq (P : Polygon ℝ) (i : P.Index) (y : ℝ) :
    edgeX (polygon P) i.val y = (P.edge i).xAt y := by
  have ne : (P.vertex i).y ≠ (P.vertex (P.next i)).y := fun eq => P.next_ne i (P.heights eq).symm
  simp only [edgeX, vtx_next, vtx, Polygon.edge, Segment.between]
  split
  · simp only [xAt, point, Segment.xAt, div_eq_mul_inv]
    ring
  · simp only [xAt, point, Segment.xAt]
    field_simp [sub_ne_zero.mpr ne, sub_ne_zero.mpr ne.symm]
    ring

/-- The planar open set represented by one Seidel cell. -/
def cellSet (c : Trapezoid ℝ) : Set Chazelle.Point := {z | c.Interior (ofPoint z)}

theorem cellSet_eq_trapSet (P : Polygon ℝ) (c : Trapezoid ℝ) (i j : P.Index)
    {b t : Seidel.Point ℝ} (bot : c.bottom = some b) (top : c.top = some t)
    (left : c.left = some (P.edge i)) (right : c.right = some (P.edge j)) :
    cellSet c = trapSet (polygon P) i.val j.val b.y t.y := by
  ext z
  simp [cellSet, Trapezoid.Interior, Trapezoid.OpenSlice, bot, top, left, right, trapSet, edgeX_eq, ofPoint]

/-- Every live cell selected by interior parity is exactly the Barish visibility region of its point. -/
theorem component_eq_cellSet (P : Polygon ℝ) (hP : P.Simple) {m : TrapezoidMap ℝ}
    (realizes : m.Realizes P.edges) {id : CellId} {c : Trapezoid ℝ} (live : m.cell? id = some c)
    (bounds : c.BoundsFrom P.edges (IsVertex P.edges))
    {q : Seidel.Point ℝ} (inCell : c.Interior q) (inside : P.Inside q) :
    connectedComponentIn (freeRegion (polygon P)) (point q) = cellSet c := by
  obtain ⟨b,t,l,r,hb,ht,hl,hr⟩ := P.inside_bounded_cell realizes live bounds inCell inside
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (bounds.side l (Or.inl hl)).1
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (bounds.side r (Or.inr hr)).1
  have shape := cellSet_eq_trapSet P c i j hb ht hl hr
  have member : point q ∈ cellSet c := inCell
  have free : cellSet c ⊆ freeRegion (polygon P) := by
    intro z hz
    exact (freeRegion_iff P hP (ofPoint z)).mpr
      ⟨(P.same_cell_inside realizes live inCell hz).mp inside, realizes.interiorOff live hz⟩
  have opened : IsOpen (cellSet c) := shape ▸ isOpen_trapSet _ _ _ _ _
  have connected : IsPreconnected (cellSet c) := shape ▸ (convex_trapSet _ _ _ _ _).isPreconnected
  apply Subset.antisymm
  · refine IsPreconnected.subset_left_of_subset_union opened isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_ ⟨point q, mem_connectedComponentIn (free member),
        member⟩ isPreconnected_connectedComponentIn
    intro z zIn
    by_cases near : z ∈ closure (cellSet c)
    · left
      have closed := closure_trapSet_subset _ _ _ _ _ (shape ▸ near)
      have weak : c.WeakInterior (ofPoint z) := by
        simpa only [Trapezoid.WeakInterior, hb, ht, hl, hr, Option.elim, ofPoint, closedTrap,
          mem_ofPred_eq, edgeX_eq] using closed
      by_contra miss
      exact ((freeRegion_iff P hP (ofPoint z)).mp (connectedComponentIn_subset _ _ zIn)).2
        (realizes.facetOn live ((c.onFacet_iff _).mpr ⟨weak, miss⟩))
    · exact Or.inr near
  · exact connected.subset_connectedComponentIn member free

/-- A Barish trapezoid datum exists for every selected live cell. -/
theorem exists_trapData_of_cell (P : Polygon ℝ) (hP : P.Simple) {m : TrapezoidMap ℝ}
    (realizes : m.Realizes P.edges) {id : CellId} {c : Trapezoid ℝ} (live : m.cell? id = some c)
    (bounds : c.BoundsFrom P.edges (IsVertex P.edges))
    {q : Seidel.Point ℝ} (inCell : c.Interior q) (inside : P.Inside q) :
    ∃ D : Chazelle.Mountain.TrapData (polygon P), D.region = cellSet c :=
  Chazelle.Mountain.exists_trapData (simple P hP)
    ⟨point q, (freeRegion_iff P hP q).mpr ⟨inside, realizes.interiorOff live inCell⟩,
      (component_eq_cellSet P hP realizes live bounds inCell inside).symm⟩

/-- The reference classifier attains every Barish region. -/
theorem regions_iff_selected_cell (P : Polygon ℝ) (hP : P.Simple) {m : TrapezoidMap ℝ}
    (realizes : m.Realizes P.edges)
    (bounds : ∀ {id c}, m.cell? id = some c → c.BoundsFrom P.edges (IsVertex P.edges))
    (R : Set Chazelle.Point) :
    R ∈ regions (polygon P) ↔ ∃ id c, m.cell? id = some c ∧ P.sampleIsInside c = true ∧ R = cellSet c := by
  constructor
  · rintro ⟨z, free, eq⟩
    obtain ⟨inside, off⟩ := (freeRegion_iff P hP (ofPoint z)).mp free
    obtain ⟨id,c,live,inCell⟩ := realizes.covers _ off
    refine ⟨id,c,live,(P.sampleIsInside_spec hP realizes live (bounds live)).mpr ⟨_,inCell,inside⟩, ?_⟩
    exact eq.trans (component_eq_cellSet P hP realizes live (bounds live) inCell inside)
  · rintro ⟨id,c,live,selected,rfl⟩
    obtain ⟨q,inCell,inside⟩ := (P.sampleIsInside_spec hP realizes live (bounds live)).mp selected
    obtain ⟨D,eq⟩ := exists_trapData_of_cell P hP realizes live (bounds live) inCell inside
    exact eq ▸ D.region_mem_regions (simple P hP)

end Seidel.Barish

namespace Chazelle.Final

theorem empty_chords_of_distinct_heights {P : Polygon} (hP : P.Simple)
    (heights : ∀ i j, i < P.n → j < P.n → (P.vtx i).2 = (P.vtx j).2 → i = j) :
    IsVtxChordTable P [] := by
  refine ⟨fun c => ⟨by simp, ?_⟩, by simp⟩
  rintro ⟨hs, hd, dir, hit⟩
  have same : c.src = c.dst := heights _ _ hs hd (by
    simpa only [Visibility.chordEnd_snd] using congrArg Prod.snd hit)
  exact (Visibility.chordEnd_ne_vtx hP hs dir (hit.trans (congrArg P.vtx same.symm))).elim

end Chazelle.Final
