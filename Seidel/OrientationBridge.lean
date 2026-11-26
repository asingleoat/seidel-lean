import Seidel.VisibilityBridge
import Chazelle.Mountain.Orientation

namespace Seidel.Barish

open Set Filter Topology Chazelle.Visibility Chazelle.Mountain Chazelle.Jordan

def directedHeight {K : Type} [Sub K] [LinearOrder K] (P : Polygon K) (i : P.Index) : K :=
  (P.vertex (P.next i)).y - (P.vertex i).y

private theorem edge_data (P : Polygon ℝ) (i : P.Index) :
    NonHoriz (polygon P) i.val ∧ edgeBot (polygon P) i.val = (P.edge i).lower.y ∧
      edgeTop (polygon P) i.val = (P.edge i).upper.y := by
  have ne : (P.vertex i).y ≠ (P.vertex (P.next i)).y := fun h => P.next_ne i (P.heights h).symm
  simp only [NonHoriz, edgeBot, edgeTop, vtx_next, vtx, point]
  refine ⟨ne,?_⟩
  unfold Polygon.edge Segment.between
  split <;> simp_all [min_def,max_def] <;> grind

private theorem det_eq_height (P : Polygon ℝ) (i : P.Index) (z : Chazelle.Point) :
    Chazelle.det ((polygon P).vtx i.val) ((polygon P).vtx ((i.val+1) % (polygon P).n)) z =
      directedHeight P i * (edgeX (polygon P) i.val z.2 - z.1) := by
  have ne : (P.vertex (P.next i)).y ≠ (P.vertex i).y := fun eq => P.next_ne i (P.heights eq)
  simp only [Chazelle.det, edgeX, xAt, vtx_next, vtx, point, directedHeight]
  field_simp [sub_ne_zero.mpr ne]
  ring

/-- An offset placed geometrically to the right of the directed left support
enters a bounded live cell on a sufficiently short step. -/
private theorem eventually_in_cell (P : Polygon ℝ) {c : Trapezoid ℝ} (i j : P.Index)
    {b t : Seidel.Point ℝ} (bot : c.bottom = some b) (top : c.top = some t)
    (left : c.left = some (P.edge i)) (right : c.right = some (P.edge j))
    (bounds : c.BoundsFrom P.edges (IsVertex P.edges)) {q : Seidel.Point ℝ} (within : c.Interior q) :
    ∃ u ∈ Ioo (0:ℝ) 1, ∀ σ : ℝ, σ * directedHeight P i < 0 →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), offset ((polygon P).vtx i.val) ((polygon P).vtx ((i.val+1) % (polygon P).n))
        u (σ*δ) ∈ cellSet c := by
  let Q := polygon P
  let a := Q.vtx i.val
  let d := Q.vtx ((i.val+1) % Q.n)
  have shape := cellSet_eq_trapSet P c i j bot top left right
  have inTrap : point q ∈ trapSet Q i.val j.val b.y t.y := shape ▸ (show point q ∈ cellSet c from within)
  let w : Chazelle.Point := (edgeX Q i.val q.y, q.y)
  obtain ⟨nh, low, high⟩ := edge_data P i
  have span := bounds.strictHeight (Or.inl left) (show c.BetweenWalls q.y from ⟨within.1,within.2.1⟩)
  obtain ⟨u,hu,base⟩ := (openEdgePt_iff_edgeX nh (p := w)).mpr
    ⟨⟨low ▸ span.1, high ▸ span.2⟩,rfl⟩
  refine ⟨u,hu,?_⟩
  intro σ sign
  let W : Set Chazelle.Point := {z | b.y < z.2 ∧ z.2 < t.y ∧ z.1 < edgeX Q j.val z.2}
  have openW : IsOpen W := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_fst ((continuous_edgeX Q j.val).comp continuous_snd)))
  have baseIn : Chazelle.Geometry.lerp a d u ∈ W := by
    rw [← base]
    exact ⟨inTrap.1,inTrap.2.1,inTrap.2.2.1.trans inTrap.2.2.2⟩
  have away : a ≠ d := fun eq => nh (congrArg Prod.snd eq)
  filter_upwards [eventually_offset_mem σ openW baseIn, self_mem_nhdsWithin] with δ hW positive
  have hδ : 0 < δ := positive
  let z := offset a d u (σ*δ)
  have sides : Chazelle.det a d z = (σ*δ) * sqLen a d := det_offset ..
  have height := det_eq_height P i z
  change Chazelle.det a d z = _ at height
  have positiveProd : 0 < δ * sqLen a d := mul_pos hδ (sqLen_pos away)
  have leftOf : edgeX Q i.val z.2 < z.1 := by
    change edgeX (polygon P) i.val z.2 < z.1
    by_contra! le
    have gap : 0 ≤ edgeX (polygon P) i.val z.2 - z.1 := sub_nonneg.mpr le
    have joint : (σ * directedHeight P i) * (edgeX (polygon P) i.val z.2 - z.1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg sign.le gap
    have hσ : σ ≠ 0 := fun e => by simp [e] at sign
    have sq := mul_pos (sq_pos_of_ne_zero hσ) positiveProd
    have eq := congrArg (fun r : ℝ => σ*r) (height.symm.trans sides)
    nlinarith only [joint, sq, eq]
  rw [shape]
  exact ⟨hW.1,hW.2.1,leftOf,hW.2.2⟩

theorem selected_iff_orient {P : Polygon ℝ} (hP : P.Simple) {m : TrapezoidMap ℝ}
    (realizes : m.Realizes P.edges) {id c} (live : m.cell? id = some c)
    (bounds : c.BoundsFrom P.edges (IsVertex P.edges)) (i j : P.Index)
    {b t : Seidel.Point ℝ} (bot : c.bottom = some b) (top : c.top = some t)
    (left : c.left = some (P.edge i)) (right : c.right = some (P.edge j)) :
    P.sampleIsInside c = true ↔ orient (polygon P) * directedHeight P i < 0 := by
  obtain ⟨q,hq⟩ := realizes.nonempty live
  obtain ⟨u,hu,enters⟩ := eventually_in_cell P i j bot top left right bounds hq
  have sign := eventually_offset_orient (simple P hP) (i := i.val) (by simp) hu
  have ne : directedHeight P i ≠ 0 := sub_ne_zero.mpr (fun e => P.next_ne i (P.heights e))
  rw [P.sampleIsInside_spec hP realizes live bounds]
  constructor
  · rintro ⟨z,inc,hp⟩
    by_contra! other
    have nonzero := mul_ne_zero (orient_ne_zero (polygon P)) ne
    have rev : -orient (polygon P) * directedHeight P i < 0 := by rw [neg_mul]; exact neg_neg_of_pos (lt_of_le_of_ne other nonzero.symm)
    obtain ⟨δ,mem,_,outside⟩ := ((enters _ rev).and sign).exists
    rw [neg_mul] at mem
    apply outside
    exact (inside_iff P hP _).mp ((P.same_cell_inside realizes live inc mem).mp hp) |>.1
  · intro inner
    obtain ⟨δ,mem,yes,_⟩ := ((enters _ inner).and sign).exists
    exact ⟨_,mem,(inside_iff P hP _).mpr yes⟩

end Seidel.Barish
