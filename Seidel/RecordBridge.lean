import Seidel.VisibilityBridge

namespace Seidel.Barish

open Set Chazelle.Visibility Chazelle.Mountain Chazelle.Final

private theorem endpoints_of_intervals {a b d e : ℝ} (ab : a < b) (de : d < e)
    (same : ∀ x, a < x ∧ x < b ↔ d < x ∧ x < e) : a = d ∧ b = e := by
  have ha := (Ioo_subset_Ioo_iff ab).mp (fun x hx => (same x).mp hx)
  have hd := (Ioo_subset_Ioo_iff de).mp (fun x hx => (same x).mpr hx)
  exact ⟨le_antisymm hd.1 ha.1, le_antisymm ha.2 hd.2⟩

/-- Reading the four old input IDs produces exactly the canonical Barish record. -/
theorem trapRecOf_eq_indices (P : Polygon ℝ) (hP : P.Simple) {c : Trapezoid ℝ}
    (bounds : c.BoundsFrom P.edges (IsVertex P.edges))
    (i j b t : P.Index) (bot : c.bottom = some (P.vertex b)) (top : c.top = some (P.vertex t))
    (left : c.left = some (P.edge i)) (right : c.right = some (P.edge j))
    (D : TrapData (polygon P)) (same : D.region = cellSet c) :
    trapRecOf D = ⟨i.val,j.val,t.val,b.val⟩ := by
  have simpleP := simple P hP
  have pt := D.isTrap.q_mem simpleP D.free.1
  have inc : D.q ∈ cellSet c := same ▸ pt
  have shape := cellSet_eq_trapSet P c i j bot top left right
  have atCell : D.q ∈ trapSet (polygon P) i.val j.val (P.vertex b).y (P.vertex t).y := shape ▸ inc
  have geom := same.trans shape
  have span (y : ℝ) (by' : (P.vertex b).y < y) (yt : y < (P.vertex t).y) :
      ∃ x : ℝ, (x,y) ∈ cellSet c := by
    have hy : c.BetweenWalls y := by simpa only [Trapezoid.BetweenWalls, bot, top, Option.elim] using And.intro by' yt
    have hp : c.BetweenWalls D.q.2 := ⟨inc.1, inc.2.1⟩
    have gap := atCell.2.2.1.trans atCell.2.2.2
    rw [edgeX_eq, edgeX_eq] at gap
    have ne : P.edge i ≠ P.edge j := fun e => gap.ne (congrArg (fun z : Segment ℝ => z.xAt D.q.2) e)
    have order := Segment.xAt_order_on_overlap (P.noncrossing_edges hP _ (bounds.side _ (Or.inl left)).1
      _ (bounds.side _ (Or.inr right)).1 ne)
      (bounds.strictHeight (Or.inl left) hp) (bounds.strictHeight (Or.inr right) hp)
      (bounds.strictHeight (Or.inl left) hy) (bounds.strictHeight (Or.inr right) hy) gap
    obtain ⟨x,l,r⟩ := exists_between order
    exact ⟨x,hy.1,hy.2,by simpa [left,ofPoint] using l,by simpa [right,ofPoint] using r⟩
  have heights := endpoints_of_intervals (atCell.1.trans atCell.2.1) (pt.1.trans pt.2.1) (fun y => by
    constructor
    · rintro ⟨h₁,h₂⟩
      obtain ⟨x,hx⟩ := span y h₁ h₂
      have hit : (x,y) ∈ D.region := same ▸ hx
      exact ⟨hit.1,hit.2.1⟩
    · rintro ⟨h₁,h₂⟩
      have hit := D.isTrap.mid_mem_trapSet simpleP D.free h₁ h₂
      change _ ∈ D.region at hit
      have hit' := geom ▸ hit
      exact ⟨hit'.1,hit'.2.1⟩)
  have horiz := endpoints_of_intervals (atCell.2.2.1.trans atCell.2.2.2)
    (pt.2.2.1.trans pt.2.2.2) (fun x => by
      constructor
      · rintro ⟨h₁,h₂⟩
        have old : (x,D.q.2) ∈ trapSet (polygon P) _ _ _ _ := ⟨atCell.1, atCell.2.1,h₁,h₂⟩
        have new : (x,D.q.2) ∈ D.region := geom ▸ old
        exact ⟨new.2.2.1,new.2.2.2⟩
      · rintro ⟨h₁,h₂⟩
        have new : (x,D.q.2) ∈ D.region := ⟨pt.1,pt.2.1,h₁,h₂⟩
        have old := geom ▸ new
        exact ⟨old.2.2.1,old.2.2.2⟩)
  have sideEq (u : P.Index) (k : ℕ) (hk : k < (polygon P).n)
      (side : c.left = some (P.edge u) ∨ c.right = some (P.edge u))
      (x : ℝ) (ux : x = edgeX (polygon P) u.val D.q.2) (hit : (x,D.q.2) ∈ (polygon P).edge k)
      (inGap : edgeX (polygon P) D.i D.q.2 ≤ x ∧ x ≤ edgeX (polygon P) D.j D.q.2) : k = u.val := by
    by_contra ne
    have height := bounds.strictHeight side (show c.BetweenWalls D.q.2 from ⟨inc.1,inc.2.1⟩)
    have hitU : (x,D.q.2) ∈ (polygon P).edge u.val := (edge_iff P u ⟨x,D.q.2⟩).mp
      ⟨height.1.le,height.2.le,ux.trans (edgeX_eq ..)⟩
    obtain ⟨m,hm,eq⟩ := exists_vtx_of_mem_two_edges simpleP hk (by simp) ne hit hitU
    exact not_vtx_on_side D pt.1 pt.2.1 inGap.1 inGap.2 hm eq
  have leftEq := sideEq i D.i D.isTrap.hi (Or.inl left) _ horiz.1.symm
    (D.isTrap.mem_edgeL pt.1.le pt.2.1.le rfl) ⟨le_rfl,(pt.2.2.1.trans pt.2.2.2).le⟩
  have rightEq := sideEq j D.j D.isTrap.hj (Or.inr right) _ horiz.2.symm
    (D.isTrap.mem_edgeR pt.1.le pt.2.1.le rfl) ⟨(pt.2.2.1.trans pt.2.2.2).le,le_rfl⟩
  have topEq := distinct_heights P (D.top_lt simpleP) (show t.val < (polygon P).n by simp)
    ((D.top_snd simpleP).trans (heights.2.symm.trans (by rw [vtx]; rfl)))
  have botEq := distinct_heights P (D.bot_lt simpleP) (show b.val < (polygon P).n by simp)
    ((D.bot_snd simpleP).trans (heights.1.symm.trans (by rw [vtx]; rfl)))
  simp [trapRecOf,leftEq,rightEq,topEq,botEq]

end Seidel.Barish
