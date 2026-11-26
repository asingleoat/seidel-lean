import Seidel.Neighbors

namespace Seidel
namespace LinkedMap

variable {K : Type} [Field K] [LinearOrder K]

omit [Field K] in
theorem openWall_cells {m n : LinkedMap K} {id j : CellId} {p : Point K} {c : Trapezoid K}
    (aligned : m.links.size = m.history.nodes.size) (hc : m.history.cell? id = some c)
    (hs : m.openWall id p = some n) :
    n.history.cell? j =
      if j = m.history.nodes.size + 1 then some { c with bottom := some p }
      else if j = m.history.nodes.size then some { c with top := some p }
      else if j = id then none else m.history.cell? j := by
  obtain ⟨actual, hactual, hgraph, _⟩ := openWall_at_live hc aligned p
  have en : actual = n := Option.some.inj (hactual.symm.trans hs)
  subst actual
  rw [hgraph]
  exact TrapezoidMap.cell?_split_y _ _ _ _ _ _ (TrapezoidMap.cell_lt_size hc)

/-- Opening a horizontal wall in a live cell removes from its old interior
just the part at the wall height. All other live cells keep their interiors. -/
theorem openWall_coverage {m n : LinkedMap K} {id : CellId} {p : Point K} {c : Trapezoid K}
    (ha : m.links.size = m.history.nodes.size) (hc : m.history.cell? id = some c)
    (hp : c.Interior p) (hs : m.openWall id p = some n) (q : Point K) :
    (∃ j, n.history.Contains j q) ↔
      (∃ j, j ≠ id ∧ m.history.Contains j q) ∨ (c.Interior q ∧ q.y ≠ p.y) := by
  let lo := { c with top := some p }
  let hi := { c with bottom := some p }
  have hGeom := c.interior_split p q hp
  have branches (j : CellId) : n.history.Contains j q ↔
      if j = m.history.nodes.size + 1 then hi.Interior q
      else if j = m.history.nodes.size then lo.Interior q
      else if j = id then False else m.history.Contains j q := by
    unfold TrapezoidMap.Contains
    rw [openWall_cells ha hc hs]
    split_ifs <;> simp [lo, hi]
  constructor
  · rintro ⟨j, hj⟩
    have h := (branches j).mp hj
    split_ifs at h
    · obtain ⟨old, above⟩ := hGeom.2.mp h
      exact Or.inr ⟨old, above.ne'⟩
    · obtain ⟨old, below⟩ := hGeom.1.mp h
      exact Or.inr ⟨old, below.ne⟩
    · exact Or.inl ⟨j, by assumption, h⟩
  · rintro (⟨j, hne, old, hold, hq⟩ | ⟨inside, hy⟩)
    · have hj := TrapezoidMap.cell_lt_size hold
      refine ⟨j, (branches j).mpr ?_⟩
      simp [hne, hj.ne, (hj.trans (Nat.lt_succ_self _)).ne, TrapezoidMap.Contains, hold, hq]
    · rcases lt_or_gt_of_ne hy with hl | hh
      · refine ⟨m.history.nodes.size, (branches _).mpr ?_⟩
        simpa using hGeom.1.mpr ⟨inside, hl⟩
      · refine ⟨m.history.nodes.size + 1, (branches _).mpr ?_⟩
        simpa using hGeom.2.mpr ⟨inside, hh⟩

/-- A horizontal split preserves the disjointness of live interiors. -/
theorem openWall_unique {m n : LinkedMap K} {id : CellId} {p : Point K} {c : Trapezoid K}
    (aligned : m.links.size = m.history.nodes.size) (hc : m.history.cell? id = some c)
    (inside : c.Interior p) (split : m.openWall id p = some n)
    (unique : ∀ q i j, m.history.Contains i q → m.history.Contains j q → i = j) :
    ∀ q i j, n.history.Contains i q → n.history.Contains j q → i = j := by
  intro q i j hI hJ
  have shape (k : CellId) (h : n.history.Contains k q) :
      (k = m.history.nodes.size + 1 ∧ c.Interior q ∧ p.y < q.y) ∨
      (k = m.history.nodes.size ∧ c.Interior q ∧ q.y < p.y) ∨
      (k ≠ id ∧ m.history.Contains k q) := by
    obtain ⟨d, hd, hint⟩ := h
    rw [openWall_cells aligned hc split] at hd
    split_ifs at hd with up down saved
    · have eq := Option.some.inj hd
      subst d
      exact Or.inl ⟨up, (c.interior_split p q inside).2.mp hint⟩
    · have eq := Option.some.inj hd
      subst d
      exact Or.inr (Or.inl ⟨down, (c.interior_split p q inside).1.mp hint⟩)
    · exact Or.inr (Or.inr ⟨by assumption, d, hd, hint⟩)
  have excludes (k : CellId) (different : k ≠ id) (old : m.history.Contains k q)
      (hcq : c.Interior q) : False := different (unique q k id old ⟨c, hc, hcq⟩)
  rcases shape i hI with ⟨hI, hi, hUpper⟩ | ⟨hI, hi, hLower⟩ | ⟨hI, hi⟩ <;>
    rcases shape j hJ with ⟨hJ, hj, jUpper⟩ | ⟨hJ, hj, jLower⟩ | ⟨hJ, hj⟩
  · exact hI.trans hJ.symm
  · exact (lt_asymm hUpper jLower).elim
  · exact (excludes j hJ hj hi).elim
  · exact (lt_asymm hLower jUpper).elim
  · exact hI.trans hJ.symm
  · exact (excludes j hJ hj hi).elim
  · exact (excludes i hI hi hj).elim
  · exact (excludes i hI hi hj).elim
  · exact unique q i j hi hj

end LinkedMap
end Seidel
