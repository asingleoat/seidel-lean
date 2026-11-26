import Seidel.WallSplit

namespace Seidel.LinkedMap

private theorem modifyEach_size {α : Type} (a : Array α) (indices : List Nat) (f : α → α) :
    (indices.foldl (fun t i => t.modify i f) a).size = a.size := by
  induction indices generalizing a with
  | nil => rfl
  | cons i rest ih => simp only [List.foldl_cons, ih, Array.size_modify]

private theorem modifyEach_lookup {α : Type} (a : Array α) (indices : List Nat)
    (unique : indices.Nodup) (f : α → α) (j : Nat) :
    (indices.foldl (fun t i => t.modify i f) a)[j]? =
      if j ∈ indices then a[j]?.map f else a[j]? := by
  induction indices generalizing a with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp unique
    rw [List.foldl_cons, ih _ unique, Array.getElem?_modify]
    by_cases eq : i = j
    · subst i
      simp [absent]
    · simp [eq, Ne.symm eq]

/-- The links on an old row after redirecting references to a split cell.
The bottom neighbor receives the lower child and the top neighbor the upper child. -/
def wallRedirect (id lower : CellId) (old row : NeighborLinks) (j : CellId) : NeighborLinks :=
  { below := if j ∈ old.above then row.below.map (fun k => if k = id then lower + 1 else k)
             else row.below
    above := if j ∈ old.below then row.above.map (fun k => if k = id then lower else k)
             else row.above }

variable {K : Type} [Field K] [LinearOrder K]

omit [Field K] in
/-- Pointwise specification of the entire link table after opening a wall. -/
theorem openWall_links {m n : LinkedMap K} {id j : CellId} {p : Point K} {c : Trapezoid K}
    {old : NeighborLinks} (aligned : m.links.size = m.history.nodes.size)
    (hc : m.history.cell? id = some c) (hl : m.links[id]? = some old)
    (hb : old.below.Nodup) (ha : old.above.Nodup) (hs : m.openWall id p = some n) :
    n.links[j]? =
      if j = m.history.nodes.size + 1 then some { below := [m.history.nodes.size], above := old.above }
      else if j = m.history.nodes.size then some { below := old.below, above := [m.history.nodes.size + 1] }
      else if j = id then some {}
      else m.links[j]?.map (fun row => wallRedirect id m.history.nodes.size old row j) := by
  have some_bind {A B : Type} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl
  simp only [openWall, hc, hl, some_bind, aligned, ↓reduceIte, Option.some.injEq] at hs
  subst n
  simp only [Array.getElem?_push, Array.size_push, Array.size_setIfInBounds, modifyEach_size, aligned]
  rw [Array.getElem?_setIfInBounds, modifyEach_size, modifyEach_size, aligned,
    if_pos (TrapezoidMap.cell_lt_size hc), modifyEach_lookup _ _ ha, modifyEach_lookup _ _ hb]
  by_cases e : j = m.history.nodes.size + 1 <;> simp only [e, if_true, if_false]
  by_cases d : j = m.history.nodes.size <;> simp only [d, if_true, if_false]
  by_cases r : j = id <;> simp only [r, eq_comm (a := id) (b := j), if_true, if_false]
  cases hj : m.links[j]? with
  | none => split_ifs <;> rfl
  | some row => unfold wallRedirect; split_ifs <;> rfl


private theorem wallEdge_iff {m : LinkedMap K} {a b : CellId} {l h : Trapezoid K}
    (hl : m.history.cell? a = some l) (hh : m.history.cell? b = some h) :
    m.IsAboveNeighbor a b ↔ l.SharesWallAbove h := by
  simp [IsAboveNeighbor, hl, hh]

/-- Splitting redirects the source of each old upward edge to the upper child,
its destination to the lower child, and adds the edge between the children. -/
theorem openWall_isAboveNeighbor {m n : LinkedMap K} {id : CellId} {p : Point K} {c : Trapezoid K}
    (aligned : m.links.size = m.history.nodes.size) (hc : m.history.cell? id = some c)
    (inside : c.Interior p)
    (fresh : ∀ j d, m.history.cell? j = some d → d.top ≠ some p ∧ d.bottom ≠ some p)
    (hs : m.openWall id p = some n) (a b : CellId) :
    n.IsAboveNeighbor a b ↔
      if a = m.history.nodes.size then b = m.history.nodes.size + 1
      else if b = m.history.nodes.size + 1 then False
      else a ≠ id ∧ b ≠ id ∧ m.IsAboveNeighbor
        (if a = m.history.nodes.size + 1 then id else a)
        (if b = m.history.nodes.size then id else b) := by
  let N := m.history.nodes.size
  let lo := { c with top := some p }
  let hi := { c with bottom := some p }
  have lt : id < N := TrapezoidMap.cell_lt_size hc
  have leq : n.history.cell? N = some lo := by simp [N, lo, openWall_cells aligned hc hs]
  have heq : n.history.cell? (N+1) = some hi := by simp [N, hi, openWall_cells aligned hc hs]
  have retired : n.history.cell? id = none := by
    simp [openWall_cells aligned hc hs, ← show N = m.history.nodes.size from rfl, lt.ne,
      (lt.trans (Nat.lt_succ_self _)).ne]
  have saved (i : CellId) (a : i ≠ N) (b : i ≠ N+1) (e : i ≠ id) :
      n.history.cell? i = m.history.cell? i := by simp [openWall_cells aligned hc hs, ← show N = m.history.nodes.size from rfl, a, b, e]
  have noTop (d : Trapezoid K) (h : d.top ≠ some p) : ¬ d.SharesWallAbove hi := by
    rintro ⟨w, ht, hb, _⟩
    exact h (ht.trans hb.symm)
  have noBottom (d : Trapezoid K) (h : d.bottom ≠ some p) : ¬ lo.SharesWallAbove d := by
    rintro ⟨w, ht, hb, _⟩
    exact h (hb.trans ht.symm)
  change _ ↔ if a = N then b = N+1 else if b = N+1 then False else _
  by_cases al : a = N
  · subst a
    simp only [if_true]
    by_cases bh : b = N+1
    · subst b
      exact ⟨fun _ => rfl, fun _ => (wallEdge_iff leq heq).mpr (c.sharesWallAbove_split p inside)⟩
    · simp only [bh, iff_false]
      by_cases bl : b = N
      · subst b
        exact fun e => noBottom lo (fresh id c hc).2 ((wallEdge_iff leq leq).mp e)
      by_cases bi : b = id
      · subst b; simp [IsAboveNeighbor, retired]
      rintro ⟨l, h, hl, hh, edge⟩
      rw [leq] at hl
      cases hl
      rw [saved b bl bh bi] at hh
      exact noBottom h (fresh b h hh).2 edge
  simp only [al, if_false]
  by_cases bh : b = N+1
  · subst b
    simp only [if_true, iff_false]
    by_cases ah : a = N+1
    · subst a
      exact fun e => noTop hi (fresh id c hc).1 ((wallEdge_iff heq heq).mp e)
    by_cases ai : a = id
    · subst a; simp [IsAboveNeighbor, retired]
    rintro ⟨l, h, hl, hh, edge⟩
    rw [heq] at hh
    cases hh
    rw [saved a al ah ai] at hl
    exact noTop l (fresh a l hl).1 edge
  simp only [bh, if_false]
  by_cases ai : a = id
  · subst a; simp [IsAboveNeighbor, retired]
  by_cases bi : b = id
  · subst b; simp [IsAboveNeighbor, retired]
  rw [and_iff_right ai, and_iff_right bi]
  by_cases ah : a = N+1 <;> by_cases bl : b = N
  · subst a; subst b
    simp only [← show N = m.history.nodes.size from rfl, if_true, wallEdge_iff heq leq, wallEdge_iff hc hc]
    rfl
  · subst a
    simp only [← show N = m.history.nodes.size from rfl, if_true, bl, if_false, IsAboveNeighbor, heq, hc, saved b bl bh bi, Option.some.injEq]
    cases m.history.cell? b <;> simp
    rfl
  · subst b
    simp only [← show N = m.history.nodes.size from rfl, ah, if_false, if_true, IsAboveNeighbor, leq, hc, saved a al ah ai, Option.some.injEq]
    cases m.history.cell? a <;> simp
    rfl
  · simp only [← show N = m.history.nodes.size from rfl, ah, bl, if_false, IsAboveNeighbor, saved a al ah ai, saved b bl bh bi]

private def replaceId (id dest : CellId) (k : CellId) := if k = id then dest else k

private theorem map_replace_absent (id dest : CellId) {xs : List CellId} (h : id ∉ xs) :
    xs.map (replaceId id dest) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [replaceId, ne_comm]

private theorem mem_map_replace {id dest k : CellId} {xs : List CellId}
    (fresh : dest ∉ xs) (ne : id ≠ dest) :
    k ∈ xs.map (replaceId id dest) ↔ k ≠ id ∧ (if k = dest then id else k) ∈ xs := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases eq : x = id
    · subst x; simp [replaceId, Ne.symm ne, hx]
    · have dx : x ≠ dest := fun e => fresh (e ▸ hx)
      simp [replaceId, eq, dx, hx]
  · rintro ⟨nk, hx⟩
    by_cases kd : k = dest
    · subst k
      exact ⟨id, by simpa using hx, by simp [replaceId]⟩
    · exact ⟨k, by simpa [kd] using hx, by simp [replaceId, nk]⟩

private theorem nodup_map_replace {id dest : CellId} {xs : List CellId}
    (fresh : dest ∉ xs) (h : xs.Nodup) : (xs.map (replaceId id dest)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent, nodup⟩ := List.nodup_cons.mp h
    have freshTail : dest ∉ xs := fun hx => fresh (List.mem_cons_of_mem _ hx)
    have nx : x ≠ dest := fun e => fresh (e ▸ List.mem_cons_self)
    refine List.nodup_cons.mpr ⟨?_, ih freshTail nodup⟩
    rintro he
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp he
    have ny : y ≠ dest := fun e => freshTail (e ▸ hy)
    unfold replaceId at eq
    split_ifs at eq <;> grind

/-- At an interior point with a fresh wall origin, opening the wall preserves
all link memberships, both degree bounds, and absence of duplicate links. -/
theorem openWall_neighborsCorrect {m n : LinkedMap K} {id : CellId} {p : Point K} {c : Trapezoid K}
    (aligned : m.links.size = m.history.nodes.size) (hc : m.history.cell? id = some c)
    (inside : c.Interior p)
    (fresh : ∀ j d, m.history.cell? j = some d → d.top ≠ some p ∧ d.bottom ≠ some p)
    (correct : m.NeighborsCorrect) (hs : m.openWall id p = some n) : n.NeighborsCorrect := by
  let N := m.history.nodes.size
  have lt : id < N := TrapezoidMap.cell_lt_size hc
  have lt' : id < N+1 := lt.trans (Nat.lt_succ_self _)
  have different : N ≠ N+1 := Nat.ne_of_lt (Nat.lt_succ_self _)
  obtain ⟨old, hold, odb, oda, olb, ola, ob, oa⟩ := correct id ⟨c, hc⟩
  have table (j) := openWall_links (j := j) aligned hc hold odb oda hs
  have geom := openWall_isAboveNeighbor aligned hc inside fresh hs
  have bounds {a b} (h : m.IsAboveNeighbor a b) : a < N ∧ b < N := by
    obtain ⟨_, _, l, u, _⟩ := h
    exact ⟨TrapezoidMap.cell_lt_size l, TrapezoidMap.cell_lt_size u⟩
  have self : ¬ m.IsAboveNeighbor id id := by
    rintro edge
    obtain ⟨w, ht, hb, _⟩ := (wallEdge_iff hc hc).mp edge
    have l : w.y < p.y := by simpa [hb] using inside.1
    have u : p.y < w.y := by simpa [ht] using inside.2.1
    exact lt_asymm l u
  have belowSpec {j : CellId} (nj : j ≠ N+1) (ij : j ≠ id) (xs : List CellId)
      (h : ∀ k, k ∈ xs ↔ m.IsAboveNeighbor k (if j = N then id else j)) (k : CellId) :
      k ∈ xs.map (replaceId id (N+1)) ↔ n.IsAboveNeighbor k j := by
    have upperAbsent : N+1 ∉ xs := fun hk => (Nat.not_lt_of_ge (Nat.le_succ N)) (bounds ((h _).mp hk)).1
    rw [mem_map_replace upperAbsent lt'.ne, h, geom]
    change _ ↔ if k = N then j = N+1 else if j = N+1 then False else _
    by_cases eq : k = N
    · subst k
      simp only [if_true, nj, iff_false, different, if_false]
      exact fun ⟨_, e⟩ => (Nat.lt_irrefl _) (bounds e).1
    · simp [eq, nj, ij, N]
  have aboveSpec {j : CellId} (nj : j ≠ N) (ij : j ≠ id) (xs : List CellId)
      (h : ∀ k, k ∈ xs ↔ m.IsAboveNeighbor (if j = N+1 then id else j) k) (k : CellId) :
      k ∈ xs.map (replaceId id N) ↔ n.IsAboveNeighbor j k := by
    have lowerAbsent : N ∉ xs := fun hk => (Nat.lt_irrefl _) (bounds ((h _).mp hk)).2
    rw [mem_map_replace lowerAbsent lt.ne, h, geom]
    change _ ↔ if j = N then k = N+1 else if k = N+1 then False else _
    by_cases eq : k = N+1
    · subst k
      simp only [nj, if_false, if_true, iff_false, Ne.symm different]
      intro ⟨_, e⟩
      exact (Nat.not_lt_of_ge (Nat.le_succ N)) (bounds e).2
    · simp [eq, nj, ij, N]
  intro j live
  by_cases up : j = N+1
  · subst j
    refine ⟨⟨[N], old.above⟩, ?_, by simp, oda, by simp, ola, ?_, ?_⟩
    · simpa [N] using table (N+1)
    · intro k; rw [geom]; simp [N]
    · have absent : id ∉ old.above := fun h => self ((oa _).mp h)
      intro k
      simpa [map_replace_absent id N absent] using
        aboveSpec (j := N+1) (Ne.symm different) lt'.ne' old.above (by simpa using oa) k
  by_cases down : j = N
  · subst j
    refine ⟨⟨old.below, [N+1]⟩, ?_, odb, by simp, olb, by simp, ?_, ?_⟩
    · simpa [N] using table N
    · have absent : id ∉ old.below := fun h => self ((ob _).mp h)
      intro k
      simpa [map_replace_absent id (N+1) absent] using
        belowSpec (j := N) different lt.ne' old.below (by simpa using ob) k
    · intro k; rw [geom]; simp [N]
  obtain ⟨d, hd⟩ := live
  rw [openWall_cells aligned hc hs] at hd
  change (if j = N+1 then _ else if j = N then _ else if j = id then _ else _) = _ at hd
  simp only [up, down, if_false] at hd
  by_cases retired : j = id
  · simp [retired] at hd
  simp only [retired, if_false] at hd
  obtain ⟨row, hr, db, da, lb, la, rb, ra⟩ := correct j ⟨d, hd⟩
  have noU : N+1 ∉ row.below := fun h => (Nat.not_lt_of_ge (Nat.le_succ N)) (bounds ((rb _).mp h)).1
  have noL : N ∉ row.above := fun h => (Nat.lt_irrefl _) (bounds ((ra _).mp h)).2
  refine ⟨⟨row.below.map (replaceId id (N+1)), row.above.map (replaceId id N)⟩,
    ?_, nodup_map_replace noU db, nodup_map_replace noL da, by simpa using lb, by simpa using la,
    belowSpec up retired _ (by simpa [down] using rb),
    aboveSpec down retired _ (by simpa [up] using ra)⟩
  rw [table]
  simp only [← show N = m.history.nodes.size from rfl, up, down, retired, if_false, hr, Option.map_some,
    Option.some.injEq, wallRedirect]
  have absentBelow (h : j ∉ old.above) : id ∉ row.below := fun h' => h ((oa _).mpr ((rb _).mp h'))
  have absentAbove (h : j ∉ old.below) : id ∉ row.above := fun h' => h ((ob _).mpr ((ra _).mp h'))
  split_ifs <;> congr 1 <;> first | rfl | symm; apply map_replace_absent; solve_by_elim

end Seidel.LinkedMap
