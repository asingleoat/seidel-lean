import Seidel.Neighbors

namespace Seidel.LinkedMap

/-- Read an edge from its lower endpoint (`above`) or its upper endpoint (`below`). -/
inductive LinkSide where
  | above | below

def LinkSide.entries (side : LinkSide) (links : Array NeighborLinks) (a b : CellId) : List CellId :=
  match side with
  | .above => (links[a]?.getD {}).above
  | .below => (links[b]?.getD {}).below

def LinkSide.target (side : LinkSide) (a b : CellId) : CellId :=
  match side with
  | .above => b
  | .below => a

def LinkSide.Records (side : LinkSide) (links : Array NeighborLinks) (a b : CellId) : Prop :=
  side.target a b ∈ side.entries links a b

private theorem update_entries (side : LinkSide) (links : Array NeighborLinks)
    (lo hi a b : CellId) (up down : List CellId → List CellId) :
    side.entries ((links.modify lo (fun r => { r with above := up r.above })).modify hi
      (fun r => { r with below := down r.below })) a b =
      match side with
      | .above => if lo = a ∧ a < links.size then up (side.entries links a b) else side.entries links a b
      | .below => if hi = b ∧ b < links.size then down (side.entries links a b) else side.entries links a b := by
  cases side with
  | above =>
    by_cases bound : a < links.size <;>
      simp only [LinkSide.entries, Array.getElem?_modify] <;>
      split_ifs <;> simp_all
  | below =>
    by_cases bound : b < links.size <;>
      simp only [LinkSide.entries, Array.getElem?_modify] <;>
      split_ifs <;> simp_all

private theorem mem_addLink (k i : CellId) (xs : List CellId) :
    k ∈ addLink i xs ↔ k = i ∨ k ∈ xs := by
  unfold addLink
  split_ifs <;> simp_all

private theorem nodup_addLink (k : CellId) {xs : List CellId} (h : xs.Nodup) :
    (addLink k xs).Nodup := by unfold addLink; split_ifs <;> simp_all

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A nonreflexive geometric adjacency in the history produced by cutting. -/
def CutAdjacency (h : TrapezoidMap K) (a b : CellId) : Prop :=
  a ≠ b ∧ ∃ ca cb, h.cell? a = some ca ∧ h.cell? b = some cb ∧ ca.SharesWallAbove cb

private theorem connect_cases (h : TrapezoidMap K) (t : Array NeighborLinks) (l u : CellId) :
    (CutAdjacency h l u ∧ connectIfShared h t l u =
      (t.modify l (fun r => { r with above := addLink u r.above })).modify u
        (fun r => { r with below := addLink l r.below })) ∨
    (¬ CutAdjacency h l u ∧ connectIfShared h t l u = t) := by
  cases hl : h.cell? l <;> cases hu : h.cell? u <;>
    simp [CutAdjacency, connectIfShared, hl, hu, Trapezoid.sharesWallAbove_iff]
  tauto

/-- A single candidate pair adds exactly one reciprocal edge when the two
distinct live cells share an open horizontal wall. -/
theorem connectIfShared_records (h : TrapezoidMap K) (t : Array NeighborLinks)
    (aligned : t.size = h.nodes.size) (side : LinkSide) (l u a b : CellId) :
    side.Records (connectIfShared h t l u) a b ↔
      side.Records t a b ∨ (l = a ∧ u = b ∧ CutAdjacency h a b) := by
  rcases connect_cases h t l u with ⟨edge, installed⟩ | ⟨missing, skip⟩
  · obtain ⟨_, _, _, hl, hu, _⟩ := ‹CutAdjacency h l u›
    have li : l < t.size := aligned ▸ TrapezoidMap.cell_lt_size hl
    have ui : u < t.size := aligned ▸ TrapezoidMap.cell_lt_size hu
    rw [installed]
    unfold LinkSide.Records
    rw [update_entries]
    cases side <;> simp only [LinkSide.target] <;> split_ifs <;>
      (try simp only [mem_addLink]) <;> grind
  · rw [skip]; grind

theorem connectIfShared_nodup (h : TrapezoidMap K) (t : Array NeighborLinks)
    (side : LinkSide) (l u a b : CellId) (d : (side.entries t a b).Nodup) :
    (side.entries (connectIfShared h t l u) a b).Nodup := by
  rcases connect_cases h t l u with ⟨_, installed⟩ | ⟨_, skip⟩
  · rw [installed, update_entries]
    cases side <;> split_ifs <;> first | exact nodup_addLink _ d | exact d
  · rwa [skip]

private theorem fold_records {α T : Type} (xs : List α) (t : T) (f : T → α → T)
    (P I : T → Prop) (Q : α → Prop) (init : I t)
    (preserve : ∀ u x, I u → I (f u x))
    (step : ∀ u x, I u → (P (f u x) ↔ P u ∨ Q x)) :
    P (xs.foldl f t) ↔ P t ∨ ∃ x ∈ xs, Q x := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (preserve _ _ init), step _ _ init]
    simp only [List.mem_cons]
    grind

private theorem connect_rows (h : TrapezoidMap K) (t : Array NeighborLinks)
    (aligned : t.size = h.nodes.size) (side : LinkSide) (ls us : List CellId) (a b : CellId) :
    side.Records (ls.foldl (fun t l => us.foldl (fun t u => connectIfShared h t l u) t) t) a b ↔
      side.Records t a b ∨ (a ∈ ls ∧ b ∈ us ∧ CutAdjacency h a b) := by
  let good (t : Array NeighborLinks) := t.size = h.nodes.size
  let records (t : Array NeighborLinks) := side.Records t a b
  have inner (t : Array NeighborLinks) (l : CellId) (ht : good t) :
      records (us.foldl (fun t u => connectIfShared h t l u) t) ↔
      records t ∨ (l = a ∧ b ∈ us ∧ CutAdjacency h a b) := by
    rw [fold_records us t _ records good (fun u => l = a ∧ u = b ∧ CutAdjacency h a b) ht]
    · grind
    · intro t u ht; simpa [good, connectIfShared_size] using ht
    · exact fun t u ht => connectIfShared_records h t ht side l u a b
  change records _ ↔ _
  rw [fold_records ls t _ records good (fun l => l = a ∧ b ∈ us ∧ CutAdjacency h a b) aligned]
  · grind
  · intro t l ht
    apply List.foldlRecOn us (motive := good) (b := t) _ ht
    intro t ht u _
    simpa [good, connectIfShared_size] using ht
  · exact inner

/-- Exact effect of repairing an old edge on both stored directions. The old
pair is erased. Every admissible pair of its live successors is then installed.
All other edge memberships are preserved. -/
theorem repairEdge_records (h : TrapezoidMap K) (t : Array NeighborLinks)
    (aligned : t.size = h.nodes.size) (side : LinkSide) (l u a b : CellId)
    (nodup : (side.entries t a b).Nodup) :
    side.Records (repairEdge h t l u) a b ↔
      (side.Records t a b ∧ ¬ (l = a ∧ u = b)) ∨
        (a ∈ liveSuccessors h l ∧ b ∈ liveSuccessors h u ∧ CutAdjacency h a b) := by
  unfold repairEdge
  rw [connect_rows h _ (by simpa using aligned)]
  apply or_congr_left
  unfold LinkSide.Records
  rw [update_entries side t l u a b (fun xs => xs.erase u) (fun xs => xs.erase l)]
  cases side with
  | above =>
    simp only [LinkSide.target]
    by_cases ha : a < t.size
    · split_ifs <;> simp_all [List.Nodup.mem_erase_iff nodup]
      grind
    · simp [LinkSide.entries, ha]
  | below =>
    simp only [LinkSide.target]
    by_cases hb : b < t.size
    · split_ifs <;> simp_all [List.Nodup.mem_erase_iff nodup]
      grind
    · simp [LinkSide.entries, hb]

/-- Erasing the old edge and installing any number of candidate pairs keeps
both adjacency lists duplicate-free, even with repeated successor IDs. -/
theorem repairEdge_nodup (h : TrapezoidMap K) (t : Array NeighborLinks)
    (side : LinkSide) (l u a b : CellId) (d : (side.entries t a b).Nodup) :
    (side.entries (repairEdge h t l u) a b).Nodup := by
  unfold repairEdge
  let good (t : Array NeighborLinks) := (side.entries t a b).Nodup
  change good _
  apply List.foldlRecOn (motive := good)
  · dsimp only [good]
    rw [update_entries side t l u a b (fun xs => xs.erase u) (fun xs => xs.erase l)]
    cases side <;> split_ifs <;> first | exact d.erase _ | exact d
  · intro t ht l _
    apply List.foldlRecOn (motive := good)
    · exact ht
    · intro t ht u _
      exact connectIfShared_nodup h t side l u a b ht

private theorem entries_push_empty (side : LinkSide) (t : Array NeighborLinks) (a b : CellId) :
    side.entries (t.push {}) a b = side.entries t a b := by
  cases side <;> simp only [LinkSide.entries, Array.getElem?_push] <;> split_ifs <;> simp_all

def LinkSide.source (side : LinkSide) (a b : CellId) : CellId :=
  match side with | .above => a | .below => b

private theorem entries_clear (side : LinkSide) (t : Array NeighborLinks) (id a b : CellId) :
    side.entries (t.setIfInBounds id {}) a b =
      if side.source a b = id then [] else side.entries t a b := by
  cases side <;> simp only [LinkSide.entries, LinkSide.source, Array.getElem?_setIfInBounds] <;> split_ifs <;> simp_all

/-- Clearing retired rows and repairing all incident edges preserves duplicate
freedom separately for each inspected row of the entire thread cut. -/
theorem cutThread_nodup (m : LinkedMap K) (s : Segment K) (thread : List (CellId × Trapezoid K))
    (side : LinkSide) (a b : CellId) (d : (side.entries m.links a b).Nodup) :
    (side.entries (m.cutThread s thread).links a b).Nodup := by
  let good (t : Array NeighborLinks) := (side.entries t a b).Nodup
  unfold cutThread
  change good _
  apply List.foldlRecOn (motive := good)
  · apply List.foldlRecOn (motive := good) _ _ d
    intro t ht _ _
    simpa only [good, entries_push_empty] using ht
  · rintro t ht ⟨id, old⟩ _
    dsimp only [good]
    rw [entries_clear]
    split_ifs
    · simp
    apply List.foldlRecOn (motive := good)
    · apply List.foldlRecOn (motive := good) _ _ ht
      exact fun t h i _ => repairEdge_nodup _ _ side i id a b h
    · exact fun t h i _ => repairEdge_nodup _ _ side id i a b h

/-- An old edge read from one of the link rows bordering the cut thread. -/
def IncidentThreadEdge (m : LinkedMap K) (thread : List (CellId × Trapezoid K))
    (l u : CellId) : Prop :=
  ∃ row ∈ thread, (row.1 = u ∧ l ∈ (m.links[u]?.getD {}).below) ∨
    (row.1 = l ∧ u ∈ (m.links[l]?.getD {}).above)

/-- For a pair of surviving or newly allocated IDs, repairing the entire cut
keeps all existing links and installs exactly the shared walls whose endpoints
descend from an incident old edge. The equivalence holds in both directions
of the link table, including when several old edges generate the same pair. -/
theorem cutThread_records_surviving (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) (aligned : m.links.size = m.history.nodes.size)
    (side : LinkSide) (a b : CellId) (survive : ∀ r ∈ thread, r.1 ≠ a ∧ r.1 ≠ b)
    (d : (side.entries m.links a b).Nodup) :
    side.Records (m.cutThread s thread).links a b ↔ side.Records m.links a b ∨
      (CutAdjacency (m.history.applyThread s thread) a b ∧
       ∃ l u, IncidentThreadEdge m thread l u ∧
         a ∈ liveSuccessors (m.history.applyThread s thread) l ∧
         b ∈ liveSuccessors (m.history.applyThread s thread) u) := by
  let h := m.history.applyThread s thread
  let affected := thread.map (fun r => (r.1, m.links[r.1]?.getD {}))
  let seeded := (List.range (h.nodes.size - m.links.size)).foldl (fun links _ => links.push {}) m.links
  let repair (t : Array NeighborLinks) (r : CellId × NeighborLinks) :=
    let t := r.2.below.foldl (fun t i => repairEdge h t i r.1) t
    let t := r.2.above.foldl (fun t i => repairEdge h t r.1 i) t
    t.setIfInBounds r.1 {}
  let good (t : Array NeighborLinks) := t.size = h.nodes.size ∧ (side.entries t a b).Nodup
  let record (t : Array NeighborLinks) := side.Records t a b
  let produces (l u : CellId) := a ∈ liveSuccessors h l ∧ b ∈ liveSuccessors h u ∧ CutAdjacency h a b
  let fromRow (r : CellId × NeighborLinks) :=
    (∃ i ∈ r.2.below, produces i r.1) ∨ (∃ i ∈ r.2.above, produces r.1 i)
  have untouched : ∀ r ∈ affected, r.1 ≠ a ∧ r.1 ≠ b := by
    intro r hr
    obtain ⟨row, hm, rfl⟩ := List.mem_map.mp hr
    exact survive row hm
  have seededEntries : side.entries seeded a b = side.entries m.links a b := by
    apply List.foldlRecOn (motive := fun t => side.entries t a b = side.entries m.links a b) _ _ rfl
    intro t ht _ _
    rwa [entries_push_empty]
  have initial : good seeded := by
    refine ⟨?_, seededEntries ▸ d⟩
    have size (xs : List Nat) (t : Array NeighborLinks) :
        (xs.foldl (fun t _ => t.push {}) t).size = t.size + xs.length := by simp
    simp only [seeded, size, List.length_range, h, TrapezoidMap.applyThread_nodes_size, aligned]
    omega
  have keep (t : Array NeighborLinks) (l u : CellId) (ht : good t) : good (repairEdge h t l u) :=
    ⟨(repairEdge_size ..).trans ht.1, repairEdge_nodup h t side l u a b ht.2⟩
  have batch (xs : List CellId) (t : Array NeighborLinks) (lo hi : CellId → CellId)
      (avoid : ∀ i, ¬ (lo i = a ∧ hi i = b)) (ht : good t) :
      let out := xs.foldl (fun t i => repairEdge h t (lo i) (hi i)) t
      good out ∧ (record out ↔ record t ∨ ∃ i ∈ xs, produces (lo i) (hi i)) := by
    constructor
    · apply List.foldlRecOn (motive := good) _ _ ht
      exact fun t ht i _ => keep t (lo i) (hi i) ht
    · apply fold_records _ _ _ record good _ ht
      · exact fun t i ht => keep t (lo i) (hi i) ht
      · intro t i ht
        simpa only [record, produces, avoid i, not_false_eq_true, and_true] using
          repairEdge_records h t ht.1 side (lo i) (hi i) a b ht.2
  have rowStep (t : Array NeighborLinks) (r : CellId × NeighborLinks) (hr : r ∈ affected) (ht : good t) :
      good (repair t r) ∧ (record (repair t r) ↔ record t ∨ fromRow r) := by
    obtain ⟨na, nb⟩ := untouched r hr
    obtain ⟨g1, e1⟩ := batch r.2.below t id (fun _ => r.1) (fun _ he => nb he.2) ht
    obtain ⟨g2, e2⟩ := batch r.2.above _ (fun _ => r.1) id (fun _ he => na he.1) g1
    have ns : side.source a b ≠ r.1 := by
      cases side <;> exact Ne.symm (by assumption)
    dsimp only [good, record, repair, LinkSide.Records] at g2 e1 e2 ⊢
    rw [entries_clear, if_neg ns, Array.size_setIfInBounds]
    refine ⟨g2, ?_⟩
    exact e2.trans ((or_congr e1 Iff.rfl).trans or_assoc)
  change record (affected.foldl repair seeded) ↔ _
  have run (xs : List (CellId × NeighborLinks)) (sub : xs ⊆ affected) (t : Array NeighborLinks) (ht : good t) :
      record (xs.foldl repair t) ↔ record t ∨ ∃ r ∈ xs, fromRow r := by
    induction xs generalizing t with
    | nil => simp
    | cons r xs ih =>
      obtain ⟨g, e⟩ := rowStep t r (sub List.mem_cons_self) ht
      rw [List.foldl_cons, ih (fun _ hm => sub (List.mem_cons_of_mem _ hm)) _ g, e]
      simp [or_assoc]
  rw [run affected (fun _ hm => hm) seeded initial]
  have seededRecord : record seeded ↔ side.Records m.links a b := by
    simp only [record, LinkSide.Records, seededEntries]
  rw [seededRecord]
  apply or_congr_right
  simp only [affected, List.mem_map, fromRow, produces, IncidentThreadEdge]
  constructor
  · rintro ⟨_, ⟨row, hm, rfl⟩, (⟨l, hl, ha, hb, adj⟩ | ⟨u, hu, ha, hb, adj⟩)⟩
    · exact ⟨adj, l, row.1, ⟨row, hm, Or.inl ⟨rfl, hl⟩⟩, ha, hb⟩
    · exact ⟨adj, row.1, u, ⟨row, hm, Or.inr ⟨rfl, hu⟩⟩, ha, hb⟩
  · rintro ⟨adj, l, u, ⟨row, hm, (⟨rfl, hl⟩ | ⟨rfl, hu⟩)⟩, ha, hb⟩
    · exact ⟨_, ⟨row, hm, rfl⟩, Or.inl ⟨l, hl, ha, hb, adj⟩⟩
    · exact ⟨_, ⟨row, hm, rfl⟩, Or.inr ⟨u, hu, ha, hb, adj⟩⟩

/-- A nonadjacent pair can only lose membership during the cut. The queried
direction disappears precisely when its old pair is repaired or its row cleared. -/
theorem cutThread_absent_of_nonadjacent (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) (aligned : m.links.size = m.history.nodes.size)
    (side : LinkSide) (a b : CellId) (nonedge : ¬ CutAdjacency (m.history.applyThread s thread) a b)
    (d : (side.entries m.links a b).Nodup) :
    ¬ side.Records (m.cutThread s thread).links a b ↔ ¬ side.Records m.links a b ∨
      IncidentThreadEdge m thread a b ∨ side.source a b ∈ thread.map Prod.fst := by
  let h := m.history.applyThread s thread
  let affected := thread.map (fun r => (r.1, m.links[r.1]?.getD {}))
  let seeded := (List.range (h.nodes.size - m.links.size)).foldl (fun links _ => links.push {}) m.links
  let repair (t : Array NeighborLinks) (r : CellId × NeighborLinks) :=
    let t := r.2.below.foldl (fun t i => repairEdge h t i r.1) t
    let t := r.2.above.foldl (fun t i => repairEdge h t r.1 i) t
    t.setIfInBounds r.1 {}
  let good (t : Array NeighborLinks) := t.size = h.nodes.size ∧ (side.entries t a b).Nodup
  let absent (t : Array NeighborLinks) := ¬ side.Records t a b
  let killed (r : CellId × NeighborLinks) :=
    (r.1 = b ∧ a ∈ r.2.below) ∨ (r.1 = a ∧ b ∈ r.2.above) ∨ side.source a b = r.1
  have seededEntries : side.entries seeded a b = side.entries m.links a b := by
    apply List.foldlRecOn (motive := fun t => side.entries t a b = side.entries m.links a b) _ _ rfl
    intro t ht _ _
    rwa [entries_push_empty]
  have initial : good seeded := by
    refine ⟨?_, seededEntries ▸ d⟩
    have size (xs : List Nat) (t : Array NeighborLinks) :
        (xs.foldl (fun t _ => t.push {}) t).size = t.size + xs.length := by simp
    simp only [seeded, size, List.length_range, h, TrapezoidMap.applyThread_nodes_size, aligned]
    omega
  have batch (xs : List CellId) (t : Array NeighborLinks) (lo hi : CellId → CellId) (ht : good t) :
      let out := xs.foldl (fun t i => repairEdge h t (lo i) (hi i)) t
      good out ∧ (absent out ↔ absent t ∨ ∃ i ∈ xs, lo i = a ∧ hi i = b) := by
    have keep (t : Array NeighborLinks) (i : CellId) (ht : good t) : good (repairEdge h t (lo i) (hi i)) :=
      ⟨(repairEdge_size ..).trans ht.1, repairEdge_nodup h t side _ _ a b ht.2⟩
    constructor
    · apply List.foldlRecOn (motive := good) _ _ ht
      exact fun t ht i _ => keep t i ht
    · apply fold_records _ _ _ absent good _ ht keep
      intro t i ht
      unfold absent
      rw [repairEdge_records h t ht.1 side _ _ a b ht.2]
      change ¬ (_ ∨ _ ∧ _ ∧ CutAdjacency (m.history.applyThread s thread) a b) ↔ _
      simp only [nonedge, and_false, or_false]
      tauto
  have rowStep (t : Array NeighborLinks) (r : CellId × NeighborLinks) (ht : good t) :
      good (repair t r) ∧ (absent (repair t r) ↔ absent t ∨ killed r) := by
    obtain ⟨g1, e1⟩ := batch r.2.below t id (fun _ => r.1) ht
    obtain ⟨g2, e2⟩ := batch r.2.above _ (fun _ => r.1) id g1
    dsimp only [good, absent, repair, LinkSide.Records, id] at g2 e1 e2 ⊢
    rw [entries_clear, Array.size_setIfInBounds]
    by_cases clear : side.source a b = r.1
    · rw [if_pos clear]
      exact ⟨⟨g2.1, by simp⟩, by simp [killed, clear]⟩
    · rw [if_neg clear]
      refine ⟨g2, ?_⟩
      rw [e2, e1]
      simp [killed, clear, or_assoc, and_comm]
  change absent (affected.foldl repair seeded) ↔ _
  rw [fold_records affected seeded repair absent good killed initial
      (fun t r ht => (rowStep t r ht).1) (fun t r ht => (rowStep t r ht).2)]
  have initialAbsent : absent seeded ↔ ¬ side.Records m.links a b := by
    simp only [absent, LinkSide.Records, seededEntries]
  rw [initialAbsent]
  apply or_congr_right
  simp only [affected, List.mem_map, killed, IncidentThreadEdge]
  constructor
  · rintro ⟨_, ⟨row, hr, rfl⟩, (⟨hb, ha⟩ | ⟨ha, hb⟩ | clear)⟩
    · exact Or.inl ⟨row, hr, Or.inl ⟨hb, hb ▸ ha⟩⟩
    · exact Or.inl ⟨row, hr, Or.inr ⟨ha, ha ▸ hb⟩⟩
    · exact Or.inr ⟨row, hr, clear.symm⟩
  · rintro (⟨row, hr, (⟨hb, ha⟩ | ⟨ha, hb⟩)⟩ | ⟨row, hr, eq⟩)
    · exact ⟨_, ⟨row, hr, rfl⟩, Or.inl ⟨hb, hb ▸ ha⟩⟩
    · exact ⟨_, ⟨row, hr, rfl⟩, Or.inr (Or.inl ⟨ha, ha ▸ hb⟩)⟩
    · exact ⟨_, ⟨row, hr, rfl⟩, Or.inr (Or.inr eq.symm)⟩

omit [Field K] [IsStrictOrderedRing K] in
private theorem source_retired (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) (valid : ∀ r ∈ thread, m.history.cell? r.1 = some r.2)
    (unique : (thread.map Prod.fst).Nodup) {i : CellId} (member : i ∈ thread.map Prod.fst) :
    (m.history.applyThread s thread).cell? i = none := by
  obtain ⟨li, l, hl, sl⟩ := TrapezoidMap.source_in_cutRuns s .left thread member
  obtain ⟨ri, r, hr, sr⟩ := TrapezoidMap.source_in_cutRuns s .right thread member
  obtain ⟨row, hm, rfl⟩ := List.mem_map.mp member
  have x := m.history.applyThread_at_source s thread hl hr sl sr
    (TrapezoidMap.cell_lt_size (valid _ hm)) unique
  simp [TrapezoidMap.cell?, x]

omit [Field K] [IsStrictOrderedRing K] in
private theorem old_cell_preserved (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) {i : CellId} (bound : i < m.history.nodes.size)
    (other : i ∉ thread.map Prod.fst) :
    (m.history.applyThread s thread).cell? i = m.history.cell? i := by
  simp only [TrapezoidMap.cell?, m.history.applyThread_other_node s thread bound other]

omit [IsStrictOrderedRing K] in
private theorem old_row_of_live (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) (aligned : m.links.size = m.history.nodes.size)
    (valid : ∀ r ∈ thread, m.history.cell? r.1 = some r.2) (unique : (thread.map Prod.fst).Nodup)
    (correct : m.NeighborsCorrect) (side : LinkSide) (a b : CellId)
    (live : ∃ c, (m.history.applyThread s thread).cell? (side.source a b) = some c) :
    (side.entries m.links a b).Nodup ∧ (side.Records m.links a b → m.IsAboveNeighbor a b) := by
  obtain ⟨c, hc⟩ := live
  have other : side.source a b ∉ thread.map Prod.fst := fun hn => by
    rw [source_retired m s thread valid unique hn] at hc
    contradiction
  by_cases bound : side.source a b < m.history.nodes.size
  · rw [old_cell_preserved m s thread bound other] at hc
    obtain ⟨row, hrow, db, da, _, _, below, above⟩ := correct _ ⟨c, hc⟩
    cases side <;> simp_all [LinkSide.source, LinkSide.entries, LinkSide.Records, LinkSide.target]
  · have nb : ¬ side.source a b < m.links.size := aligned ▸ bound
    cases side <;> simp_all [LinkSide.source, LinkSide.entries, LinkSide.Records, LinkSide.target]

/-- Every recorded link out of a live post-cut sink names a live sink. This
includes newly allocated rows and excludes all retired and older internal IDs. -/
theorem cutThread_record_target_live (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) (aligned : m.links.size = m.history.nodes.size)
    (valid : ∀ r ∈ thread, m.history.cell? r.1 = some r.2) (unique : (thread.map Prod.fst).Nodup)
    (correct : m.NeighborsCorrect) (side : LinkSide) (a b : CellId)
    (live : ∃ c, (m.history.applyThread s thread).cell? (side.source a b) = some c)
    (record : side.Records (m.cutThread s thread).links a b) :
    ∃ c, (m.history.applyThread s thread).cell? (side.target a b) = some c := by
  by_contra dead
  obtain ⟨d, old⟩ := old_row_of_live m s thread aligned valid unique correct side a b live
  have notAdjacent : ¬ CutAdjacency (m.history.applyThread s thread) a b := by
    rintro ⟨_, ca, cb, ha, hb, _⟩
    cases side
    · exact dead ⟨cb, hb⟩
    · exact dead ⟨ca, ha⟩
  apply (cutThread_absent_of_nonadjacent m s thread aligned side a b notAdjacent d).mpr _ record
  by_cases hr : side.Records m.links a b
  · obtain ⟨ca, cb, ha, hb, edge⟩ := old hr
    have targetWasLive : ∃ c, m.history.cell? (side.target a b) = some c := by
      cases side
      · exact ⟨cb, hb⟩
      · exact ⟨ca, ha⟩
    obtain ⟨c, hc⟩ := targetWasLive
    have retired : side.target a b ∈ thread.map Prod.fst := by
      by_contra hn
      exact dead ⟨c, (old_cell_preserved m s thread (TrapezoidMap.cell_lt_size hc) hn).trans hc⟩
    obtain ⟨r, hm, he⟩ := List.mem_map.mp retired
    obtain ⟨row, atRow, _, _, _, _, below, above⟩ := correct _ ⟨c, hc⟩
    refine Or.inr (Or.inl ⟨r, hm, ?_⟩)
    cases side with
    | above =>
      change m.links[b]? = some row at atRow
      exact Or.inl ⟨he, by simpa [LinkSide.target, atRow] using (below a).mpr ⟨ca, cb, ha, hb, edge⟩⟩
    | below =>
      change m.links[a]? = some row at atRow
      exact Or.inr ⟨he, by simpa [LinkSide.target, atRow] using (above b).mpr ⟨ca, cb, ha, hb, edge⟩⟩
  · exact Or.inl hr

/-- In the membership specification for a pair of live sinks, validity and
source uniqueness imply all index-survival and row-uniqueness premises. -/
theorem cutThread_records_live (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) (aligned : m.links.size = m.history.nodes.size)
    (valid : ∀ r ∈ thread, m.history.cell? r.1 = some r.2) (unique : (thread.map Prod.fst).Nodup)
    (correct : m.NeighborsCorrect) (side : LinkSide) (a b : CellId)
    (la : ∃ c, (m.history.applyThread s thread).cell? a = some c)
    (lb : ∃ c, (m.history.applyThread s thread).cell? b = some c) :
    side.Records (m.cutThread s thread).links a b ↔ side.Records m.links a b ∨
      (CutAdjacency (m.history.applyThread s thread) a b ∧
       ∃ l u, IncidentThreadEdge m thread l u ∧
         a ∈ liveSuccessors (m.history.applyThread s thread) l ∧
         b ∈ liveSuccessors (m.history.applyThread s thread) u) := by
  apply cutThread_records_surviving _ _ _ aligned
  · intro r hr
    have dead := source_retired m s thread valid unique (List.mem_map.mpr ⟨r, hr, rfl⟩)
    constructor
    · rintro rfl; simp [dead] at la
    · rintro rfl; simp [dead] at lb
  · apply (old_row_of_live m s thread aligned valid unique correct side a b ?_).1
    cases side <;> assumption

omit [IsStrictOrderedRing K] in
/-- Old entries still considered by a post-cut live row come from a valid
pre-cut adjacency. -/
theorem cutThread_old_record_sound (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) (aligned : m.links.size = m.history.nodes.size)
    (valid : ∀ r ∈ thread, m.history.cell? r.1 = some r.2) (unique : (thread.map Prod.fst).Nodup)
    (correct : m.NeighborsCorrect) (side : LinkSide) (a b : CellId)
    (la : ∃ c, (m.history.applyThread s thread).cell? a = some c)
    (lb : ∃ c, (m.history.applyThread s thread).cell? b = some c)
    (record : side.Records m.links a b) : m.IsAboveNeighbor a b := by
  apply (old_row_of_live m s thread aligned valid unique correct side a b ?_).2 record
  cases side <;> assumption

theorem cutThread_nodup_live (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) (aligned : m.links.size = m.history.nodes.size)
    (valid : ∀ r ∈ thread, m.history.cell? r.1 = some r.2) (unique : (thread.map Prod.fst).Nodup)
    (correct : m.NeighborsCorrect) (side : LinkSide) (a b : CellId)
    (live : ∃ c, (m.history.applyThread s thread).cell? (side.source a b) = some c) :
    (side.entries (m.cutThread s thread).links a b).Nodup :=
  cutThread_nodup m s thread side a b (old_row_of_live m s thread aligned valid unique correct side a b live).1

/-- The link-table operations in the body of the cut, in execution order. -/
inductive CutLinkAction where
  | erase (lower upper : CellId)
  | connect (lower upper : CellId)
  | clear (row : CellId)

omit [IsStrictOrderedRing K] in
def CutLinkAction.apply (history : TrapezoidMap K) (links : Array NeighborLinks) :
    CutLinkAction → Array NeighborLinks
  | .erase lower upper =>
    (links.modify lower fun ns => { ns with above := ns.above.erase upper }).modify upper
      fun ns => { ns with below := ns.below.erase lower }
  | .connect lower upper => connectIfShared history links lower upper
  | .clear row => links.setIfInBounds row {}

omit [Field K] [IsStrictOrderedRing K] in
def repairEdgeActions (history : TrapezoidMap K) (lower upper : CellId) : List CutLinkAction :=
  .erase lower upper :: (liveSuccessors history lower).flatMap fun lo =>
    (liveSuccessors history upper).map (.connect lo)

omit [IsStrictOrderedRing K] in
theorem repairEdge_eq_actions (h : TrapezoidMap K) (links : Array NeighborLinks) (lower upper : CellId) :
    repairEdge h links lower upper = (repairEdgeActions h lower upper).foldl (CutLinkAction.apply h) links := by
  simp only [repairEdgeActions, List.foldl_cons, List.foldl_flatMap, List.foldl_map, CutLinkAction.apply,
    repairEdge]

omit [Field K] [IsStrictOrderedRing K] in
def cutRowActions (history : TrapezoidMap K) (id : CellId)
    (links : NeighborLinks) : List CutLinkAction :=
  links.below.flatMap (fun lower => repairEdgeActions history lower id) ++
    links.above.flatMap (repairEdgeActions history id) ++ [.clear id]

omit [IsStrictOrderedRing K] in
def cutLinkActions (m : LinkedMap K) (s : Segment K) (thread : List (CellId × Trapezoid K)) :
    List CutLinkAction :=
  let history := m.history.applyThread s thread
  thread.flatMap fun row => cutRowActions history row.1 (m.links[row.1]?.getD {})

omit [IsStrictOrderedRing K] in
def cutLinkSeed (m : LinkedMap K) (s : Segment K) (thread : List (CellId × Trapezoid K)) :
    Array NeighborLinks :=
  (List.range ((m.history.applyThread s thread).nodes.size - m.links.size)).foldl
    (fun links _ => links.push {}) m.links

omit [IsStrictOrderedRing K] in
theorem cutThread_links_eq_actions (m : LinkedMap K) (s : Segment K) (thread : List (CellId × Trapezoid K)) :
    (m.cutThread s thread).links =
      (cutLinkActions m s thread).foldl (CutLinkAction.apply (m.history.applyThread s thread))
        (cutLinkSeed m s thread) := by
  simp only [cutThread, cutLinkActions, cutLinkSeed, cutRowActions, List.foldl_flatMap,
    List.foldl_map, List.foldl_append, List.foldl_cons, List.foldl_nil, CutLinkAction.apply,
    ← repairEdge_eq_actions]

omit [Field K] [IsStrictOrderedRing K] in
def LinkSide.adjacent (side : LinkSide) (h : TrapezoidMap K) (row item : CellId) : Prop :=
  match side with | .above => CutAdjacency h row item | .below => CutAdjacency h item row

/-- During a cut, tracked rows contain distinct entries drawn from their
old entries and their geometrically valid final adjacencies. -/
structure CutLinkInvariant (h : TrapezoidMap K) (older current : Array NeighborLinks)
    (tracked : CellId → Prop) : Prop where
  aligned : current.size = h.nodes.size
  row : ∀ (side : LinkSide) (id : CellId), tracked id →
    (side.entries current id id).Nodup ∧
      ∀ j ∈ side.entries current id id, j ∈ side.entries older id id ∨ side.adjacent h id j

theorem CutLinkInvariant.apply {h : TrapezoidMap K} {older current : Array NeighborLinks}
    {tracked : CellId → Prop} (valid : CutLinkInvariant h older current tracked) (op : CutLinkAction) :
    CutLinkInvariant h older (op.apply h current) tracked := by
  constructor
  · cases op <;> simp [CutLinkAction.apply, valid.aligned, connectIfShared_size]
  · intro side i track
    obtain ⟨nodup, origins⟩ := valid.row side i track
    cases op with
    | erase l u =>
      simp only [CutLinkAction.apply]
      rw [update_entries side current l u i i (fun xs => xs.erase u) (fun xs => xs.erase l)]
      cases side <;> split_ifs <;> try exact ⟨nodup, origins⟩
      all_goals exact ⟨nodup.erase _, fun _ hj => origins _ (List.mem_of_mem_erase hj)⟩
    | connect l u =>
      refine ⟨connectIfShared_nodup h current side l u i i nodup, fun j hj => ?_⟩
      cases side with
      | above =>
        have recorded : LinkSide.above.Records (connectIfShared h current l u) i j := hj
        rcases (connectIfShared_records h current valid.aligned .above l u i j).mp recorded with old | new
        · exact origins j old
        · exact Or.inr new.2.2
      | below =>
        have recorded : LinkSide.below.Records (connectIfShared h current l u) j i := hj
        rcases (connectIfShared_records h current valid.aligned .below l u j i).mp recorded with old | new
        · exact origins j old
        · exact Or.inr new.2.2
    | clear id =>
      simp only [CutLinkAction.apply, entries_clear]
      split
      · simp
      · exact ⟨nodup, origins⟩

/-- Every prefix of the actual cut's link-update sequence preserves the
old-or-final membership invariant, including prefixes within a repair. -/
theorem cutLinkActions_prefix_invariant (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) (aligned : m.links.size = m.history.nodes.size)
    (tracked : CellId → Prop)
    (nodup : ∀ (side : LinkSide) (id : CellId), tracked id → (side.entries m.links id id).Nodup)
    (count : Nat) :
    let history := m.history.applyThread s thread
    let current := ((cutLinkActions m s thread).take count).foldl (CutLinkAction.apply history)
      (cutLinkSeed m s thread)
    CutLinkInvariant history m.links current tracked := by
  let history := m.history.applyThread s thread
  change CutLinkInvariant history m.links
    (((cutLinkActions m s thread).take count).foldl (CutLinkAction.apply history) (cutLinkSeed m s thread)) tracked
  have initial : CutLinkInvariant history m.links (cutLinkSeed m s thread) tracked := by
    constructor
    · have pushes (t : Array NeighborLinks) (xs : List Nat) :
          (xs.foldl (fun t _ => t.push {}) t).size = t.size + xs.length := by simp
      simp only [cutLinkSeed, pushes, List.length_range, history,
        TrapezoidMap.applyThread_nodes_size, aligned]
      omega
    · intro side i watch
      have unchanged : side.entries (cutLinkSeed m s thread) i i = side.entries m.links i i := by
        unfold cutLinkSeed
        apply List.foldlRecOn (motive := fun t => side.entries t i i = side.entries m.links i i) _ _ rfl
        intro t ht _ _
        rwa [entries_push_empty]
      rw [unchanged]
      exact ⟨nodup side i watch, fun _ hx => Or.inl hx⟩
  apply List.foldlRecOn (motive := fun t => CutLinkInvariant history m.links t tracked) _ _ initial
  intro current valid op _
  exact valid.apply op

end Seidel.LinkedMap
