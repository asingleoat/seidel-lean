import Seidel.FirstInsertion
import Seidel.Thread
import Seidel.WallOverlap

namespace Seidel

/-- Neighbor links indexed by live history sinks. The geometry interface below
allows at most two links across each horizontal side in general position. -/
structure NeighborLinks where
  below : List CellId := []
  above : List CellId := []
  deriving Inhabited

structure LinkedMap (K : Type) [LT K] where
  history : TrapezoidMap K
  links : Array NeighborLinks

namespace LinkedMap

private theorem foldl_array_size {A B : Type} (f : Array A → B → Array A)
    (preserves : ∀ a x, (f a x).size = a.size) (a : Array A) (xs : List B) :
    (xs.foldl f a).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x rest ih => simp only [List.foldl_cons, ih, preserves]

section Split

variable {K : Type} [LT K]

def empty : LinkedMap K := ⟨TrapezoidMap.empty, #[{}]⟩

def insertFirst (s : Segment K) : LinkedMap K :=
  ⟨TrapezoidMap.insertFirst s, #[{}, {}, { below := [5, 6] }, { above := [5, 6] }, {},
    { below := [3], above := [2] }, { below := [3], above := [2] }]⟩

private def redirect (old replacement : CellId) (neighbors : List CellId) : List CellId :=
  neighbors.map fun id => if id = old then replacement else id

/-- Open the horizontal extension through a new endpoint in the interior of
the given cell. Reuse the old sink as the Y node and update reciprocal links
only at its former neighbors. -/
def openWall (m : LinkedMap K) (id : CellId) (p : Point K) : Option (LinkedMap K) := do
  let cell ← m.history.cell? id
  let old ← m.links[id]?
  if m.links.size = m.history.nodes.size then
    let lower := m.history.nodes.size
    let upper := lower + 1
    let history := m.history.split id (.y p.y)
      { cell with top := some p } { cell with bottom := some p }
    let links := old.below.foldl (fun links index => links.modify index fun neighbor =>
      { neighbor with above := redirect id lower neighbor.above }) m.links
    let links := old.above.foldl (fun links index => links.modify index fun neighbor =>
      { neighbor with below := redirect id upper neighbor.below }) links
    let links := (links.setIfInBounds id {}).push { below := old.below, above := [upper] }
    some ⟨history, links.push { below := [lower], above := old.above }⟩
  else none

theorem openWall_aligned {m n : LinkedMap K} {id : CellId} {p : Point K}
    (h : m.openWall id p = some n) : n.links.size = n.history.nodes.size := by
  have some_bind {A B : Type} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl
  cases hc : m.history.cell? id with
  | none => simp [openWall, hc, Option.bind] at h
  | some cell =>
    cases hl : m.links[id]? with
    | none => simp [openWall, hc, hl, Option.bind] at h
    | some old =>
      by_cases ha : m.links.size = m.history.nodes.size
      · simp only [openWall, hc, hl, some_bind, ha, ↓reduceIte, Option.some.injEq] at h
        subst n
        simp [TrapezoidMap.split, foldl_array_size, ha]
      · simp [openWall, hc, hl, some_bind, ha] at h

/-- Opening a wall at a live sink succeeds in a map with aligned storage. -/
theorem openWall_at_live {m : LinkedMap K} {id : CellId} {cell : Trapezoid K}
    (hc : m.history.cell? id = some cell) (ha : m.links.size = m.history.nodes.size)
    (p : Point K) : ∃ next, m.openWall id p = some next ∧
      next.history = m.history.split id (.y p.y)
        { cell with top := some p } { cell with bottom := some p } ∧
      next.links.size = next.history.nodes.size := by
  have hi := TrapezoidMap.cell_lt_size hc
  have il : id < m.links.size := ha ▸ hi
  have hl := Array.getElem?_eq_getElem il
  have some_bind {A B : Type} (a : A) (f : A → Option B) : (some a >>= f) = f a := rfl
  have history : (m.openWall id p).map LinkedMap.history = some
      (m.history.split id (.y p.y) { cell with top := some p } { cell with bottom := some p }) := by
    simp [openWall, hc, hl, ha, some_bind]
  cases h : m.openWall id p with
  | none => simp [h] at history
  | some next =>
    exact ⟨next, rfl, by simpa [h] using history, openWall_aligned h⟩

end Split

variable {K : Type} [Field K] [LinearOrder K]

/-- There is a shared horizontal side with nonempty relative interior. -/
def IsAboveNeighbor (m : LinkedMap K) (lower upper : CellId) : Prop :=
  ∃ lo hi, m.history.cell? lower = some lo ∧ m.history.cell? upper = some hi ∧
    lo.SharesWallAbove hi

def NeighborsCorrect (m : LinkedMap K) : Prop :=
  ∀ id, (∃ cell, m.history.cell? id = some cell) → ∃ links, m.links[id]? = some links ∧
    links.below.Nodup ∧ links.above.Nodup ∧ links.below.length ≤ 2 ∧ links.above.length ≤ 2 ∧
    (∀ below, below ∈ links.below ↔ m.IsAboveNeighbor below id) ∧
    (∀ above, above ∈ links.above ↔ m.IsAboveNeighbor id above)

/-- Given a crossing in the interior of a wall, choose the upper neighbor
whose lateral bounds contain the crossing. -/
def nextAbove (m : LinkedMap K) (id : CellId) (y x : K) : Option CellId := do
  let links ← m.links[id]?
  links.above.find? fun next => match m.history.cell? next with
    | none => false
    | some cell => decide (cell.OpenSlice y x)

theorem nextAbove_sound {m : LinkedMap K} (h : m.NeighborsCorrect) {id next : CellId}
    {y x : K} (live : ∃ c, m.history.cell? id = some c)
    (found : m.nextAbove id y x = some next) :
    m.IsAboveNeighbor id next ∧ ∃ c, m.history.cell? next = some c ∧ c.OpenSlice y x := by
  obtain ⟨links, hlinks, _, _, _, _, _, habove⟩ := h id live
  simp only [nextAbove, hlinks] at found
  refine ⟨(habove next).mp (List.mem_of_find?_eq_some found), ?_⟩
  have test := List.find?_some found
  cases hc : m.history.cell? next with
  | none => simp [hc] at test
  | some c => exact ⟨c, rfl, by simpa [hc] using test⟩

theorem nextAbove_exists {m : LinkedMap K} (h : m.NeighborsCorrect) {id j : CellId}
    {y x : K} {c : Trapezoid K} (neighbor : m.IsAboveNeighbor id j)
    (live : m.history.cell? j = some c) (slice : c.OpenSlice y x) :
    ∃ next, m.nextAbove id y x = some next := by
  have lowerLive : ∃ lo, m.history.cell? id = some lo := by
    obtain ⟨lo, _, hlo, _, _⟩ := neighbor
    exact ⟨lo, hlo⟩
  obtain ⟨links, hlinks, _, _, _, _, _, above⟩ := h id lowerLive
  cases found : m.nextAbove id y x with
  | some next => exact ⟨next, rfl⟩
  | none =>
    simp [nextAbove, hlinks] at found
    have rejected := found j ((above j).mpr neighbor)
    simp [live, slice] at rejected

private def walkThread (m : LinkedMap K) (s : Segment K) (id : CellId) :
    Nat → Option (List (CellId × Trapezoid K))
  | 0 => none
  | fuel + 1 => do
    let cell ← m.history.cell? id
    let top ← cell.top
    if top.y = s.upper.y then
      some [(id, cell)]
    else if top.y < s.upper.y then
      let next ← m.nextAbove id top.y (s.xAt top.y)
      let rest ← walkThread m s next fuel
      some ((id, cell) :: rest)
    else none

/-- Trace an inserted segment from the cell entered at its lower endpoint.
The caller has already opened any new endpoint walls. -/
def findThreadFrom (m : LinkedMap K) (s : Segment K) (id : CellId) :
    Option (List (CellId × Trapezoid K)) :=
  m.walkThread s id m.history.nodes.size

/-- A successful traversal can be described as a nonempty chain terminating
at the upper endpoint wall. Its rows retain the old cell geometry for cutting. -/
inductive ThreadPath (m : LinkedMap K) (s : Segment K) :
    CellId → List (CellId × Trapezoid K) → Prop where
  | last {id cell top} : m.history.cell? id = some cell → cell.top = some top →
      top.y = s.upper.y → ThreadPath m s id [(id, cell)]
  | step {id cell top next rest} : m.history.cell? id = some cell → cell.top = some top →
      top.y < s.upper.y → m.nextAbove id top.y (s.xAt top.y) = some next →
      ThreadPath m s next rest → ThreadPath m s id ((id, cell) :: rest)

private theorem walkThread_of_path {m : LinkedMap K} {s : Segment K} {id thread}
    (h : m.ThreadPath s id thread) {fuel} (enough : thread.length ≤ fuel) :
    m.walkThread s id fuel = some thread := by
  induction h generalizing fuel with
  | last hcell htop he =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => simp [walkThread, hcell, htop, he, Option.bind]
  | step hcell htop hbelow hnext _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at enough
      simp [walkThread, hcell, htop, hbelow, hbelow.ne, hnext, ih enough, Option.bind]

theorem findThreadFrom_of_path {m : LinkedMap K} {s : Segment K} {id thread}
    (h : m.ThreadPath s id thread) (enough : thread.length ≤ m.history.nodes.size) :
    m.findThreadFrom s id = some thread := walkThread_of_path h enough

private theorem path_of_walkThread {m : LinkedMap K} {s : Segment K} {id fuel thread}
    (h : m.walkThread s id fuel = some thread) :
    m.ThreadPath s id thread ∧ thread.length ≤ fuel := by
  induction fuel generalizing id thread with
  | zero => simp [walkThread] at h
  | succ fuel ih =>
    cases hc : m.history.cell? id with
    | none => simp [walkThread, hc, Option.bind] at h
    | some cell =>
      cases ht : cell.top with
      | none => simp [walkThread, hc, ht, Option.bind] at h
      | some top =>
        by_cases he : top.y = s.upper.y
        · have rows : [(id, cell)] = thread := by simpa [walkThread, hc, ht, he, Option.bind] using h
          subst thread
          exact ⟨.last hc ht he, by simp⟩
        by_cases hs : top.y < s.upper.y
        · cases hn : m.nextAbove id top.y (s.xAt top.y) with
          | none => simp [walkThread, hc, ht, he, hs, hn, Option.bind] at h
          | some next =>
            cases hr : m.walkThread s next fuel with
            | none => simp [walkThread, hc, ht, he, hs, hn, hr, Option.bind] at h
            | some rest =>
              have rows : (id, cell) :: rest = thread := by
                simpa [walkThread, hc, ht, he, hs, hn, hr, Option.bind] using h
              subst thread
              obtain ⟨path, length⟩ := ih hr
              exact ⟨.step hc ht hs hn path, Nat.succ_le_succ length⟩
        · simp [walkThread, hc, ht, he, hs, Option.bind] at h

/-- The traversal returns exactly a certified chain that fits its node budget. -/
theorem findThreadFrom_spec {m : LinkedMap K} {s : Segment K} {id thread} :
    m.findThreadFrom s id = some thread ↔
      m.ThreadPath s id thread ∧ thread.length ≤ m.history.nodes.size :=
  ⟨path_of_walkThread, fun ⟨path, enough⟩ => findThreadFrom_of_path path enough⟩

def liveSuccessors (history : TrapezoidMap K) (id : CellId) : List CellId :=
  match history.nodes[id]? with
  | some (.sink _) => [id]
  | some (.x _ left right) => [left, right]
  | _ => []

def addLink (id : CellId) (ids : List CellId) : List CellId :=
  if id ∈ ids then ids else id :: ids

def connectIfShared (history : TrapezoidMap K) (links : Array NeighborLinks)
    (lower upper : CellId) : Array NeighborLinks :=
  match history.cell? lower, history.cell? upper with
  | some a, some b =>
    if lower != upper && a.sharesWallAbove b then
      let links := links.modify lower fun ns => { ns with above := addLink upper ns.above }
      links.modify upper fun ns => { ns with below := addLink lower ns.below }
    else links
  | _, _ => links

/-- An old horizontal adjacency can produce at most four new adjacencies.
Replacing it at both ends also removes references to its retired sinks. -/
def repairEdge (history : TrapezoidMap K) (links : Array NeighborLinks)
    (lower upper : CellId) : Array NeighborLinks :=
  let links := links.modify lower fun ns => { ns with above := ns.above.erase upper }
  let links := links.modify upper fun ns => { ns with below := ns.below.erase lower }
  (liveSuccessors history lower).foldl (fun links a =>
    (liveSuccessors history upper).foldl (fun links b => connectIfShared history links a b) links) links

theorem connectIfShared_size (history : TrapezoidMap K) (links : Array NeighborLinks)
    (lower upper : CellId) : (connectIfShared history links lower upper).size = links.size := by
  unfold connectIfShared
  split <;> simp [apply_ite]

theorem repairEdge_size (history : TrapezoidMap K) (links : Array NeighborLinks)
    (lower upper : CellId) : (repairEdge history links lower upper).size = links.size := by
  unfold repairEdge
  rw [foldl_array_size]
  · simp
  · intro links lo
    rw [foldl_array_size]
    exact fun a hi => connectIfShared_size history a lo hi

private theorem pushLinks_size (links : Array NeighborLinks) (xs : List Nat) :
    (xs.foldl (fun ls _ => ls.push {}) links).size = links.size + xs.length := by
  simp

/-- Install the cut and repair only links that touched the old thread. A merged
sink can inherit its lower and upper links from different old cells. -/
def cutThread (m : LinkedMap K) (s : Segment K) (thread : List (CellId × Trapezoid K)) : LinkedMap K :=
  let affected := thread.map fun (id, _) => (id, m.links[id]?.getD {})
  let history := m.history.applyThread s thread
  let links := (List.range (history.nodes.size - m.links.size)).foldl
    (fun links _ => links.push {}) m.links
  let links := affected.foldl (fun links (id, old) =>
    let links := old.below.foldl (fun links i => repairEdge history links i id) links
    let links := old.above.foldl (fun links i => repairEdge history links id i) links
    links.setIfInBounds id {}) links
  ⟨history, links⟩

@[simp] theorem cutThread_history (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) :
    (m.cutThread s thread).history = m.history.applyThread s thread := rfl

theorem cutThread_aligned (m : LinkedMap K) (s : Segment K)
    (thread : List (CellId × Trapezoid K)) (h : m.links.size = m.history.nodes.size) :
    (m.cutThread s thread).links.size = (m.cutThread s thread).history.nodes.size := by
  simp only [cutThread]
  rw [foldl_array_size]
  · simp only [pushLinks_size, List.length_range, TrapezoidMap.applyThread_nodes_size, h]
    omega
  · rintro links ⟨id, old⟩
    simp [foldl_array_size, repairEdge_size]

def prepareUpper (m : LinkedMap K) (s : Segment K) (start : CellId) (fresh : Bool) :
    Option (LinkedMap K) :=
  if fresh then do
    let id ← m.history.locateAlongFrom start s.upper ⟨-s.direction.x, -s.direction.y⟩
    m.openWall id s.upper
  else some m

def prepareLower (m : LinkedMap K) (s : Segment K) (start : CellId) (fresh : Bool) :
    Option (LinkedMap K × CellId) :=
  if fresh then do
    let id ← m.history.locateAlongFrom start s.lower s.direction
    let prepared ← m.openWall id s.lower
    some (prepared, m.history.nodes.size + 1)
  else do
    let id ← m.history.locateAlongFrom start s.lower s.direction
    some (m, id)

/-- Insert from caller-supplied search nodes. The endpoint flags indicate where
horizontal walls are needed. A cached node can be a former sink because all
splits and cuts preserve history indices. -/
def insertFrom (m : LinkedMap K) (s : Segment K) (upperStart lowerStart : CellId)
    (upperIsNew lowerIsNew : Bool) : Option (LinkedMap K) := do
  let upperStage ← m.prepareUpper s upperStart upperIsNew
  let (prepared, start) ← upperStage.prepareLower s lowerStart lowerIsNew
  let thread ← prepared.findThreadFrom s start
  some (prepared.cutThread s thread)

def insert (m : LinkedMap K) (s : Segment K) (upperIsNew lowerIsNew : Bool) : Option (LinkedMap K) :=
  m.insertFrom s 0 0 upperIsNew lowerIsNew

end LinkedMap
end Seidel
