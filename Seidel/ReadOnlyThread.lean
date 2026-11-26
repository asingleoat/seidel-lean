import Seidel.SearchRays

namespace Seidel.LinkedMap

/-- Direction of a read-only traversal of an unrevealed segment. -/
inductive SweepDir where
  | up | down
  deriving DecidableEq

namespace SweepDir

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def level {R : Type} [Neg R] (d : SweepDir) (y : R) : R := match d with
  | .up => y | .down => -y

def start (d : SweepDir) (s : Segment K) := match d with
  | .up => s.lower | .down => s.upper

def finish (d : SweepDir) (s : Segment K) := match d with
  | .up => s.upper | .down => s.lower

def vector {R : Type} [Ring R] [LT R] (d : SweepDir) (s : Segment R) : Point R := match d with
  | .up => s.direction | .down => ⟨-s.direction.x,-s.direction.y⟩

def entry (d : SweepDir) (c : Trapezoid K) := match d with
  | .up => c.bottom | .down => c.top

def exitWall (d : SweepDir) (c : Trapezoid K) := match d with
  | .up => c.top | .down => c.bottom

def reverse : SweepDir → SweepDir
  | .up => .down | .down => .up

private theorem bounds_iff (d : SweepDir) (c : Trapezoid K) (y : K) :
    c.BetweenWalls y ↔
      (d.entry c).elim True (fun p => d.level p.y < d.level y) ∧
      (d.exitWall c).elim True (fun p => d.level y < d.level p.y) := by
  cases d <;> cases hb : c.bottom <;> cases ht : c.top <;>
    simp [Trapezoid.BetweenWalls,entry,exitWall,level,hb,ht,and_comm]

private theorem closed_iff (d : SweepDir) (c : Trapezoid K) (y : K) :
    c.BetweenWallsClosed y ↔
      (d.entry c).elim True (fun p => d.level p.y ≤ d.level y) ∧
      (d.exitWall c).elim True (fun p => d.level y ≤ d.level p.y) := by
  cases d <;> cases hb : c.bottom <;> cases ht : c.top <;>
    simp [Trapezoid.BetweenWallsClosed,entry,exitWall,level,hb,ht,and_comm]

private theorem height_iff (d : SweepDir) (s : Segment K) (y : K) :
    s.StrictHeight y ↔ d.level (d.start s).y < d.level y ∧ d.level y < d.level (d.finish s).y := by
  cases d <;> simp [Segment.StrictHeight,start,finish,level,and_comm]

private theorem speed_pos (d : SweepDir) (s : Segment K) : 0 < d.level (d.vector s).y := by
  cases d <;> simpa [level,vector,Segment.direction] using sub_pos.mpr s.lower_lt_upper

private theorem at_step (d : SweepDir) (s : Segment K) (y ε : K) :
    (s.pointAt y).advance (d.vector s) ε = s.pointAt (y + ε*(d.vector s).y) := by
  cases d with
  | up => exact (s.pointAt_advance_direction ..).symm
  | down =>
    have h := s.pointAt_advance_direction y (-ε)
    simpa [vector,Point.advance,neg_mul,mul_neg] using h.symm

omit [IsStrictOrderedRing K] in
private theorem level_step (d : SweepDir) (s : Segment K) (y ε : K) :
    d.level (y + ε*(d.vector s).y) = d.level y + ε*d.level (d.vector s).y := by
  cases d <;> simp [level,vector,add_comm]

private theorem endpoint_at (d : SweepDir) (s : Segment K) : s.pointAt (d.start s).y = d.start s := by
  cases d <;> simp [start]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem level_inj (d : SweepDir) : Function.Injective (d.level (R := K)) := by
  cases d <;> simp [level,Function.Injective]

private theorem weakSlice {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (good : m.CorrectPrefix edges) (nc : ∀ t ∈ edges, s.NonCrossing t)
    {id c a y} (live : m.history.cell? id = some c) (ha : s.StrictHeight a)
    (sample : c.Interior (s.pointAt a)) (hy : s.StrictHeight y) (closed : c.BetweenWallsClosed y) :
    c.OpenSlice y (s.xAt y) := by
  have h := (c.interior_iff_betweenWalls _).mp sample
  have bound := good.bounds live
  have weak : c.WeakInterior (s.pointAt y) := ⟨closed.1,closed.2,
    Trapezoid.cut_weak_side_bounds h.2 ha ⟨hy.1.le,hy.2.le⟩ (fun t side =>
      ⟨bound.strictHeight side h.1,(bound.side t side).2 y closed,nc t (bound.side t side).1⟩)⟩
  apply bound.openSlice_of_weak weak
  intro t ht hit
  rcases (nc t ht (s.pointAt y) ⟨hy.1.le,hy.2.le,rfl⟩ hit).1 with eq | eq
  · exact hy.1.ne' (congrArg Point.y eq)
  · exact hy.2.ne (congrArg Point.y eq)

private def adj (d : SweepDir) (ls : NeighborLinks) : List CellId := match d with
  | .up => ls.above | .down => ls.below

def nextCell (d : SweepDir) (m : LinkedMap K) (id : CellId) (y x : K) : Option CellId := do
  let ls ← m.links[id]?
  (d.adj ls).find? fun j => match m.history.cell? j with
    | some c => decide (c.OpenSlice y x) | none => false

/-- The wall is traversed only when it precedes the far endpoint. -/
def crossingWall {R : Type} [Ring R] [LinearOrder R] (d : SweepDir) (s : Segment R)
    (c : Trapezoid R) : Option (Point R) := do
  let p ← d.exitWall c
  if d.level p.y < d.level (d.finish s).y then some p else none

/-- The destination cell and the origins of the intermediate horizontal walls, in traversal order. -/
structure Trace (K : Type) where
  dest : CellId
  walls : List (Point K)

def walk (d : SweepDir) (m : LinkedMap K) (s : Segment K) : Nat → CellId → Option (Trace K)
  | 0, _ => none
  | fuel+1, id => do
    let c ← m.history.cell? id
    match d.crossingWall s c with
    | none => return ⟨id,[]⟩
    | some p =>
      let j ← d.nextCell m id p.y (s.xAt p.y)
      let rest ← d.walk m s fuel j
      return ⟨rest.dest,p :: rest.walls⟩

/-- Follow neighbor links in the unchanged map from a known directional start cell. -/
def trace (d : SweepDir) (m : LinkedMap K) (s : Segment K) (id : CellId) : Option (Trace K) :=
  d.walk m s m.history.nodes.size id

private theorem crossing_some {d : SweepDir} {s : Segment K} {c : Trapezoid K} {p : Point K} :
    d.crossingWall s c = some p ↔ d.exitWall c = some p ∧ d.level p.y < d.level (d.finish s).y := by
  cases h : d.exitWall c with
  | none => simp [crossingWall,h]
  | some q => by_cases lt : d.level q.y < d.level (d.finish s).y <;> simp [crossingWall,h,lt] <;> grind

omit [IsStrictOrderedRing K] in
private theorem origin {m : LinkedMap K} {edges : List (Segment K)} (good : m.CorrectPrefix edges)
    {id c p} (live : m.history.cell? id = some c) (wall : c.bottom = some p ∨ c.top = some p) :
    IsVertex edges p := by simpa using (good.bounds live).wall p wall

private theorem endpoint_clear (d : SweepDir) {edges : List (Segment K)} {s : Segment K}
    (nc : ∀ t ∈ edges, s.NonCrossing t) {y : K} (lo : d.level (d.start s).y ≤ d.level y)
    (hi : d.level y < d.level (d.finish s).y) :
    ∃ r : K, 0 < r ∧ ∀ ε, 0 < ε → ε < r →
      s.StrictHeight (y + ε*(d.vector s).y) ∧
      ¬OnMapBoundary edges ((s.pointAt y).advance (d.vector s) ε) := by
  classical
  have pos := d.speed_pos s
  let cap := (d.level (d.finish s).y - d.level y) / d.level (d.vector s).y
  have cp : 0 < cap := div_pos (sub_pos.mpr hi) pos
  have span (ε : K) (he : 0 < ε) (small : ε < cap) : s.StrictHeight (y + ε*(d.vector s).y) := by
    rw [d.height_iff, d.level_step]
    exact ⟨lo.trans_lt (lt_add_of_pos_right _ (mul_pos he pos)), by
      have := (lt_div_iff₀ pos).mp small
      grind⟩
  have nonzero : (d.vector s).y ≠ 0 := by
    intro eq
    rw [eq] at pos
    cases d <;> simp [level] at pos
  obtain ⟨r,hr,off⟩ := short_ray_off_all_prefixes edges.toFinset (s.pointAt y) (d.vector s) nonzero
    ⟨cap,cp,fun ε he small t mem hit => by
      have sy := span ε he small
      rw [d.at_step] at hit
      rcases (nc t (List.mem_toFinset.mp mem) _ ⟨sy.1.le,sy.2.le,rfl⟩ hit).1 with eq | eq
      · exact sy.1.ne' (congrArg Point.y eq)
      · exact sy.2.ne (congrArg Point.y eq)⟩
  refine ⟨min r cap,lt_min hr cp,fun ε he small => ⟨span ε he (lt_min_iff.mp small).2,?_⟩⟩
  exact fun bad => off ε he (lt_min_iff.mp small).1 _ (Finset.Subset.refl _)
    ((onMapBoundary_congr (fun t => (by simp : t ∈ edges ↔ t ∈ edges.toFinset.toList)) _).mp bad)

/-- A certificate that the open segment actually visits a live cell. -/
private def Visits (m : LinkedMap K) (s : Segment K) (id : CellId) : Prop :=
  ∃ c y, m.history.cell? id = some c ∧ s.StrictHeight y ∧ c.Interior (s.pointAt y)

private theorem ray_cell (d : SweepDir) {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (good : m.CorrectPrefix edges) (nc : ∀ t ∈ edges, s.NonCrossing t) {y : K}
    (lo : d.level (d.start s).y ≤ d.level y) (hi : d.level y < d.level (d.finish s).y) :
    ∃ id c r, m.history.cell? id = some c ∧ 0 < r ∧
      ∀ ε, 0 < ε → ε < r → s.StrictHeight (y+ε*(d.vector s).y) ∧
        c.Interior ((s.pointAt y).advance (d.vector s) ε) := by
  obtain ⟨a,ha,off⟩ := d.endpoint_clear nc lo hi
  obtain ⟨id,c,b,hc,hb,inside⟩ := good.realizes_map.exists_cell_on_ray (s.pointAt y) (d.vector s) ha
    (fun ε he small => (off ε he small).2)
  exact ⟨id,c,min a b,hc,lt_min ha hb,fun ε he small =>
    ⟨(off ε he (lt_min_iff.mp small).1).1,inside ε he (lt_min_iff.mp small).2⟩⟩

theorem nonhorizontal (d : SweepDir) (s : Segment K) : (d.vector s).y ≠ 0 := by
  intro h
  have pos := d.speed_pos s
  rw [h] at pos
  cases d <;> simp [level] at pos

/-- A missing edge starts with a short open ray clear of the fixed map boundary. -/
theorem start_ray_off_boundary (d : SweepDir) {edges : List (Segment K)} {s : Segment K}
    (nc : ∀ t ∈ edges, s.NonCrossing t) :
    ∃ r : K, 0 < r ∧ ∀ ε, 0 < ε → ε < r →
      ¬ OnMapBoundary edges ((d.start s).advance (d.vector s) ε) := by
  have lt : d.level (d.start s).y < d.level (d.finish s).y := by
    cases d <;> simpa [start, finish, level] using s.lower_lt_upper
  obtain ⟨r, hr, off⟩ := d.endpoint_clear nc le_rfl lt
  exact ⟨r, hr, fun ε he small => by simpa only [d.endpoint_at] using (off ε he small).2⟩

private theorem start_visits (d : SweepDir) {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (good : m.CorrectPrefix edges) (nc : ∀ t ∈ edges, s.NonCrossing t) :
    ∃ id, m.history.locateAlongFrom 0 (d.start s) (d.vector s) = some id ∧ Visits m s id := by
  have lt : d.level (d.start s).y < d.level (d.finish s).y := by cases d <;> simpa [start,finish,level] using s.lower_lt_upper
  obtain ⟨id,c,r,live,hr,along⟩ := d.ray_cell good nc le_rfl lt
  refine ⟨id, TrapezoidMap.Locates.locateAlong_of_ray good.locates (d.nonhorizontal s) hr (fun ε he small =>
    ⟨c,live, by simpa only [d.endpoint_at] using (along ε he small).2⟩),?_⟩
  obtain ⟨ε,he,small⟩ := exists_between hr
  obtain ⟨strict,inside⟩ := along ε he small
  exact ⟨c,_,live,strict,by rwa [d.at_step] at inside⟩

private theorem cap_of_sample (d : SweepDir) {s : Segment K} {c : Trapezoid K} {y : K}
    (h : c.Interior (s.pointAt y)) : (d.exitWall c).elim True (fun p => d.level y < d.level p.y) :=
  ((d.bounds_iff c y).mp ⟨h.1,h.2.1⟩).2

private theorem crossing_facts (d : SweepDir) {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (good : m.CorrectPrefix edges) (nc : ∀ t ∈ edges, s.NonCrossing t)
    (heights : DistinctVertexHeights edges) {id c p} (vis : Visits m s id)
    (hc : m.history.cell? id = some c) (hp : d.crossingWall s c = some p) :
    CrossesExtension edges s p ∧ c.OpenSlice p.y (s.xAt p.y) := by
  obtain ⟨c',a,hc',sa,inside⟩ := vis
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨wall,before⟩ := crossing_some.mp hp
  have ⟨startA,_⟩ := (d.height_iff s a).mp sa
  have ⟨floorA,capA⟩ := (d.bounds_iff _ a).mp ⟨inside.1,inside.2.1⟩
  have aP : d.level a < d.level p.y := by simpa [wall] using capA
  have strict := (d.height_iff s p.y).mpr ⟨startA.trans aP,before⟩
  have closed : c'.BetweenWallsClosed p.y := (d.closed_iff _ _).mpr ⟨by
    cases he : d.entry c' with
    | none => trivial
    | some b => exact (show d.level b.y < d.level a by simpa [he] using floorA).le.trans aP.le,
    by simp [wall]⟩
  have slice := weakSlice good nc hc sa inside strict closed
  have facet := good.realizes_map.facetOn hc ((c'.onFacet_iff (s.pointAt p.y)).mpr
    ⟨Trapezoid.weakInterior_of_slice closed slice,fun bad => (lt_irrefl (d.level p.y))
      (by simpa [wall] using d.cap_of_sample bad)⟩)
  have vert := origin good hc (p := p) (by cases d with
                                           | up => exact Or.inr wall
                                           | down => exact Or.inl wall)
  refine ⟨⟨vert,strict,?_⟩,slice⟩
  rcases (onMapBoundary_iff_vertices ..).mp facet with ⟨t,mem,hit⟩ | ⟨v,hv,ext⟩
  · rcases (nc t mem (s.pointAt p.y) ⟨strict.1.le,strict.2.le,rfl⟩ hit).1 with eq|eq
    · have yy := congrArg Point.y eq
      exact (strict.1.ne' yy).elim
    · have yy := congrArg Point.y eq
      exact (strict.2.ne yy).elim
  · have eq := heights p v vert hv ext.1
    subst v
    exact ext

omit [IsStrictOrderedRing K] in
private theorem adjacent_iff (d : SweepDir) {m : LinkedMap K} (good : m.NeighborsCorrect)
    {id} (live : ∃ c, m.history.cell? id = some c) :
    ∃ ls, m.links[id]? = some ls ∧ ∀ j, j ∈ d.adj ls ↔
      ∃ c e p, m.history.cell? id = some c ∧ m.history.cell? j = some e ∧
        d.exitWall c = some p ∧ d.entry e = some p ∧ ∃ x, c.OpenSlice p.y x ∧ e.OpenSlice p.y x := by
  obtain ⟨ls,hl,_,_,_,_,below,above⟩ := good id live
  refine ⟨ls,hl,fun j => ?_⟩
  cases d with
  | up =>
    rw [show SweepDir.up.adj ls = ls.above from rfl,above]
    constructor
    · rintro ⟨c,e,hc,he,p,hp,hp',w⟩
      exact ⟨c,e,p,hc,he,hp,hp',w⟩
    · rintro ⟨c,e,p,hc,he,hp,hp',w⟩
      exact ⟨c,e,hc,he,p,hp,hp',w⟩
  | down =>
    rw [show SweepDir.down.adj ls = ls.below from rfl,below]
    constructor
    · rintro ⟨e,c,he,hc,p,hp',hp,x,ex,cx⟩
      exact ⟨c,e,p,hc,he,hp,hp',x,cx,ex⟩
    · rintro ⟨c,e,p,hc,he,hp,hp',x,cx,ex⟩
      exact ⟨e,c,he,hc,p,hp',hp,x,ex,cx⟩

omit [IsStrictOrderedRing K] in
private theorem aligned_neighbor (d : SweepDir) {m : LinkedMap K} (good : m.NeighborsCorrect)
    {id c j e p x} (live : m.history.cell? id = some c) (wall : d.exitWall c = some p)
    (other : m.history.cell? j = some e) (adjacent : d.entry e = some p)
    (here : c.OpenSlice p.y x) (there : e.OpenSlice p.y x) :
    ∃ k f, d.nextCell m id p.y x = some k ∧ m.history.cell? k = some f ∧
      d.entry f = some p ∧ f.OpenSlice p.y x := by
  obtain ⟨ls,hl,links⟩ := d.adjacent_iff good ⟨c,live⟩
  have mem := (links j).mpr ⟨c,e,p,live,other,wall,adjacent,x,here,there⟩
  cases found : d.nextCell m id p.y x with
  | none =>
    simp [nextCell,hl] at found
    simpa [other,there] using found j mem
  | some k =>
    have tagged := found
    simp only [nextCell,hl] at tagged
    obtain ⟨u,f,v,hu,hf,hv,ent,_⟩ := (links k).mp (List.mem_of_find?_eq_some tagged)
    obtain rfl := Option.some.inj (hu.symm.trans live)
    obtain rfl := Option.some.inj (hv.symm.trans wall)
    exact ⟨k,f,rfl,hf,ent,by simpa [hf] using List.find?_some tagged⟩

private theorem visits_entry (d : SweepDir) {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (good : m.CorrectPrefix edges) {j c p} (live : m.history.cell? j = some c) (entryAt : d.entry c = some p)
    (atWall : c.OpenSlice p.y (s.xAt p.y)) (sy : s.StrictHeight p.y) :
    ∃ a, s.StrictHeight a ∧ c.Interior (s.pointAt a) ∧ d.level p.y < d.level a := by
  obtain ⟨w,hw⟩ := good.realizes_map.nonempty live
  obtain ⟨enter,cap⟩ := (d.bounds_iff c w.y).mp ⟨hw.1,hw.2.1⟩
  have wp : d.level p.y < d.level w.y := by simpa [entryAt] using enter
  obtain ⟨startP,pEnd⟩ := (d.height_iff s p.y).mp sy
  let capY := min (d.level w.y) (d.level (d.finish s).y)
  have capPos : 0 < capY - d.level p.y := sub_pos.mpr (lt_min wp pEnd)
  let wide : Trapezoid K := { c with bottom := none, top := none }
  obtain ⟨r,hr,along⟩ := wide.interior_stays_along (s.pointAt p.y) (d.vector s) ⟨trivial,trivial,atWall⟩
  obtain ⟨ε,he,small⟩ := exists_between (lt_min hr (div_pos capPos (d.speed_pos s)))
  let a := p.y + ε*(d.vector s).y
  have pa : d.level p.y < d.level a := (d.level_step s p.y ε).symm ▸
    lt_add_of_pos_right _ (mul_pos he (d.speed_pos s))
  have before : d.level a < capY := by
    rw [show a = p.y + ε*(d.vector s).y from rfl,d.level_step]
    have h := (lt_div_iff₀ (d.speed_pos s)).mp (lt_min_iff.mp small).2
    grind
  have sides := (along ε he (lt_min_iff.mp small).1).2.2
  rw [d.at_step] at sides
  refine ⟨a,(d.height_iff s a).mpr ⟨startP.trans pa,(lt_min_iff.mp before).2⟩,?_,pa⟩
  apply (c.interior_iff_betweenWalls _).mpr
  refine ⟨(d.bounds_iff c a).mpr ⟨by simpa [entryAt] using pa,?_⟩,sides⟩
  cases h : d.exitWall c with
  | none => trivial
  | some v => exact (lt_min_iff.mp before).1.trans (by simpa [h] using cap)

private theorem step_visits (d : SweepDir) {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (good : m.CorrectPrefix edges) (nc : ∀ t ∈ edges, s.NonCrossing t)
    (heights : DistinctVertexHeights edges) {id c p} (vis : Visits m s id)
    (hc : m.history.cell? id = some c) (hp : d.crossingWall s c = some p) :
    ∃ j e a, d.nextCell m id p.y (s.xAt p.y) = some j ∧ m.history.cell? j = some e ∧
      s.StrictHeight a ∧ e.Interior (s.pointAt a) ∧ d.level p.y < d.level a := by
  obtain ⟨cross,here⟩ := d.crossing_facts good nc heights vis hc hp
  obtain ⟨ent,ex⟩ := (d.height_iff s p.y).mp cross.2.1
  obtain ⟨j,e,r,live,hr,passes⟩ := d.ray_cell good nc ent.le ex
  have weak := e.weakInterior_of_ray (s.pointAt p.y) (d.vector s) hr (fun ε he small => (passes ε he small).2)
  have off (t : Segment K) (mem : t ∈ edges) : ¬ t.OnSegment (s.pointAt p.y) := by
    intro hit
    rcases (nc t mem (s.pointAt p.y) ⟨cross.2.1.1.le,cross.2.1.2.le,rfl⟩ hit).1 with eq|eq
    · have eq' := congrArg Point.y eq
      exact cross.2.1.1.ne' eq'
    · have eq' := congrArg Point.y eq
      exact cross.2.1.2.ne eq'
  have nextSlice := (good.bounds live).openSlice_of_weak weak off
  have noInt : ¬ e.Interior (s.pointAt p.y) := fun h => good.realizes_map.interiorOff live h
    ((onMapBoundary_iff_vertices ..).mpr (Or.inr ⟨p,cross.1,cross.2.2⟩))
  obtain ⟨ε,he,small⟩ := exists_between hr
  have later := (passes ε he small).2
  rw [d.at_step] at later
  have cap := d.cap_of_sample later
  rw [d.level_step] at cap
  have capBase : (d.exitWall e).elim True (fun t => d.level p.y < d.level t.y) := by
    cases h : d.exitWall e with
    | none => trivial
    | some v => exact (lt_add_of_pos_right _ (mul_pos he (d.speed_pos s))).trans (by simpa [h] using cap)
  have floor := ((d.closed_iff e p.y).mp ⟨weak.1,weak.2.1⟩).1
  have atP : d.entry e = some p := by
    have notFloor : ¬ (d.entry e).elim True (fun v => d.level v.y < d.level p.y) := fun f =>
      noInt ((e.interior_iff_betweenWalls _).mpr ⟨(d.bounds_iff e p.y).mpr ⟨f,capBase⟩,nextSlice⟩)
    cases h : d.entry e with
    | none => simp [h] at notFloor
    | some v =>
      have eq := le_antisymm (show d.level v.y ≤ d.level p.y by simpa [h] using floor)
        (by simpa [h] using notFloor)
      have vOld := origin good live (p := v) (by cases d with
                                                 | up => exact Or.inl h
                                                 | down => exact Or.inr h)
      rw [heights v p vOld cross.1 (d.level_inj eq)]
  obtain ⟨k,f,found,hf,hEntry,hSlice⟩ := d.aligned_neighbor good.neighbors hc (crossing_some.mp hp).1 live atP here nextSlice
  obtain ⟨a,sa,inside,pa⟩ := d.visits_entry good hf hEntry hSlice cross.2.1
  exact ⟨k,f,a,found,hf,sa,inside,pa⟩

private theorem terminal (d : SweepDir) {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (good : m.CorrectPrefix edges) (nc : ∀ t ∈ edges, s.NonCrossing t) {id c} (vis : Visits m s id)
    (hc : m.history.cell? id = some c) (done : d.crossingWall s c = none) :
    m.history.locateAlongFrom 0 (d.finish s) (d.reverse.vector s) = some id := by
  obtain ⟨e,a,he,sa,inside⟩ := vis
  obtain rfl := Option.some.inj (he.symm.trans hc)
  have ⟨loA,hiA⟩ := (d.height_iff s a).mp sa
  have floor := ((d.bounds_iff _ _).mp ((e.interior_iff_betweenWalls _).mp inside).1).1
  have finishAt : s.pointAt (d.finish s).y = d.finish s := by cases d <;> simp [finish]
  have dirNeg : d.level (d.reverse.vector s).y = -(d.level (d.vector s).y) := by cases d <;> simp [reverse,vector,level]
  let cap := (d.level (d.finish s).y - d.level a)/d.level (d.vector s).y
  have hcPos : 0 < cap := div_pos (sub_pos.mpr hiA) (d.speed_pos s)
  apply TrapezoidMap.Locates.locateAlong_of_ray good.locates (d.reverse.nonhorizontal s) hcPos
  intro ε hε small
  let y := (d.finish s).y + ε * (d.reverse.vector s).y
  have hy : d.level y = d.level (d.finish s).y - ε * d.level (d.vector s).y := by
    cases d <;> simp [y,level,reverse,vector,finish,sub_eq_add_neg,add_comm]
  have limit := (lt_div_iff₀ (d.speed_pos s)).mp small
  have ay : d.level a < d.level y := by grind
  have yEnd : d.level y < d.level (d.finish s).y := by rw [hy]; exact sub_lt_self _ (mul_pos hε (d.speed_pos s))
  have strict := (d.height_iff s y).mpr ⟨loA.trans ay,yEnd⟩
  have inY : e.BetweenWalls y := (d.bounds_iff e y).mpr ⟨by
    cases h : d.entry e with
    | none => trivial
    | some w => exact (show d.level w.y < d.level a by simpa [h,Segment.pointAt] using floor).trans ay,by
    cases h : d.exitWall e with
    | none => trivial
    | some w =>
      have fin : d.level (d.finish s).y ≤ d.level w.y := by simpa [crossingWall,h] using done
      exact yEnd.trans_le fin⟩
  rw [← finishAt,d.reverse.at_step]
  exact ⟨e,hc,(e.interior_iff_betweenWalls _).mpr ⟨inY,weakSlice good nc hc sa inside strict inY.closed⟩⟩

/-- The terminal ID is the inward directional sink at the far endpoint.
Each comparison that successfully follows a wall consumes a distinct old
extension whose origin lies in the segment's strict height range. -/
theorem trace_correct (d : SweepDir) {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (good : m.CorrectPrefix edges) (nc : ∀ t ∈ edges, s.NonCrossing t)
    (heights : DistinctVertexHeights edges) {id : CellId}
    (seed : m.history.locateAlongFrom 0 (d.start s) (d.vector s) = some id) :
    ∃ out, d.trace m s id = some out ∧
      m.history.locateAlongFrom 0 (d.finish s) (d.reverse.vector s) = some out.dest ∧
      out.walls.Pairwise (fun p q => d.level p.y < d.level q.y) ∧
      ∀ p ∈ out.walls, CrossesExtension edges s p := by
  classical
  let endLevel := d.level (d.finish s).y
  let key (i : CellId) := ((m.history.cell? i).bind (d.crossingWall s)).elim endLevel (fun p => d.level p.y)
  let greater (i : CellId) := (Finset.range m.history.nodes.size).filter (fun j => key i < key j)
  have decrease {i j : CellId} (less : key i < key j) (hj : j < m.history.nodes.size) :
      (greater j).card < (greater i).card := by
    have subset : greater j ⊆ greater i := fun k hk => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hk).1,less.trans (Finset.mem_filter.mp hk).2⟩
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset subset).mpr ⟨j,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,less⟩,fun bad => (lt_irrefl _) (Finset.mem_filter.mp bad).2⟩)
  have prove (fuel : Nat) : ∀ i c a, m.history.cell? i = some c → s.StrictHeight a →
      c.Interior (s.pointAt a) → (greater i).card < fuel →
      ∃ out, d.walk m s fuel i = some out ∧
        m.history.locateAlongFrom 0 (d.finish s) (d.reverse.vector s) = some out.dest ∧
        out.walls.Pairwise (fun p q => d.level p.y < d.level q.y) ∧
        ∀ p ∈ out.walls, d.level a < d.level p.y ∧ CrossesExtension edges s p := by
    induction fuel with
    | zero => intro i c a live strict inside rank; omega
    | succ fuel ih =>
      intro i c a live strict inside rank
      have visited : Visits m s i := ⟨c,a,live,strict,inside⟩
      cases wall : d.crossingWall s c with
      | none =>
        exact ⟨⟨i,[]⟩,by simp [walk,live,wall],d.terminal good nc visited live wall,by simp,by simp⟩
      | some p =>
        have ap : d.level a < d.level p.y := by simpa [(crossing_some.mp wall).1] using d.cap_of_sample inside
        obtain ⟨j,e,b,found,hj,sb,next,pb⟩ := d.step_visits good nc heights visited live wall
        have keyI : key i = d.level p.y := by simp [key,live,wall,Option.bind]
        have keyJ : d.level p.y < key j := by
          cases h : d.crossingWall s e with
          | none =>
            simpa [key,hj,h,Option.bind,endLevel] using (crossing_some.mp wall).2
          | some q =>
            have bq : d.level b < d.level q.y := by simpa [(crossing_some.mp h).1] using d.cap_of_sample next
            simpa [key,hj,h,Option.bind] using pb.trans bq
        have dec := decrease (keyI ▸ keyJ) (TrapezoidMap.cell_lt_size hj)
        obtain ⟨tail,ran,dest,ordered,all⟩ := ih j e b hj sb next (by omega)
        refine ⟨⟨tail.dest,p::tail.walls⟩,by simp [walk,live,wall,found,ran],dest,
          List.pairwise_cons.mpr ⟨fun q hq => pb.trans (all q hq).1,ordered⟩,?_⟩
        intro q member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact ⟨ap,(d.crossing_facts good nc heights visited live wall).1⟩
        · exact ⟨ap.trans (pb.trans (all q inTail).1),(all q inTail).2⟩
  obtain ⟨startID,located,c,a,live,strict,inside⟩ := d.start_visits good nc
  obtain rfl := Option.some.inj (located.symm.trans seed)
  have within : startID < m.history.nodes.size := TrapezoidMap.cell_lt_size live
  have rank : (greater startID).card < m.history.nodes.size := by
    have sub : greater startID ⊆ Finset.range m.history.nodes.size := Finset.filter_subset _ _
    have proper := (Finset.ssubset_iff_of_subset sub).mpr ⟨startID,Finset.mem_range.mpr within,
      fun h => (lt_irrefl _) (Finset.mem_filter.mp h).2⟩
    simpa using Finset.card_lt_card proper
  obtain ⟨out,run,dest,ord,all⟩ := prove _ _ _ _ live strict inside rank
  exact ⟨out,run,dest,ord,fun p hp => (all p hp).2⟩

/-- Number of visited cells, counting the final cell in addition to each wall crossing. -/
def Trace.rows (out : Trace K) := out.walls.length + 1

/-- Any finite set of origins covering the actual crossings bounds the read-only walk. -/
theorem trace_rows_le (d : SweepDir) {m : LinkedMap K} {edges : List (Segment K)} {s : Segment K}
    (good : m.CorrectPrefix edges) (nc : ∀ t ∈ edges, s.NonCrossing t)
    (heights : DistinctVertexHeights edges) {id : CellId}
    (seed : m.history.locateAlongFrom 0 (d.start s) (d.vector s) = some id)
    {out : Trace K} (ran : d.trace m s id = some out)
    (walls : Finset (Point K)) (cover : ∀ p, CrossesExtension edges s p → p ∈ walls) :
    out.rows ≤ walls.card + 1 := by
  classical
  obtain ⟨v,run,_,ordered,all⟩ := d.trace_correct good nc heights seed
  obtain rfl := Option.some.inj (run.symm.trans ran)
  have distinct {p q : Point K} (lt : d.level p.y < d.level q.y) : p ≠ q := by
    rintro rfl
    exact lt_irrefl _ lt
  have nodup : v.walls.Nodup := ordered.imp distinct
  have sub : v.walls.toFinset ⊆ walls := fun p hp => cover p (all p (List.mem_toFinset.mp hp))
  exact Nat.add_le_add_right (by simpa [List.toFinset_card_of_nodup nodup] using Finset.card_le_card sub) 1

/-- Destination-only implementation. The counter includes the current cell
when the walk stops. Intermediate origins are only needed by the proof. -/
private def walkTo (d : SweepDir) (m : LinkedMap K) (s : Segment K) :
    Nat → CellId → Nat → Option (CellId × Nat)
  | 0, _, _ => none
  | fuel+1, id, count => do
    let c ← m.history.cell? id
    match d.crossingWall s c with
    | none => return (id,count+1)
    | some p =>
      let j ← d.nextCell m id p.y (s.xAt p.y)
      d.walkTo m s fuel j (count+1)

/-- Traverse a missing segment using bounded neighbor lists. Returns the
inward directional cell at the far endpoint and the number of visited rows. -/
def readOnlyThread (d : SweepDir) (m : LinkedMap K) (s : Segment K) (id : CellId) :
    Option (CellId × Nat) :=
  d.walkTo m s m.history.nodes.size id 0

omit [IsStrictOrderedRing K] in
private theorem walkTo_eq (d : SweepDir) (m : LinkedMap K) (s : Segment K) (fuel id count : Nat) :
    d.walkTo m s fuel id count = (d.walk m s fuel id).map (fun t => (t.dest,count+t.rows)) := by
  induction fuel generalizing id count with
  | zero => rfl
  | succ fuel ih =>
    cases live : m.history.cell? id with
    | none => simp [walkTo,walk,live]
    | some c =>
      cases hit : d.crossingWall s c with
      | none => simp [walkTo,walk,live,hit,Trace.rows]
      | some p =>
        cases found : d.nextCell m id p.y (s.xAt p.y) with
        | none => simp [walkTo,walk,live,hit,found]
        | some j =>
          cases rest : d.walk m s fuel j with
          | none => simp [walkTo,walk,live,hit,found,ih,rest]
          | some t =>
            simp [walkTo,walk,live,hit,found,ih,rest,Trace.rows]
            omega

omit [IsStrictOrderedRing K] in
theorem readOnlyThread_eq_trace (d : SweepDir) (m : LinkedMap K) (s : Segment K) (id : CellId) :
    d.readOnlyThread m s id = (d.trace m s id).map (fun t => (t.dest,t.rows)) := by
  simpa [readOnlyThread,trace] using d.walkTo_eq m s m.history.nodes.size id 0

/-- End-to-end success and the row budget for the implementation which
does not store the traversal path. -/
theorem readOnlyThread_correct (d : SweepDir) {m : LinkedMap K} {edges : List (Segment K)}
    {s : Segment K} (good : m.CorrectPrefix edges) (nc : ∀ t ∈ edges, s.NonCrossing t)
    (heights : DistinctVertexHeights edges) {startID : CellId}
    (seed : m.history.locateAlongFrom 0 (d.start s) (d.vector s) = some startID)
    (walls : Finset (Point K)) (cover : ∀ p, CrossesExtension edges s p → p ∈ walls) :
    ∃ dest rows, d.readOnlyThread m s startID = some (dest,rows) ∧
      m.history.locateAlongFrom 0 (d.finish s) (d.reverse.vector s) = some dest ∧
      1 ≤ rows ∧ rows ≤ walls.card+1 := by
  obtain ⟨out,run,found,_,_⟩ := d.trace_correct good nc heights seed
  exact ⟨out.dest,out.rows,by simp [readOnlyThread_eq_trace,run],found,Nat.le_add_left 1 _,
    d.trace_rows_le good nc heights seed run walls cover⟩

/-- The unresolved edge always has a directional start sink, including when
the starting endpoint is already a vertex of the fixed prefix. -/
theorem directional_start_exists (d : SweepDir) {m : LinkedMap K} {edges : List (Segment K)}
    {s : Segment K} (good : m.CorrectPrefix edges) (nc : ∀ t ∈ edges, s.NonCrossing t) :
    ∃ id, m.history.locateAlongFrom 0 (d.start s) (d.vector s) = some id := by
  obtain ⟨id,found,_⟩ := d.start_visits good nc
  exact ⟨id,found⟩

/-- At an uninserted vertex off the fixed map boundary, an incoming
directional hint can be passed straight to the next outgoing segment. -/
theorem change_direction_at_free_vertex {m : LinkedMap K} {edges : List (Segment K)}
    (good : m.CorrectPrefix edges) {q d e : Point K} (off : ¬OnMapBoundary edges q)
    (nonhorizontal : d.y ≠ 0) (nonhorizontal' : e.y ≠ 0) :
    m.history.locateAlongFrom 0 q d = m.history.locateAlongFrom 0 q e := by
  obtain ⟨id,c,live,inside⟩ := good.realizes_map.covers _ off
  have anyDir (v : Point K) (hv : v.y ≠ 0) : m.history.locateAlongFrom 0 q v = some id := by
    obtain ⟨r,hr,steps⟩ := c.interior_stays_along q v inside
    exact TrapezoidMap.Locates.locateAlong_of_ray good.locates hv hr (fun ε hε h =>
      ⟨c,live,steps ε hε h⟩)
  exact (anyDir d nonhorizontal).trans (anyDir e nonhorizontal').symm

end SweepDir
end Seidel.LinkedMap
