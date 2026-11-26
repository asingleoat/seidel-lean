import Seidel.IEEE.GuardedGraphHints
import Seidel.IEEE.GuardedGraphLayout
import Seidel.IEEE.GuardedAnchorRef

namespace Seidel.IEEE.Binary64.GuardedMap

open LinkedMap (SweepDir)
open private anchor enters buckets from Seidel.IEEE.GuardedMap
open private locate_endpoints from Seidel.IEEE.GuardedInsertRef
open private family_heights from Seidel.IEEE.GuardedGraphRef

/-- A refresh writes the current directional sinks at both ends of an edge. -/
def GraphHintsLocated {p : Polygon ℝ} [g : p.EdgeFamily] (ref : p.IndexedMap)
    (cache : Array (Option (CellId × CellId))) : Prop :=
  ∀ i : p.Index, ∀ {up down}, cache[i.val]?.join = some (up, down) →
    ref.map.history.locateAlongFrom 0 (g.edge i).upper (SweepDir.down.vector (g.edge i)) = some up ∧
    ref.map.history.locateAlongFrom 0 (g.edge i).lower (SweepDir.up.vector (g.edge i)) = some down

theorem GraphHintsLocated.valid {p : Polygon ℝ} [p.EdgeFamily] {ref : p.IndexedMap} {cache}
    (located : GraphHintsLocated ref cache) : GraphHintsValid ref cache := by
  intro i up down read
  have both := located i read
  exact ⟨.now both.1, .now both.2⟩

private theorem anchor_accepted {m : GuardedMap} {points : Array (Point Float)} {es : Array Edge}
    {q toward : Nat} {up : Bool} {id : CellId} (xs : List CellId)
    (ran : anchor m points es q toward up xs = some (some id)) :
    enters m points es q toward id up = some true := by
  induction xs with
  | nil => simp [anchor] at ran
  | cons k rest ih =>
    obtain ⟨yes, tested, result⟩ := Option.bind_eq_some_iff.mp ran
    cases yes with
    | false => exact ih result
    | true => cases result; exact tested

namespace SuccessorSpec
variable {p : Polygon ℝ} {successor : Array Nat} (t : SuccessorSpec p successor)

private noncomputable def goesUp (i : p.Index) := (@familyWords p t.family i).1 == i.val
private noncomputable def dir (i : p.Index) : SweepDir := if t.goesUp i then .up else .down

private theorem goesUp_eq (i : p.Index) :
    t.goesUp i = decide ((p.vertex i).y < (p.vertex (t.next i)).y) := by
  have ne : (t.next i).val ≠ i.val := fun eq => t.next_ne i (Fin.ext eq)
  by_cases h : (p.vertex i).y < (p.vertex (t.next i)).y <;> simp [goesUp, familyWords, h, ne]

private theorem oriented (i : p.Index) :
    (t.dir i).start (t.segment i) = p.vertex i ∧
    (t.dir i).finish (t.segment i) = p.vertex (t.next i) ∧
    (t.dir i).vector (t.segment i) = rayDirection (vertex p) i.val (t.next i).val := by
  by_cases h : (p.vertex i).y < (p.vertex (t.next i)).y <;>
    simp [dir, goesUp_eq, segment, Segment.between, h, SweepDir.start, SweepDir.finish,
      SweepDir.vector, rayDirection, Segment.direction]

private theorem movement (i : p.Index) :
    if t.goesUp i then (p.vertex i).y < (p.vertex (t.next i)).y
    else (p.vertex (t.next i)).y < (p.vertex i).y := by
  rw [t.goesUp_eq]
  by_cases less : (p.vertex i).y < (p.vertex (t.next i)).y
  · simp [less]
  · simp only [less, decide_false, Bool.false_eq_true, ite_false]
    exact lt_of_le_of_ne (le_of_not_gt less) (fun h => t.next_ne i (p.heights h))

end SuccessorSpec

variable {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)
variable {successor : Array Nat} (t : SuccessorSpec ready.polygon successor)
variable {m : GuardedMap} {ref : ready.polygon.IndexedMap} {es : Array Edge}
variable (ids : @FamilyIds ready.polygon t.family es) (rep : Represents m ref)
variable (verified : ref.VerifiedWith t.segment) {old : List ready.polygon.Index}
variable (good : ref.map.CorrectPrefix (old.map t.segment))
variable (nc : ∀ i j, i ≠ j → (t.segment i).NonCrossing (t.segment j))

include ids rep verified good in
private theorem anchor_root (i : ready.polygon.Index) {id : CellId} (xs : List CellId)
    (ran : anchor m s.points es i.val (t.next i).val (t.goesUp i) xs = some (some id)) :
    ref.map.history.locateAlongFrom 0 ((t.dir i).start (t.segment i)) ((t.dir i).vector (t.segment i)) =
      some id := by
  let : ready.polygon.EdgeFamily := t.family
  have tested := anchor_accepted xs ran
  rw [ready.points] at tested
  cases live : m.cell id with
  | none => simp [enters, live] at tested
  | some c =>
    have wall : (if t.goesUp i then c.bottom else c.top) = some i.val := by
      by_contra miss
      simp [enters, live, miss] at tested
    have atWall : c.bottom = some i.val ∨ c.top = some i.val := by split at wall <;> tauto
    have cells := represented_cellsWith (g := t.family) rep verified geometry_family_tags id
    simp only [live, Option.map_some] at cells
    obtain ⟨pt, inside⟩ := good.realizes_map.nonempty cells.symm
    have ok := enters_refinesWith ready ids.geometry live atWall (ordered_walls_of_interior inside)
      (by simpa only [vertex_index] using t.movement i) tested
    obtain ⟨r, pos, along⟩ := (Trapezoid.entersAlong_iff _ _ _).mp ok.symm
    rw [(t.oriented i).1, (t.oriented i).2.2]
    apply TrapezoidMap.Locates.locateAlong_of_ray good.locates
      (by rw [← (t.oriented i).2.2]; exact (t.dir i).nonhorizontal _) pos
    intro ε hε small
    exact ⟨_, cells.symm, by simpa only [vertex_index] using along ε hε small⟩

include nc in
private theorem avoids_old (i : ready.polygon.Index) (missing : i ∉ old) :
    ∀ e ∈ old.map t.segment, (t.segment i).NonCrossing e := by
  rintro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  exact nc i j (fun eq => missing (eq ▸ hj))

include ids rep verified good nc in
private theorem trace_root (i : ready.polygon.Index) (missing : i ∉ old) {start dest : CellId}
    (seed : ref.map.history.locateAlongFrom 0 ((t.dir i).start (t.segment i))
      ((t.dir i).vector (t.segment i)) = some start)
    (ran : m.trace s.points es s.boxes i.val (t.next i).val (t.goesUp i) m.nodes.size start = some dest) :
    ref.map.history.locateAlongFrom 0 ((t.dir i).finish (t.segment i))
      ((t.dir i).reverse.vector (t.segment i)) = some dest := by
  let : ready.polygon.EdgeFamily := t.family
  rw [ready.points] at ran
  have ending : (t.dir i).finish (@familyEdge ready.polygon t.family i.val) = vertex ready.polygon (t.next i).val := by
    rw [familyEdge_index, vertex_index]
    exact (t.oriented i).2.1
  have mapped := trace_refines ids.geometry (boxes_geometry ready) (height_geometry ready) m ref.map
    rep.links (represented_cellsWith (g := t.family) rep verified geometry_family_tags) i.val _ _ ending
    m.nodes.size start 0 ran
  rw [familyEdge_index, rep.size] at mapped
  obtain ⟨⟨_, count⟩, walked, rfl⟩ := Option.map_eq_some_iff.mp mapped
  change (t.dir i).readOnlyThread ref.map (t.segment i) start = some (_, count) at walked
  rw [SweepDir.readOnlyThread_eq_trace] at walked
  obtain ⟨tr, run, far, _⟩ := (t.dir i).trace_correct good (avoids_old ready t nc i missing)
    (family_heights (g := t.family) old) seed
  rw [run] at walked
  cases walked
  exact far


include nc in
private theorem free_off (i : ready.polygon.Index)
    (free : ¬ IsVertex (old.map t.segment) (ready.polygon.vertex i)) :
    ¬ OnMapBoundary (old.map t.segment) (ready.polygon.vertex i) := by
  apply fresh_endpoint_offBoundary (s := t.segment i) _
    (family_heights (g := t.family) (i :: old)) ((t.segment_endpoints i _).mpr (.inl rfl)) free
  change NonCrossingPrefix ((i :: old).map t.segment)
  intro a ha b hb different
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
  exact nc j k (fun eq => different (congrArg t.segment eq))

private def RingCarry {p : Polygon ℝ} (ref : p.IndexedMap) (todo : List Nat)
    (carry : Option CellId) : Prop :=
  ∀ (i : p.Index), todo.head? = some i.val → ∀ {id}, carry = some id →
    ∃ d : Point ℝ, d.y ≠ 0 ∧ ref.map.history.locateAlongFrom 0 (p.vertex i) d = some id

private theorem no_carry {p : Polygon ℝ} (ref : p.IndexedMap) (todo : List Nat) :
    RingCarry ref todo none := by simp [RingCarry]

private theorem recorded (i : ready.polygon.Index) {start dest : Nat}
    (near : ref.map.history.locateAlongFrom 0 ((t.dir i).start (t.segment i))
      ((t.dir i).vector (t.segment i)) = some start)
    (far : ref.map.history.locateAlongFrom 0 ((t.dir i).finish (t.segment i))
      ((t.dir i).reverse.vector (t.segment i)) = some dest)
    {cache} (before : @GraphHintsLocated _ t.family ref cache) :
    @GraphHintsLocated _ t.family ref (cache.setIfInBounds i.val
      (some (if t.goesUp i then (dest, start) else (start, dest)))) := by
  intro j a b read
  by_cases eq : i = j
  · subst j
    rw [Array.getElem?_setIfInBounds] at read
    have fit : i.val < cache.size := by by_contra h; simp [h] at read
    simp only [fit, ite_true] at read
    cases up : t.goesUp i <;>
      simp [up, SuccessorSpec.dir] at near far read <;> obtain ⟨rfl, rfl⟩ := read
    · exact ⟨near, far⟩
    · exact ⟨far, near⟩
  · have ne : i.val ≠ j.val := fun h => eq (Fin.ext h)
    exact before j (by simpa only [Array.getElem?_setIfInBounds_ne ne] using read)

variable {st : State}
variable (marked : ∀ i : ready.polygon.Index, st.inserted[i.val]?.getD false = true ↔ i ∈ old)
variable (seen : ∀ i : ready.polygon.Index,
  st.seen[i.val]?.getD false = true ↔ IsVertex (old.map t.segment) (ready.polygon.vertex i))

include ids verified good nc marked seen in
private theorem scan_located (represented : Represents st.map ref)
    (atWall : Array (List CellId)) (todo : List Nat) (fits : ∀ k ∈ todo, k < ready.polygon.vertices.size)
    (chain : todo.IsChain (fun i j => successor[i]? = some j))
    {carry result out} (incoming : RingCarry ref todo carry)
    (before : @GraphHintsLocated _ t.family ref result)
    (ran : scanGraphRing s successor es st atWall todo carry result = some out) :
    @GraphHintsLocated _ t.family ref out := by
  let : ready.polygon.EdgeFamily := t.family
  induction todo generalizing carry result with
  | nil => cases ran; exact before
  | cons k rest ih =>
    let i : ready.polygon.Index := ⟨k, fits k List.mem_cons_self⟩
    have restFits : ∀ j ∈ rest, j < ready.polygon.vertices.size := fun j h => fits j (List.mem_cons_of_mem _ h)
    have restChain := (List.isChain_cons.mp chain).2
    by_cases present : st.inserted[k]?.getD false = true
    · simp only [scanGraphRing, present, ite_true] at ran
      exact ih restFits restChain (no_carry _ _) before ran
    · have missing : i ∉ old := fun mem => present ((marked i).mpr mem)
      change scanGraphRing s successor es st atWall (i.val :: rest) carry result = some out at ran
      change ¬st.inserted[i.val]?.getD false = true at present
      simp only [scanGraphRing, present, Bool.false_eq_true, ite_false, ids.read i, t.read i,
        bind, Option.bind_some] at ran
      let cand := (anchor st.map s.points es i.val (t.next i).val (t.goesUp i) (atWall[i.val]?.getD [])).join
      let orig := if st.seen[i.val]?.getD false then cand else carry
      have steps : ∃ start dest, orig = some start ∧ st.map.trace s.points es s.boxes i.val
          (t.next i).val (t.goesUp i) st.map.nodes.size start = some dest ∧
          scanGraphRing s successor es st atWall rest (some dest)
            (result.setIfInBounds i.val (some (if t.goesUp i then (dest,start) else (start,dest)))) = some out := by
        by_cases known : st.seen[i.val]?.getD false = true <;>
          simp only [orig, known, Bool.false_eq_true, ite_false, ite_true] at ran ⊢ <;>
          obtain ⟨start, picked, more⟩ := Option.bind_eq_some_iff.mp ran <;>
          obtain ⟨dest, traced, tail⟩ := Option.bind_eq_some_iff.mp more <;>
          exact ⟨_, _, picked, traced, tail⟩
      obtain ⟨start, dest, picked, traced, tail⟩ := steps
      have near : ref.map.history.locateAlongFrom 0 ((t.dir i).start (t.segment i))
          ((t.dir i).vector (t.segment i)) = some start := by
        dsimp only [orig, cand] at picked
        by_cases known : st.seen[i.val]?.getD false = true
        · rw [ite_eq_left known] at picked
          cases anchored : anchor st.map s.points es i.val (t.next i).val (t.goesUp i)
              (atWall[i.val]?.getD []) with
          | none => rw [anchored] at picked; contradiction
          | some found =>
            rw [anchored] at picked
            change found = some start at picked
            rw [picked] at anchored
            exact anchor_root ready t ids represented verified good i _ anchored
        · rw [ite_eq_right known] at picked
          obtain ⟨d, dy, prev⟩ := incoming i rfl picked
          have off := free_off ready t nc i (fun v => known ((seen i).mpr v))
          have eq := SweepDir.change_direction_at_free_vertex good off dy ((t.dir i).nonhorizontal (t.segment i))
          rw [(t.oriented i).1, ← eq]
          exact prev
      have far := trace_root ready t ids represented verified good nc i missing near traced
      refine ih restFits restChain ?_ (recorded ready t i near far before) tail
      intro j first id recv
      obtain rfl := Option.some.inj recv
      have next := (List.isChain_cons.mp chain).1 j.val (by simp [first])
      have same : t.next i = j := Fin.ext (Option.some.inj ((t.read i).symm.trans next))
      exact ⟨_, (t.dir i).reverse.nonhorizontal (t.segment i), by simpa only [(t.oriented i).2.1, same] using far⟩

include good nc in
private theorem seed_root (represented : Represents st.map ref) (i : ready.polygon.Index) (missing : i ∉ old)
    {prior : GraphHints} (valid : @GraphHintsValid _ t.family ref prior)
    {upper lower first : CellId} (read : prior[i.val]?.join = some (upper, lower))
    (ran : GuardedNode.locateAlong s.points st.map.nodes i.val (t.next i).val
      (if (@familyWords _ t.family i).1 = i.val then lower else upper) = some first) :
    ref.map.history.locateAlongFrom 0 (ready.polygon.vertex i) ((t.dir i).vector (t.segment i)) = some first := by
  let start := if t.goesUp i then lower else upper
  have lookup : GuardedNode.locateAlong s.points st.map.nodes i.val (t.next i).val start = some first := by
    simpa only [start, SuccessorSpec.goesUp, beq_iff_eq] using ran
  have exactLookup := locate_endpoints ready represented lookup
  have orient := (t.oriented i).2.2
  simp only [rayDirection, vertex_index] at orient
  rw [← orient, ← (t.oriented i).1] at exactLookup
  obtain ⟨leaf, root⟩ := (t.dir i).directional_start_exists good (avoids_old ready t nc i missing)
  have cached : ref.DirectionalHint ((t.dir i).start (t.segment i)) ((t.dir i).vector (t.segment i)) start := by
    have both := valid i read
    cases up : t.goesUp i <;> simp [start, SuccessorSpec.dir, up]
    · exact both.1
    · exact both.2
  have same := Option.some.inj ((cached.resolve good.historyForward root).symm.trans exactLookup)
  simpa only [(t.oriented i).1, same] using root

variable {rings : List RingBlock} (layout : GraphLayout ready.polygon successor rings)

include ids verified good nc marked seen layout in
private theorem ring_located (represented : Represents st.map ref)
    (atWall : Array (List CellId)) {prior result out} (valid : @GraphHintsValid _ t.family ref prior)
    (before : @GraphHintsLocated _ t.family ref result) {r : RingBlock} (mem : r ∈ rings)
    (ran : refreshGraphRing s successor es st atWall prior result r = some out) :
    @GraphHintsLocated _ t.family ref out := by
  let : ready.polygon.EdgeFamily := t.family
  obtain ⟨size, bound, _⟩ := layout.ring r mem
  have fits (j : Nat) (member : j ∈ r.indices) : j < ready.polygon.vertices.size :=
    (RingBlock.mem_indices.mp member).2.trans_le bound
  unfold refreshGraphRing at ran
  cases find : r.indices.find? (fun e => st.inserted[e]?.getD false) with
  | some k =>
    simp only [find] at ran
    exact scan_located ready t ids verified good nc marked seen represented atWall _
      (fun j h => fits j ((r.rotate_mem _ _).mp h)) (layout.rotate_chain mem k) (no_carry _ _) before ran
  | none =>
    simp only [find] at ran
    have positive : 0 < r.size := by omega
    have source : r.offset ∈ r.indices := RingBlock.mem_indices.mpr ⟨le_rfl, by omega⟩
    let i : ready.polygon.Index := ⟨r.offset, fits _ source⟩
    have missing : i ∉ old := fun h => List.find?_eq_none.mp find r.offset source ((marked i).mpr h)
    obtain ⟨⟨upper, lower⟩, read, rest⟩ := Option.bind_eq_some_iff.mp ran
    change prior[i.val]?.join = some (upper, lower) at read
    change (es[i.val]?.bind _) = some out at rest
    simp only [ids.read i, Option.bind_some] at rest
    change (successor[i.val]?.bind _) = some out at rest
    simp only [t.read i, Option.bind_some] at rest
    obtain ⟨first, located, scan⟩ := Option.bind_eq_some_iff.mp rest
    have root := seed_root ready t good nc represented i missing valid read located
    refine scan_located ready t ids verified good nc marked seen represented atWall _ fits
      (layout.ring_chain mem) ?_ before scan
    intro j head id recv
    have same : i = j := Fin.ext (Option.some.inj ((RingBlock.indices_head positive).symm.trans head))
    obtain rfl := Option.some.inj recv
    exact ⟨_, (t.dir i).nonhorizontal (t.segment i), same ▸ root⟩

/-- All populated hint slots from a successful multi-ring phase pass contain
the current map's exact upper and lower directional search results. -/
theorem refreshGraph_located (layout : GraphLayout ready.polygon successor rings)
    (ids : @FamilyIds _ t.family es) (rep : Represents st.map ref)
    (verified : ref.VerifiedWith t.segment) (good : ref.map.CorrectPrefix (old.map t.segment))
    (nc : ∀ i j, i ≠ j → (t.segment i).NonCrossing (t.segment j))
    (marked : ∀ i : ready.polygon.Index, st.inserted[i.val]?.getD false = true ↔ i ∈ old)
    (seen : ∀ i : ready.polygon.Index, st.seen[i.val]?.getD false = true ↔
      IsVertex (old.map t.segment) (ready.polygon.vertex i))
    {prior out} (valid : @GraphHintsValid _ t.family ref prior)
    (ran : refreshGraph s successor es st rings prior = some out) :
    @GraphHintsLocated _ t.family ref out := by
  let atWall := buckets st.map s.points.size
  have fold (rs : List RingBlock) (sub : ∀ r ∈ rs, r ∈ rings) {cache}
      (before : @GraphHintsLocated _ t.family ref cache)
      (done : rs.foldlM (refreshGraphRing s successor es st atWall prior) cache = some out) :
      @GraphHintsLocated _ t.family ref out := by
    induction rs generalizing cache with
    | nil => cases done; exact before
    | cons r rs ih =>
      rw [List.foldlM_cons] at done
      obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp done
      apply ih (fun k h => sub k (List.mem_cons_of_mem _ h)) _ rest
      exact ring_located ready t ids verified good nc marked seen layout rep atWall valid before
        (sub r List.mem_cons_self) step
  refine fold rings (fun _ h => h) ?_ ran
  intro i up down read
  have fit : i.val < s.points.size := by simpa [ready.points] using i.isLt
  simp [fit] at read

theorem refreshGraph_valid (layout : GraphLayout ready.polygon successor rings)
    (ids : @FamilyIds _ t.family es) (rep : Represents st.map ref)
    (verified : ref.VerifiedWith t.segment) (good : ref.map.CorrectPrefix (old.map t.segment))
    (nc : ∀ i j, i ≠ j → (t.segment i).NonCrossing (t.segment j))
    (marked : ∀ i : ready.polygon.Index, st.inserted[i.val]?.getD false = true ↔ i ∈ old)
    (seen : ∀ i : ready.polygon.Index, st.seen[i.val]?.getD false = true ↔
      IsVertex (old.map t.segment) (ready.polygon.vertex i))
    {prior out} (valid : @GraphHintsValid _ t.family ref prior)
    (ran : refreshGraph s successor es st rings prior = some out) :
    @GraphHintsValid _ t.family ref out := by
  let : ready.polygon.EdgeFamily := t.family
  exact (refreshGraph_located ready t layout ids rep verified good nc marked seen valid ran).valid

/-- The populated indices at the end of a pass consist of the previous entries
and the missing edges scanned so far. -/
private def SlotsAfter (before after : GraphHints) (st : State) (visited : List Nat) : Prop :=
  before.size = after.size ∧ ∀ i < before.size,
    (after[i]?.join.isSome ↔ before[i]?.join.isSome ∨ i ∈ visited ∧ st.inserted[i]?.getD false ≠ true)

private theorem scan_slots (s : GuardedSweep) (succ : Array Nat) (edges : Array Edge) (st : State)
    (walls : Array (List CellId)) (todo : List Nat) {carry initial out}
    (ran : scanGraphRing s succ edges st walls todo carry initial = some out) :
    SlotsAfter initial out st todo := by
  induction todo generalizing carry initial with
  | nil => cases ran; simp [SlotsAfter]
  | cons k rest ih =>
    simp only [scanGraphRing] at ran
    split at ran
    · rename_i marked
      obtain ⟨size, slots⟩ := ih ran
      refine ⟨size, fun i hi => ?_⟩
      rw [slots i hi, List.mem_cons]
      by_cases same : i = k <;> simp_all
    · rename_i missing
      obtain ⟨ends, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨toward, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      have continueWith : ∃ (last : CellId) (pair : CellId × CellId),
          scanGraphRing s succ edges st walls rest (some last)
            (initial.setIfInBounds k (some pair)) = some out := by
        split at ran <;>
          obtain ⟨start, _, ran⟩ := Option.bind_eq_some_iff.mp ran <;>
          obtain ⟨last, _, ran⟩ := Option.bind_eq_some_iff.mp ran <;>
          exact ⟨_, _, ran⟩
      obtain ⟨last, pair, step⟩ := continueWith
      obtain ⟨size, slots⟩ := ih step
      refine ⟨by simpa using size, fun i hi => ?_⟩
      rw [slots i (by simpa using hi), List.mem_cons]
      by_cases same : k = i
      · subst k
        simp [Array.getElem?_setIfInBounds_self_of_lt hi, missing]
      · simp [Array.getElem?_setIfInBounds_ne same, Ne.symm same]

private theorem ring_slots (s : GuardedSweep) (succ : Array Nat) (edges : Array Edge) (st : State)
    (walls : Array (List CellId)) (prior : GraphHints) (r : RingBlock) {initial out}
    (ran : refreshGraphRing s succ edges st walls prior initial r = some out) :
    SlotsAfter initial out st r.indices := by
  simp only [refreshGraphRing] at ran
  split at ran
  · obtain ⟨hs, h⟩ := scan_slots _ _ _ _ _ _ ran
    exact ⟨hs, by simpa only [RingBlock.rotate_mem] using h⟩
  · obtain ⟨⟨_, _⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    exact scan_slots _ _ _ _ _ _ ran

/-- A successful refresh covers every edge that is still missing from the
prefix. Both slots are left empty on inserted edges. -/
theorem refreshGraph_coverage {input : Array (Point Float)} {s : GuardedSweep} (ready : s.Valid input)
    {successor : Array Nat} {rings : List RingBlock} (layout : GraphLayout ready.polygon successor rings)
    {es : Array Edge} {st : State} {prior out}
    (ran : refreshGraph s successor es st rings prior = some out) (i : ready.polygon.Index) :
    out[i.val]?.join.isSome ↔ st.inserted[i.val]?.getD false ≠ true := by
  let walls := buckets st.map s.points.size
  have fold (rs : List RingBlock) {initial}
      (run : rs.foldlM (refreshGraphRing s successor es st walls prior) initial = some out) :
      SlotsAfter initial out st (rs.flatMap RingBlock.indices) := by
    induction rs generalizing initial with
    | nil => cases run; simp [SlotsAfter]
    | cons r rs ih =>
      rw [List.foldlM_cons] at run
      obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨s₁, a⟩ := ring_slots _ _ _ _ _ _ _ first
      obtain ⟨s₂, b⟩ := ih rest
      refine ⟨s₁.trans s₂, fun j hj => ?_⟩
      rw [b j (s₁ ▸ hj), a j hj, List.flatMap_cons, List.mem_append]
      tauto
  have h := fold rings ran
  have fit : i.val < s.points.size := by simpa [ready.points] using i.isLt
  have hm : i.val ∈ rings.flatMap RingBlock.indices := List.mem_flatMap.mpr (layout.covers i)
  simpa [fit, hm] using h.2 i.val (by simpa using fit)

end Seidel.IEEE.Binary64.GuardedMap
