import Seidel.IEEE.GuardedMapRef

namespace Seidel.IEEE.Binary64.GuardedMap

open private appendCell redirect from Seidel.IEEE.GuardedMap
open private LinkedMap.redirect from Seidel.Neighbors

/-- The sink and its metadata agree at every address, including stale decision nodes. -/
theorem cell_eq {p : Polygon ℝ} {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (id : Nat) :
    m.cell id = (ref.map.history.cell? id).bind (fun _ => (ref.indices[id]?).map tags) := by
  unfold cell TrapezoidMap.cell?
  cases h : m.nodes[id]? with
  | none =>
    have outside : ref.map.history.nodes.size ≤ id := by simpa [← rep.size] using Array.getElem?_eq_none_iff.mp h
    simp [Array.getElem?_eq_none outside]
  | some n =>
    obtain ⟨r, hr, rel⟩ := rep.nodes h
    rw [hr]
    cases rel <;> simp [rep.bounds]

theorem cell_readWith {p : Polygon ℝ} [g : p.EdgeFamily] {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge) {id c} (read : m.cell id = some c) :
    ∃ t : p.CellIndices, ref.indices[id]? = some t ∧
      ref.map.history.cell? id = some (t.geometryWith g.edge) ∧ tags t = c := by
  rw [cell_eq rep] at read
  obtain ⟨geom, hg, h⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨t, ht, rfl⟩ := verified.2 hg
  exact ⟨t, ht, hg, by simpa [ht] using h⟩

private def NodeMatch (p : Polygon ℝ) (ns : Array GuardedNode) (es : Array (Node ℝ)) : Prop :=
  ∀ {i : Nat} {n}, ns[i]? = some n →
    ∃ e, es[i]? = some e ∧ GuardedNode.Presents (vertex p) n e

private theorem match_set {p : Polygon ℝ} {ns : Array GuardedNode} {es : Array (Node ℝ)}
    (rel : NodeMatch p ns es) (size : ns.size = es.size) (id : Nat)
    {n e} (new : GuardedNode.Presents (vertex p) n e) :
    NodeMatch p (ns.setIfInBounds id n) (es.setIfInBounds id e) := by
  intro i node atI
  by_cases eq : i = id
  · subst i
    have hi := (Array.getElem?_eq_some_iff.mp atI).1
    simp only [Array.size_setIfInBounds] at hi
    have he : id < es.size := size ▸ hi
    simp [hi] at atI
    subst node
    exact ⟨_, by simp [he], new⟩
  · simpa [Array.getElem?_setIfInBounds, Ne.symm eq, eq] using
      (rel (by simpa [Array.getElem?_setIfInBounds, Ne.symm eq, eq] using atI))

private theorem match_push {p : Polygon ℝ} {ns : Array GuardedNode} {es : Array (Node ℝ)}
    (rel : NodeMatch p ns es) (size : ns.size = es.size)
    {n e} (new : GuardedNode.Presents (vertex p) n e) :
    NodeMatch p (ns.push n) (es.push e) := by
  intro i node atI
  by_cases eq : i = ns.size
  · subst i
    simp at atI
    subst node
    exact ⟨_, by simp [size], new⟩
  · simpa [Array.getElem?_push, ← size, eq] using
      (rel (by simpa [Array.getElem?_push, eq] using atI))

theorem openWall_refinesWith {p : Polygon ℝ} [g : p.EdgeFamily] {m out : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    {id : CellId} {v : p.Index} (ran : m.openWall id v.val = some out) :
    ∃ next, ref.openWall id v = some next ∧ Represents out next ∧ next.VerifiedWith g.edge ∧
      next.map.links.size = next.map.history.nodes.size := by
  obtain ⟨old, hOld, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨links, hLinks, result⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨t, ht, live, rfl⟩ := cell_readWith rep verified hOld
  have rl : ref.map.links[id]? = some links := rep.links ▸ hLinks
  obtain ⟨raw, opened, history, aligned'⟩ := LinkedMap.openWall_at_live live aligned (p.vertex v)
  obtain ⟨next, went, mapEq, verified'⟩ := Polygon.IndexedMap.openWall_verifiedWith verified aligned live opened
  refine ⟨next, went, ?_, verified', by simpa [mapEq] using aligned'⟩
  simp only [Polygon.IndexedMap.openWall, ht, opened, bind, Option.bind, pure,
    Option.some.injEq] at went
  subst next
  cases result
  have sz := rep.size
  refine ⟨by simp [appendCell, rep.bounds, Array.map_push, tags], ?_, ?_, ?_⟩
  · simp only [LinkedMap.openWall, live, rl, bind, Option.bind, aligned, ite_true,
      Option.some.injEq] at opened
    subst raw
    simp [appendCell, rep.links, sz, redirect, LinkedMap.redirect]
  · simp [appendCell, history, TrapezoidMap.split, sz]
  · change NodeMatch p _ _
    rw [show _ = _ from history]
    simp only [appendCell, TrapezoidMap.split, sz]
    refine @match_push p _ _ ?_ (by simp [sz]) _ _ (.sink _)
    refine @match_push p _ _ ?_ (by simp [sz]) _ _ (.sink _)
    refine @match_set p _ _ rep.nodes sz id _ _ ?_
    simpa using GuardedNode.Presents.wall (xy := vertex p) v.val
      ref.map.history.nodes.size (ref.map.history.nodes.size + 1)

open private cutHalf appendHalf cutPass from Seidel.IEEE.GuardedMap
open private TrapezoidMap.collectRuns TrapezoidMap.appendRuns from Seidel.Thread
open private Polygon.IndexedMap.runIndices Polygon.IndexedMap.runIndices_geometryWith from Seidel.IndexedMap

private def halfIndices {p : Polygon ℝ} (e : p.Index) (s : CutSide) (c : p.CellIndices) : p.CellIndices :=
  match s with
  | .left => { c with right := some e }
  | .right => { c with left := some e }

private def isLeft : CutSide → Bool
  | .left => true
  | .right => false

private theorem half_tags {p : Polygon ℝ} (e : p.Index) (s : CutSide) (c : p.CellIndices) :
    cutHalf (tags c) e.val (isLeft s) = tags (halfIndices e s c) := by cases s <;> rfl

private theorem half_geometry {p : Polygon ℝ} [g : p.EdgeFamily] (e : p.Index) (s : CutSide) (c : p.CellIndices) :
    TrapezoidMap.cutHalf (g.edge e) s (c.geometryWith g.edge) = ((halfIndices e s c).geometryWith g.edge) := by cases s <;> rfl

private theorem geom_inj (p : Polygon ℝ) [g : p.EdgeFamily] : Function.Injective (Polygon.CellIndices.geometryWith g.edge) := by
  have vi : Function.Injective p.vertex := fun _ _ h => p.heights (congrArg Point.y h)
  intro a b h
  have hb := Option.map_injective vi (congrArg Trapezoid.bottom h)
  have ht := Option.map_injective vi (congrArg Trapezoid.top h)
  have hl := Option.map_injective g.edge_injective (congrArg Trapezoid.left h)
  have hr := Option.map_injective g.edge_injective (congrArg Trapezoid.right h)
  cases a; cases b; simp_all

/-- Recover original polygon IDs from a representable cell in the specification. -/
noncomputable def geometryTagsWith (p : Polygon ℝ) [g : p.EdgeFamily] (c : Trapezoid ℝ) : GuardedCell :=
  letI : Nonempty p.CellIndices := ⟨{}⟩
  tags (Function.invFun (Polygon.CellIndices.geometryWith g.edge) c)

@[simp] theorem geometryTagsWith_geometry {p : Polygon ℝ} [g : p.EdgeFamily] (t : p.CellIndices) :
    geometryTagsWith p (t.geometryWith g.edge) = tags t := by
  let _ : Nonempty p.CellIndices := ⟨{}⟩
  simp [geometryTagsWith, Function.leftInverse_invFun (geom_inj p) t]

noncomputable def geometryTags (p : Polygon ℝ) : Trapezoid ℝ → GuardedCell :=
  @geometryTagsWith p p.boundaryFamily

@[simp] theorem geometryTags_geometry {p : Polygon ℝ} (t : p.CellIndices) :
    geometryTags p t.geometry = tags t :=
  geometryTagsWith_geometry (g := p.boundaryFamily) t

private def joins (a b : GuardedCell) : Prop := a.top = b.bottom ∧ a.left = b.left ∧ a.right = b.right

private theorem joins_exact {p : Polygon ℝ} [g : p.EdgeFamily] (a b : p.CellIndices) :
    joins (tags a) (tags b) ↔
    (a.geometryWith g.edge).top = (b.geometryWith g.edge).bottom ∧
      (a.geometryWith g.edge).left = (b.geometryWith g.edge).left ∧
      (a.geometryWith g.edge).right = (b.geometryWith g.edge).right := by
  have vi : Function.Injective p.vertex := fun _ _ h => p.heights (congrArg Point.y h)
  simp [joins, tags, Polygon.CellIndices.geometryWith, (Option.map_injective vi).eq_iff,
    (Option.map_injective g.edge_injective).eq_iff, (Option.map_injective Fin.val_injective).eq_iff]

private theorem setLast {α} (a : Array α) (x y : α) :
    (a.push x).setIfInBounds a.size y = a.push y := by
  simp [Array.setIfInBounds_def, Array.set_push]

private theorem appendHalf_last (m : GuardedMap) (size : m.bounds.size = m.nodes.size) (a b : GuardedCell) :
    appendHalf (appendCell m a) (some m.nodes.size) b =
      if a.top = b.bottom ∧ a.left = b.left ∧ a.right = b.right then
        (appendCell m {a with top := b.top}, m.nodes.size)
      else (appendCell (appendCell m a) b, m.nodes.size + 1) := by
  have c : (appendCell m a).cell m.nodes.size = some a := by
    simp only [cell, appendCell, Array.getElem?_push, ite_true]
    simp [size]
  simp only [appendHalf, Option.bind_some, c]
  split <;> simp [appendCell, ← size, setLast]

private abbrev TaggedRow (p : Polygon ℝ) := CellId × p.CellIndices

private def guardedRow {p : Polygon ℝ} (r : TaggedRow p) := (r.1, tags r.2)
private noncomputable def exactRow {p : Polygon ℝ} [g : p.EdgeFamily] (r : TaggedRow p) := (r.1, (r.2.geometryWith g.edge))

private def passStep (edge : Nat) (side : Bool) (acc : GuardedMap × Option CellId × List CellId)
    (row : CellId × GuardedCell) : GuardedMap × Option CellId × List CellId :=
  let (m, i) := appendHalf acc.1 acc.2.1 (cutHalf row.2 edge side)
  (m, some i, i :: acc.2.2)

private def finishPass (acc : GuardedMap × Option CellId × List CellId) : GuardedMap × List CellId :=
  (acc.1, acc.2.2.reverse)

/-- Materialize exact runs in the guarded map, with one child ID per source row. -/
private noncomputable def writeRuns (p : Polygon ℝ) [g : p.EdgeFamily] (m : GuardedMap) :
    List (TrapezoidMap.CutRun ℝ) → GuardedMap × List CellId
  | [] => (m, [])
  | r :: rs =>
    let (n, ids) := writeRuns p (appendCell m (geometryTagsWith p r.cell)) rs
    (n, List.replicate r.sourcesRev.length m.nodes.size ++ ids)

private theorem collectPass {p : Polygon ℝ} [g : p.EdgeFamily] (e : p.Index) (side : CutSide)
    (rows : List (TaggedRow p)) (base : GuardedMap) (size : base.bounds.size = base.nodes.size)
    (t : p.CellIndices) (sources prior : List CellId) :
    let exact := TrapezoidMap.collectRuns (g.edge e) side ⟨(t.geometryWith g.edge), sources⟩ (rows.map exactRow)
    let written := writeRuns p base exact
    finishPass ((rows.map guardedRow).foldl (passStep e.val (isLeft side))
      (appendCell base (tags t), some base.nodes.size,
        List.replicate sources.length base.nodes.size ++ prior)) =
      (written.1, prior.reverse ++ written.2) := by
  induction rows generalizing base t sources prior with
  | nil => simp [TrapezoidMap.collectRuns, finishPass, writeRuns]
  | cons row rest ih =>
    rcases row with ⟨id, c⟩
    let next := halfIndices e side c
    have exactHalf := half_geometry e side c
    change TrapezoidMap.cutHalf (g.edge e) side (c.geometryWith g.edge) = (next.geometryWith g.edge) at exactHalf
    have nativeHalf := half_tags e side c
    change cutHalf (tags c) e.val (isLeft side) = tags next at nativeHalf
    simp only [List.map_cons, List.foldl_cons, guardedRow, exactRow, passStep, nativeHalf,
      appendHalf_last base size, TrapezoidMap.collectRuns, exactHalf]
    by_cases same : joins (tags t) (tags next)
    · have exactSame := (joins_exact t next).mp same
      unfold joins at same
      rw [ite_eq_left same, ite_eq_left exactSame]
      simpa [tags, Polygon.CellIndices.geometryWith, List.replicate_succ] using
        ih base size {t with top := next.top} (id :: sources) prior
    · have exactDifferent := mt (joins_exact t next).mpr same
      unfold joins at same
      simp only [same, exactDifferent, ite_false, writeRuns, geometryTagsWith_geometry]
      simpa [appendCell, List.append_assoc] using
        ih (appendCell base (tags t)) (by simp [appendCell, size]) next [id]
          (List.replicate sources.length base.nodes.size ++ prior)

private theorem cutPass_writeRuns {p : Polygon ℝ} [g : p.EdgeFamily] (base : GuardedMap)
    (size : base.bounds.size = base.nodes.size) (rows : List (TaggedRow p)) (e : p.Index) (side : CutSide) :
    cutPass base (rows.map guardedRow) e.val (isLeft side) =
      writeRuns p base (TrapezoidMap.cutRuns (g.edge e) side (rows.map exactRow)) := by
  cases rows with
  | nil => rfl
  | cons row rest =>
    rcases row with ⟨id, t⟩
    change finishPass (((id, tags t) :: rest.map guardedRow).foldl (passStep e.val (isLeft side))
      (base, none, [])) = _
    simpa only [List.foldl_cons, passStep, appendHalf, Option.bind_none, half_tags,
      List.map_cons, exactRow, TrapezoidMap.cutRuns, half_geometry, List.length_singleton,
      List.replicate_one, List.append_nil, List.reverse_nil, List.nil_append] using
      collectPass e side rest base size (halfIndices e side t) [id] []

private theorem written_map (p : Polygon ℝ) [g : p.EdgeFamily] (base : GuardedMap) (runs : List (TrapezoidMap.CutRun ℝ)) :
    (writeRuns p base runs).1 = runs.foldl (fun m r => appendCell m (geometryTagsWith p r.cell)) base := by
  induction runs generalizing base with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem written_ids (p : Polygon ℝ) [g : p.EdgeFamily] (base : GuardedMap) (ns : Array (Node ℝ))
    (size : base.nodes.size = ns.size) (runs : List (TrapezoidMap.CutRun ℝ)) :
    (writeRuns p base runs).2 = (TrapezoidMap.appendRuns ns runs).2.map Prod.snd := by
  induction runs generalizing base ns with
  | nil => rfl
  | cons r rs ih =>
    simp only [writeRuns, TrapezoidMap.appendRuns, List.map_append, List.map_map,
      Function.comp_def, List.map_const', List.length_reverse, size]
    rw [ih _ (ns.push (.sink r.cell)) (by simp [appendCell, size])]

private theorem foldl_eq {α β} (f g : α → β → α) (a : α) (xs : List β)
    (agree : ∀ a b, b ∈ xs → f a b = g a b) : xs.foldl f a = xs.foldl g a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, agree a x (by simp)]; exact ih _ (fun a b hb => agree a b (by simp [hb]))

/-- Both implementations coalesce the same halves. The appended sinks store the
reference run metadata and every source row receives the same child ID. -/
theorem cutPass_refinesWith {p : Polygon ℝ} [g : p.EdgeFamily] (base : GuardedMap) (ref : p.IndexedMap)
    (verified : ref.VerifiedWith g.edge) (rows : List (CellId × p.CellIndices))
    (live : ∀ r ∈ rows, ref.map.history.cell? r.1 = some (r.2.geometryWith g.edge))
    (e : p.Index) (side : CutSide) (ns : Array (Node ℝ))
    (aligned : base.bounds.size = base.nodes.size) (size : base.nodes.size = ns.size) :
    let guarded := rows.map fun r => (r.1, tags r.2)
    let exact := rows.map fun r => (r.1, (r.2.geometryWith g.edge))
    let runs := TrapezoidMap.cutRuns (g.edge e) side exact
    cutPass base guarded e.val (match side with | .left => true | .right => false) =
      (runs.foldl (fun m r => appendCell m (tags (Polygon.IndexedMap.runIndices ref e side r))) base,
        (TrapezoidMap.appendRuns ns runs).2.map Prod.snd) := by
  change cutPass base (rows.map guardedRow) e.val (isLeft side) = _
  rw [cutPass_writeRuns base aligned]
  apply Prod.ext
  · rw [written_map]
    apply foldl_eq
    intro acc r member
    have cells : ∀ row ∈ rows.map exactRow, ref.map.history.cell? row.1 = some row.2 := by
      intro row hr
      obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hr
      exact live source hs
    have geometry := Polygon.IndexedMap.runIndices_geometryWith verified e side cells member
    simp [← geometry]
  · exact written_ids p base ns size _

open private repair from Seidel.IEEE.GuardedMap
open private TrapezoidMap.appendRuns_size TrapezoidMap.appendRuns_sources from Seidel.Thread

private structure PassRep {p : Polygon ℝ} (m : GuardedMap) (ns : Array (Node ℝ))
    (idx : Array p.CellIndices) : Prop where
  bounds : m.bounds = idx.map tags
  size : m.nodes.size = ns.size
  aligned : m.bounds.size = m.nodes.size
  nodes : NodeMatch p m.nodes ns

private def appendGuarded {p : Polygon ℝ} (label : TrapezoidMap.CutRun ℝ → p.CellIndices)
    (m : GuardedMap) (runs : List (TrapezoidMap.CutRun ℝ)) :=
  runs.foldl (fun m r => appendCell m (tags (label r))) m

private def appendIndexed {p : Polygon ℝ} (label : TrapezoidMap.CutRun ℝ → p.CellIndices)
    (idx : Array p.CellIndices) (runs : List (TrapezoidMap.CutRun ℝ)) :=
  runs.foldl (fun a r => a.push (label r)) idx

private theorem append_pass {p : Polygon ℝ} (label : TrapezoidMap.CutRun ℝ → p.CellIndices)
    (runs : List (TrapezoidMap.CutRun ℝ)) {m : GuardedMap} {ns : Array (Node ℝ)} {idx : Array p.CellIndices}
    (before : PassRep m ns idx) :
    PassRep (appendGuarded label m runs) (TrapezoidMap.appendRuns ns runs).1 (appendIndexed label idx runs) ∧
      (appendGuarded label m runs).links = m.links ++ Array.replicate runs.length ({} : NeighborLinks) := by
  induction runs generalizing m ns idx with
  | nil => exact ⟨before, by simp [appendGuarded]⟩
  | cons r rs ih =>
    have now : PassRep (appendCell m (tags (label r))) (ns.push (.sink r.cell)) (idx.push (label r)) :=
      ⟨by simp [appendCell, before.bounds], by simp [appendCell, before.size],
       by simp [appendCell, before.aligned], @match_push p _ _ before.nodes before.size _ _ (.sink r.cell)⟩
    obtain ⟨rel, links⟩ := ih now
    refine ⟨rel, ?_⟩
    change (appendGuarded label (appendCell m (tags (label r))) rs).links = _
    rw [links]
    simp only [appendCell, List.length_cons, Array.replicate_succ', Array.push_eq_append,
      Array.append_assoc]

private def installG (ends : Edge) (ns : Array GuardedNode) (rows : List (CellId × GuardedCell))
    (left right : List CellId) : Array GuardedNode :=
  (rows.zip (left.zip right)).foldl (fun a ((id, _), l, r) =>
    a.setIfInBounds id (.side ends.1 ends.2 l r)) ns

private def installE (s : Segment ℝ) (ns : Array (Node ℝ)) (left right : List (CellId × CellId)) :=
  (left.zip right).foldl (fun a (l, r) => a.setIfInBounds l.1 (.x s l.2 r.2)) ns

private theorem install_rep {p : Polygon ℝ} [g : p.EdgeFamily] (e : p.Index) (rows : List (CellId × GuardedCell))
    (left right : List (CellId × CellId))
    (sameL : rows.map Prod.fst = left.map Prod.fst) (sameR : rows.map Prod.fst = right.map Prod.fst)
    (ns : Array GuardedNode) (es : Array (Node ℝ)) (size : ns.size = es.size) (before : NodeMatch p ns es) :
    let ends := g.endpointIds e
    let gn := installG (ends.1.val, ends.2.val) ns rows (left.map Prod.snd) (right.map Prod.snd)
    let en := installE (g.edge e) es left right
    gn.size = en.size ∧ NodeMatch p gn en := by
  induction rows generalizing ns es left right with
  | nil =>
    cases left <;> cases right <;> simp_all [installG, installE]
  | cons row rest ih =>
    rcases row with ⟨id, c⟩
    cases left with
    | nil => simp at sameL
    | cons l ls =>
      rcases l with ⟨lid, li⟩
      obtain ⟨rfl, hl⟩ := List.cons.inj sameL
      cases right with
      | nil => simp at sameR
      | cons r rs =>
        rcases r with ⟨rid, ri⟩
        obtain ⟨rfl, hr⟩ := List.cons.inj sameR
        let ends := g.endpointIds e
        have geom := g.endpointIds_geometry e
        have presents : GuardedNode.Presents (vertex p) (.side ends.1.val ends.2.val li ri)
            (.x (g.edge e) li ri) := by
          have height : (vertex p ends.1.val).y < (vertex p ends.2.val).y := by
            simpa [ends, geom.1, geom.2] using (g.edge e).lower_lt_upper
          have rel := GuardedNode.Presents.side ends.1.val ends.2.val li ri height
          convert rel using 1
          simp [ends, geom.1, geom.2]
        exact ih ls rs hl hr _ _ (by simpa using size)
          (@match_set p _ _ before size _ _ _ presents)

private def snapshot (m : GuardedMap) (rows : List (CellId × GuardedCell))
    (edge : Nat) (ends : Edge) : GuardedMap :=
  let (l, lids) := cutPass m rows edge true
  let (r, rids) := cutPass l rows edge false
  { r with nodes := installG ends r.nodes rows lids rids }

private theorem snapshot_rep {p : Polygon ℝ} [g : p.EdgeFamily] {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge) (aligned : ref.map.links.size = ref.map.history.nodes.size)
    (rows : List (TaggedRow p)) (live : ∀ r ∈ rows, ref.map.history.cell? r.1 = some (r.2.geometryWith g.edge))
    (e : p.Index) :
    let next := ref.cutThreadWith g.edge e (rows.map exactRow)
    let ends := g.endpointIds e
    let snap := snapshot m (rows.map guardedRow) e.val (ends.1.val, ends.2.val)
    Represents snap {next with map := { next.map with links := snap.links }} ∧
      snap.links = ref.map.links ++ Array.replicate (next.map.history.nodes.size - ref.map.links.size) ({} : NeighborLinks) := by
  let xs := rows.map exactRow
  let s := g.edge e
  let lr := TrapezoidMap.cutRuns s .left xs
  let rr := TrapezoidMap.cutRuns s .right xs
  let ltag := Polygon.IndexedMap.runIndices ref e .left
  let rtag := Polygon.IndexedMap.runIndices ref e .right
  let ns := ref.map.history.nodes
  let l := TrapezoidMap.appendRuns ns lr
  let r := TrapezoidMap.appendRuns l.1 rr
  let lm := appendGuarded ltag m lr
  let rm := appendGuarded rtag lm rr
  let lidx := appendIndexed ltag ref.indices lr
  let ridx := appendIndexed rtag lidx rr
  have initial : PassRep m ns ref.indices :=
    ⟨rep.bounds, rep.size, by simp [rep.bounds, verified.1, rep.size], rep.nodes⟩
  obtain ⟨lrel, ll⟩ := append_pass ltag lr initial
  obtain ⟨rrel, rl⟩ := append_pass rtag rr lrel
  have left : cutPass m (rows.map guardedRow) e.val true = (lm, l.2.map Prod.snd) :=
    cutPass_refinesWith _ ref verified rows live e .left ns initial.aligned initial.size
  have right : cutPass lm (rows.map guardedRow) e.val false = (rm, r.2.map Prod.snd) :=
    cutPass_refinesWith _ ref verified rows live e .right l.1 lrel.aligned lrel.size
  let ends := g.endpointIds e
  let gn := installG (ends.1.val, ends.2.val) rm.nodes (rows.map guardedRow)
    (l.2.map Prod.snd) (r.2.map Prod.snd)
  have keys : (rows.map guardedRow).map Prod.fst = xs.map Prod.fst := by
    simp [xs, List.map_map, Function.comp_def, guardedRow, exactRow]
  have kl : (rows.map guardedRow).map Prod.fst = l.2.map Prod.fst := by
    rw [keys, TrapezoidMap.appendRuns_sources, TrapezoidMap.cutRuns_sources]
  have kr : (rows.map guardedRow).map Prod.fst = r.2.map Prod.fst := by
    rw [keys, TrapezoidMap.appendRuns_sources, TrapezoidMap.cutRuns_sources]
  have installed := install_rep e _ _ _ kl kr rm.nodes r.1 rrel.size rrel.nodes
  have ss : snapshot m (rows.map guardedRow) e.val (ends.1.val, ends.2.val) = {rm with nodes := gn} := by
    simp only [snapshot, left, right, gn]
  dsimp only
  rw [ss]
  refine ⟨⟨rrel.bounds, rfl, installed.1, installed.2⟩, ?_⟩
  change rm.links = ref.map.links ++ Array.replicate ((ref.map.history.applyThread s xs).nodes.size - ref.map.links.size) ({} : NeighborLinks)
  change rm.links = lm.links ++ Array.replicate rr.length ({} : NeighborLinks) at rl
  change lm.links = m.links ++ Array.replicate lr.length ({} : NeighborLinks) at ll
  simp only [rl, ll, rep.links, TrapezoidMap.applyThread_nodes_size, aligned]
  change (ref.map.links ++ Array.replicate lr.length ({} : NeighborLinks)) ++ Array.replicate rr.length ({} : NeighborLinks) =
    ref.map.links ++ Array.replicate (ns.size + lr.length + rr.length - ns.size) ({} : NeighborLinks)
  rw [Array.append_assoc, Array.replicate_append_replicate]
  congr 2
  omega

private def repairRow (old snapshot : GuardedMap) (es : Array Edge) (boxes : Array Box)
    (links : Array NeighborLinks) (row : CellId × GuardedCell) : Option (Array NeighborLinks) := do
  let prev ← old.links[row.1]?
  let links ← prev.below.foldlM (fun a j => repair snapshot es boxes a j row.1) links
  let links ← prev.above.foldlM (fun a j => repair snapshot es boxes a row.1 j) links
  return links.setIfInBounds row.1 {}

private noncomputable def repairExact (history : TrapezoidMap ℝ) (links : Array NeighborLinks)
    (old : CellId × NeighborLinks) : Array NeighborLinks :=
  let (id, prev) := old
  let links := prev.below.foldl (fun a j => LinkedMap.repairEdge history a j id) links
  let links := prev.above.foldl (fun a j => LinkedMap.repairEdge history a id j) links
  links.setIfInBounds id {}

private theorem repairRow_eq (old snap : GuardedMap) (es : Array Edge) (boxes : Array Box)
    (history : TrapezoidMap ℝ)
    (repairOK : ∀ links lo hi out, repair snap es boxes links lo hi = some out →
      out = LinkedMap.repairEdge history links lo hi)
    (links : Array NeighborLinks) (row : CellId × GuardedCell) (out : Array NeighborLinks)
    (ran : repairRow old snap es boxes links row = some out) :
    out = repairExact history links (row.1, old.links[row.1]?.getD {}) := by
  obtain ⟨prev, read, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨l, below, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨h, above, result⟩ := Option.bind_eq_some_iff.mp rest
  cases result
  have lEq := foldlM_refines (fun {a j c} => repairOK a j row.1 c) _ _ below
  have hEq := foldlM_refines (fun {a j c} => repairOK a row.1 j c) _ _ above
  simp [repairExact, read, hEq, lEq]

/-- Installing and coalescing a thread preserves its full indexed representation
when each successful local neighbor repair agrees with the reference repair. -/
theorem cut_refinesWith {p : Polygon ℝ} [g : p.EdgeFamily] {m out : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    (es : Array Edge) (boxes : Array Box) (e : p.Index) (rows : List (CellId × p.CellIndices))
    (live : ∀ r ∈ rows, ref.map.history.cell? r.1 = some (r.2.geometryWith g.edge))
    (distinct : (rows.map Prod.fst).Nodup)
    (repairOK : let next := ref.cutThreadWith g.edge e (rows.map fun r => (r.1, (r.2.geometryWith g.edge)))
      ∀ snap : GuardedMap, Represents snap { next with map := { next.map with links := snap.links } } →
        ∀ links lo hi result, repair snap es boxes links lo hi = some result →
        result = LinkedMap.repairEdge next.map.history links lo hi)
    (ran : m.cut es boxes e.val ((g.endpointIds e).1.val, (g.endpointIds e).2.val)
      (rows.map fun r => (r.1, tags r.2)) = some out) :
    let next := ref.cutThreadWith g.edge e (rows.map fun r => (r.1, (r.2.geometryWith g.edge)))
    Represents out next ∧ next.VerifiedWith g.edge ∧ next.map.links.size = next.map.history.nodes.size := by
  let gr := rows.map guardedRow
  let xs := rows.map exactRow
  let next := ref.cutThreadWith g.edge e xs
  let ends := g.endpointIds e
  let snap := snapshot m gr e.val (ends.1.val, ends.2.val)
  obtain ⟨snapshotOK, linksEq⟩ := snapshot_rep rep verified aligned rows live e
  have rawCells : ∀ r ∈ xs, ref.map.history.cell? r.1 = some r.2 := by
    intro r hr
    obtain ⟨row, h, rfl⟩ := List.mem_map.mp hr
    exact live row h
  have rawDistinct : (xs.map Prod.fst).Nodup := by
    simpa [xs, exactRow, List.map_map, Function.comp_def] using distinct
  have ver := Polygon.IndexedMap.cutThread_verifiedWith verified e xs rawCells rawDistinct
  refine ⟨?_, ver, LinkedMap.cutThread_aligned _ _ _ aligned⟩
  change (gr.foldlM (repairRow m snap es boxes) snap.links >>= fun a => some {snap with links := a}) = some out at ran
  obtain ⟨last, repaired, finished⟩ := Option.bind_eq_some_iff.mp ran
  cases finished
  refine ⟨snapshotOK.bounds, ?_, snapshotOK.size, snapshotOK.nodes⟩
  have finalEq := foldlM_refines (f := repairRow m snap es boxes)
    (fun {a row c} => repairRow_eq m snap es boxes next.map.history (repairOK snap snapshotOK) a row c) gr snap.links repaired
  change last = next.map.links
  rw [finalEq]
  let h := next.map.history
  let padding := (List.range (h.nodes.size - ref.map.links.size)).foldl
    (fun (links : Array NeighborLinks) _ => links.push {}) ref.map.links
  have pad : snap.links = padding := by
    simpa [snap, ends, gr, padding, h, next, xs, List.map_const'] using linksEq
  change gr.foldl (fun a r => repairExact h a (r.1, m.links[r.1]?.getD {})) snap.links =
    (xs.map fun r => (r.1, ref.map.links[r.1]?.getD {})).foldl (repairExact h) padding
  simp only [pad, gr, xs, rep.links, List.foldl_map, guardedRow, exactRow]

open private successors from Seidel.IEEE.GuardedMap

theorem represented_cellsWith {p : Polygon ℝ} [g : p.EdgeFamily] {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge) {edgeAt : Nat → Segment ℝ}
    (geom : ∀ t : p.CellIndices, geometry (vertex p) edgeAt (tags t) = (t.geometryWith g.edge)) (i : Nat) :
    (m.cell i).map (geometry (vertex p) edgeAt) = ref.map.history.cell? i := by
  rw [cell_eq rep]
  cases h : ref.map.history.cell? i with
  | none => rfl
  | some c =>
    obtain ⟨t, read, rfl⟩ := verified.2 h
    simp [read, geom]

theorem represented_successors {p : Polygon ℝ} {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (i : Nat) :
    successors m i = LinkedMap.liveSuccessors ref.map.history i := by
  unfold successors LinkedMap.liveSuccessors
  cases h : m.nodes[i]? with
  | none =>
    have outside := Array.getElem?_eq_none_iff.mp h
    simp [Array.getElem?_eq_none (rep.size ▸ outside)]
  | some n =>
    obtain ⟨r, hr, same⟩ := rep.nodes h
    rw [hr]
    cases same <;> rfl

theorem represented_wall_idsWith {p : Polygon ℝ} [g : p.EdgeFamily] {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge) {lo hi a b i j}
    (low : m.cell lo = some a) (high : m.cell hi = some b) (top : a.top = some i)
    (bottom : b.bottom = some j) (same : vertex p i = vertex p j) : i = j := by
  obtain ⟨ltag, _, _, rfl⟩ := cell_readWith rep verified low
  obtain ⟨htag, _, _, rfl⟩ := cell_readWith rep verified high
  obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp top
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp bottom
  simp only [vertex_index] at same
  exact congrArg Fin.val (p.heights (congrArg Point.y same))

/-- A successful cut, including all link repairs, agrees with the exact cut using
the interval enclosures and the original edge and vertex IDs. -/
theorem cut_refines_geometryWith {p : Polygon ℝ} [g : p.EdgeFamily] {m out : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    {es : Array Edge} {boxes : Array Box} {edgeAt : Nat → Segment ℝ}
    (edges : EdgeGeometry es (vertex p) edgeAt) (box : BoxGeometry boxes (vertex p))
    (geom : ∀ t : p.CellIndices, geometry (vertex p) edgeAt (tags t) = (t.geometryWith g.edge))
    (e : p.Index) (rows : List (CellId × p.CellIndices))
    (live : ∀ r ∈ rows, ref.map.history.cell? r.1 = some (r.2.geometryWith g.edge))
    (distinct : (rows.map Prod.fst).Nodup)
    (ran : m.cut es boxes e.val ((g.endpointIds e).1.val, (g.endpointIds e).2.val)
      (rows.map fun r => (r.1, tags r.2)) = some out) :
    let next := ref.cutThreadWith g.edge e (rows.map fun r => (r.1, (r.2.geometryWith g.edge)))
    Represents out next ∧ next.VerifiedWith g.edge ∧ next.map.links.size = next.map.history.nodes.size := by
  apply cut_refinesWith rep verified aligned es boxes e rows live distinct _ ran
  let xs := rows.map exactRow
  let next := ref.cutThreadWith g.edge e xs
  have vnext : next.VerifiedWith g.edge := by
    apply Polygon.IndexedMap.cutThread_verifiedWith verified
    · intro r hr
      obtain ⟨row, h, rfl⟩ := List.mem_map.mp hr
      exact live row h
    · simpa [xs, exactRow, List.map_map, Function.comp_def] using distinct
  dsimp only
  intro snap snapshotOK links lo hi result repaired
  have exits := represented_successors snapshotOK
  exact repair_refines edges box snap next.map.history
    (represented_cellsWith snapshotOK vnext geom) exits
    (fun a b => represented_wall_idsWith snapshotOK vnext a b) links lo hi repaired

theorem thread_rows_live (m : GuardedMap) {points es boxes edge finish}
    (fuel start : Nat) {rows : List (CellId × GuardedCell)}
    (ran : thread m points es boxes edge finish fuel start = some rows) :
    ∀ row ∈ rows, m.cell row.1 = some row.2 := by
  induction fuel generalizing start rows with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨c, hc, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨wall, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · cases rest
      simpa using hc
    · obtain ⟨v, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      cases v with
      | false => contradiction
      | true =>
        obtain ⟨next, _, rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨tail, ht, h⟩ := Option.bind_eq_some_iff.mp rest
        cases h
        simpa only [List.forall_mem_cons] using And.intro hc (ih next ht)

theorem represented_top_idWith {p : Polygon ℝ} [g : p.EdgeFamily] {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge) {id c wall} (v : p.Index)
    (live : m.cell id = some c) (top : c.top = some wall)
    (same : (vertex p wall).y = (vertex p v.val).y) : wall = v.val := by
  obtain ⟨t, _, _, rfl⟩ := cell_readWith rep verified live
  obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp top
  simp only [vertex_index] at same
  exact congrArg Fin.val (p.heights same)

private theorem tag_live_rows {p : Polygon ℝ} [g : p.EdgeFamily] {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge)
    (rows : List (CellId × GuardedCell)) (live : ∀ r ∈ rows, m.cell r.1 = some r.2) :
    ∃ indexed : List (TaggedRow p), indexed.map guardedRow = rows ∧
      ∀ r ∈ indexed, ref.map.history.cell? r.1 = some (r.2.geometryWith g.edge) := by
  induction rows with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons row rest ih =>
    obtain ⟨t, _, h, ht⟩ := cell_readWith rep verified (live row (by simp))
    obtain ⟨rs, hr, good⟩ := ih (fun r mem => live r (by simp [mem]))
    refine ⟨(row.1, t) :: rs, by simp [guardedRow, hr, ht], ?_⟩
    simpa only [List.forall_mem_cons] using And.intro h good

/-- Refinement on the guarded thread's native output rows. -/
theorem cut_refines_rowsWith {p : Polygon ℝ} [g : p.EdgeFamily] {m out : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.VerifiedWith g.edge)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    {es : Array Edge} {boxes : Array Box} {edgeAt : Nat → Segment ℝ}
    (edges : EdgeGeometry es (vertex p) edgeAt) (box : BoxGeometry boxes (vertex p))
    (geom : ∀ t : p.CellIndices, geometry (vertex p) edgeAt (tags t) = (t.geometryWith g.edge))
    (e : p.Index) (rows : List (CellId × GuardedCell))
    (live : ∀ r ∈ rows, m.cell r.1 = some r.2) (distinct : (rows.map Prod.fst).Nodup)
    (ran : m.cut es boxes e.val ((g.endpointIds e).1.val, (g.endpointIds e).2.val) rows = some out) :
    let next := ref.cutThreadWith g.edge e (rows.map fun r => (r.1, geometry (vertex p) edgeAt r.2))
    Represents out next ∧ next.VerifiedWith g.edge ∧ next.map.links.size = next.map.history.nodes.size := by
  obtain ⟨xs, rfl, hl⟩ := tag_live_rows rep verified rows live
  have unique : (xs.map Prod.fst).Nodup := by simpa [guardedRow, List.map_map, Function.comp_def] using distinct
  simpa [guardedRow, List.map_map, Function.comp_def, geom] using
    cut_refines_geometryWith rep verified aligned edges box geom e xs hl unique ran

theorem cell_read {p : Polygon ℝ} {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.Verified) {id c} (read : m.cell id = some c) :
    ∃ t : p.CellIndices, ref.indices[id]? = some t ∧
      ref.map.history.cell? id = some t.geometry ∧ tags t = c :=
  cell_readWith (g := p.boundaryFamily) rep verified read

theorem openWall_refines {p : Polygon ℝ} {m out : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.Verified)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    {id : CellId} {v : p.Index} (ran : m.openWall id v.val = some out) :
    ∃ next, ref.openWall id v = some next ∧ Represents out next ∧ next.Verified ∧
      next.map.links.size = next.map.history.nodes.size :=
  openWall_refinesWith (g := p.boundaryFamily) rep verified aligned ran

theorem cutPass_refines {p : Polygon ℝ} (base : GuardedMap) (ref : p.IndexedMap)
    (verified : ref.Verified) (rows : List (CellId × p.CellIndices))
    (live : ∀ r ∈ rows, ref.map.history.cell? r.1 = some r.2.geometry)
    (e : p.Index) (side : CutSide) (ns : Array (Node ℝ))
    (aligned : base.bounds.size = base.nodes.size) (size : base.nodes.size = ns.size) :
    let guarded := rows.map fun r => (r.1, tags r.2)
    let exact := rows.map fun r => (r.1, r.2.geometry)
    let runs := TrapezoidMap.cutRuns (p.edge e) side exact
    cutPass base guarded e.val (match side with | .left => true | .right => false) =
      (runs.foldl (fun m r => appendCell m (tags (Polygon.IndexedMap.runIndices ref e side r))) base,
        (TrapezoidMap.appendRuns ns runs).2.map Prod.snd) :=
  cutPass_refinesWith (g := p.boundaryFamily) base ref verified rows live e side ns aligned size

theorem cut_refines {p : Polygon ℝ} {m out : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.Verified)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    (es : Array Edge) (boxes : Array Box) (e : p.Index) (rows : List (CellId × p.CellIndices))
    (live : ∀ r ∈ rows, ref.map.history.cell? r.1 = some r.2.geometry)
    (distinct : (rows.map Prod.fst).Nodup)
    (repairOK : let next := ref.cutThread e (rows.map fun r => (r.1, r.2.geometry))
      ∀ snap : GuardedMap, Represents snap { next with map := { next.map with links := snap.links } } →
        ∀ links lo hi result, repair snap es boxes links lo hi = some result →
        result = LinkedMap.repairEdge next.map.history links lo hi)
    (ran : m.cut es boxes e.val ((p.endpointIds e).1.val, (p.endpointIds e).2.val)
      (rows.map fun r => (r.1, tags r.2)) = some out) :
    let next := ref.cutThread e (rows.map fun r => (r.1, r.2.geometry))
    Represents out next ∧ next.Verified ∧ next.map.links.size = next.map.history.nodes.size :=
  cut_refinesWith (g := p.boundaryFamily) rep verified aligned es boxes e rows live distinct repairOK ran

theorem represented_cells {p : Polygon ℝ} {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.Verified) {edgeAt : Nat → Segment ℝ}
    (geom : ∀ t : p.CellIndices, geometry (vertex p) edgeAt (tags t) = t.geometry) (i : Nat) :
    (m.cell i).map (geometry (vertex p) edgeAt) = ref.map.history.cell? i :=
  represented_cellsWith (g := p.boundaryFamily) rep verified geom i

theorem represented_wall_ids {p : Polygon ℝ} {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.Verified) {lo hi a b i j}
    (low : m.cell lo = some a) (high : m.cell hi = some b) (top : a.top = some i)
    (bottom : b.bottom = some j) (same : vertex p i = vertex p j) : i = j :=
  represented_wall_idsWith (g := p.boundaryFamily) rep verified low high top bottom same

theorem represented_top_id {p : Polygon ℝ} {m : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.Verified) {id c wall} (v : p.Index)
    (live : m.cell id = some c) (top : c.top = some wall)
    (same : (vertex p wall).y = (vertex p v.val).y) : wall = v.val :=
  represented_top_idWith (g := p.boundaryFamily) rep verified v live top same

theorem cut_refines_geometry {p : Polygon ℝ} {m out : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.Verified)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    {es : Array Edge} {boxes : Array Box} {edgeAt : Nat → Segment ℝ}
    (edges : EdgeGeometry es (vertex p) edgeAt) (box : BoxGeometry boxes (vertex p))
    (geom : ∀ t : p.CellIndices, geometry (vertex p) edgeAt (tags t) = t.geometry)
    (e : p.Index) (rows : List (CellId × p.CellIndices))
    (live : ∀ r ∈ rows, ref.map.history.cell? r.1 = some r.2.geometry)
    (distinct : (rows.map Prod.fst).Nodup)
    (ran : m.cut es boxes e.val ((p.endpointIds e).1.val, (p.endpointIds e).2.val)
      (rows.map fun r => (r.1, tags r.2)) = some out) :
    let next := ref.cutThread e (rows.map fun r => (r.1, r.2.geometry))
    Represents out next ∧ next.Verified ∧ next.map.links.size = next.map.history.nodes.size :=
  cut_refines_geometryWith (g := p.boundaryFamily) rep verified aligned edges box geom e rows live distinct ran

theorem cut_refines_rows {p : Polygon ℝ} {m out : GuardedMap} {ref : p.IndexedMap}
    (rep : Represents m ref) (verified : ref.Verified)
    (aligned : ref.map.links.size = ref.map.history.nodes.size)
    {es : Array Edge} {boxes : Array Box} {edgeAt : Nat → Segment ℝ}
    (edges : EdgeGeometry es (vertex p) edgeAt) (box : BoxGeometry boxes (vertex p))
    (geom : ∀ t : p.CellIndices, geometry (vertex p) edgeAt (tags t) = t.geometry)
    (e : p.Index) (rows : List (CellId × GuardedCell))
    (live : ∀ r ∈ rows, m.cell r.1 = some r.2) (distinct : (rows.map Prod.fst).Nodup)
    (ran : m.cut es boxes e.val ((p.endpointIds e).1.val, (p.endpointIds e).2.val) rows = some out) :
    let next := ref.cutThread e (rows.map fun r => (r.1, geometry (vertex p) edgeAt r.2))
    Represents out next ∧ next.Verified ∧ next.map.links.size = next.map.history.nodes.size :=
  cut_refines_rowsWith (g := p.boundaryFamily) rep verified aligned edges box geom e rows live distinct ran

end Seidel.IEEE.Binary64.GuardedMap
