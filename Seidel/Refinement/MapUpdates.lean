import Seidel.Refinement.ScalarMap

/-! The history and neighbor updates use IDs for graph operations and scalar
comparisons for all geometric decisions. Both are preserved by an ordered
field embedding, even for intermediate maps with missing links. -/

namespace Seidel.Refinement

open private TrapezoidMap.collectRuns TrapezoidMap.appendRuns from Seidel.Thread
open private LinkedMap.walkThread from Seidel.Neighbors
open private Trapezoid.combineBounds Trapezoid.overlapAt from Seidel.WallOverlap

variable {A B : Type} [Field A] [LinearOrder A] [Field B] [LinearOrder B]
variable (f : A →+*o B)

def mapRow (r : CellId × Trapezoid A) : CellId × Trapezoid B := (r.1, mapCell f r.2)

def mapRun (r : TrapezoidMap.CutRun A) : TrapezoidMap.CutRun B :=
  ⟨mapCell f r.cell, r.sourcesRev⟩

private theorem map_cutHalf (s : Segment A) (side : CutSide) (c : Trapezoid A) :
    TrapezoidMap.cutHalf (mapSegment f s) side (mapCell f c) =
      mapCell f (TrapezoidMap.cutHalf s side c) := by
  cases side <;> rfl

private theorem map_option_eq {α β : Type} {g : α → β} (inj : Function.Injective g)
    (x y : Option α) : x.map g = y.map g ↔ x = y := by
  cases x <;> cases y <;> simp [inj.eq_iff]

private theorem map_collectRuns (s : Segment A) (side : CutSide) (r : TrapezoidMap.CutRun A)
    (rows : List (CellId × Trapezoid A)) :
    TrapezoidMap.collectRuns (mapSegment f s) side (mapRun f r) (rows.map (mapRow f)) =
      (TrapezoidMap.collectRuns s side r rows).map (mapRun f) := by
  induction rows generalizing r with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨id, c⟩ := row
    simp only [List.map_cons, mapRow, TrapezoidMap.collectRuns, map_cutHalf, mapRun, mapCell_top,
      mapCell_bottom, mapCell_left, mapCell_right, map_option_eq (mapPoint_injective f),
      map_option_eq (mapSegment_injective f)]
    split_ifs
    · exact ih ⟨{ r.cell with top := (TrapezoidMap.cutHalf s side c).top }, id :: r.sourcesRev⟩
    · exact congrArg (_ :: ·) (ih ⟨TrapezoidMap.cutHalf s side c, [id]⟩)

theorem map_cutRuns (s : Segment A) (side : CutSide) (rows : List (CellId × Trapezoid A)) :
    TrapezoidMap.cutRuns (mapSegment f s) side (rows.map (mapRow f)) =
      (TrapezoidMap.cutRuns s side rows).map (mapRun f) := by
  cases rows with
  | nil => rfl
  | cons row rest =>
    obtain ⟨id, c⟩ := row
    simp only [List.map_cons, mapRow, TrapezoidMap.cutRuns, map_cutHalf]
    exact map_collectRuns f s side ⟨TrapezoidMap.cutHalf s side c, [id]⟩ rest

private theorem map_appendRuns (nodes : Array (Node A)) (runs : List (TrapezoidMap.CutRun A)) :
    TrapezoidMap.appendRuns (nodes.map (mapNode f)) (runs.map (mapRun f)) =
      ((TrapezoidMap.appendRuns nodes runs).1.map (mapNode f), (TrapezoidMap.appendRuns nodes runs).2) := by
  induction runs generalizing nodes with
  | nil => rfl
  | cons run rest ih =>
    simp only [TrapezoidMap.appendRuns, List.map_cons, Array.size_map]
    specialize ih (nodes.push (.sink run.cell))
    simp only [Array.map_push, mapNode] at ih
    rw [show (mapRun f run).cell = mapCell f run.cell from rfl, ih]
    rfl

private theorem map_replaceCuts (nodes : Array (Node A)) (s : Segment A)
    (entries : List ((CellId × CellId) × (CellId × CellId))) :
    entries.foldl (fun acc p => acc.setIfInBounds p.1.1 (.x (mapSegment f s) p.1.2 p.2.2))
        (nodes.map (mapNode f)) =
      (entries.foldl (fun acc p => acc.setIfInBounds p.1.1 (.x s p.1.2 p.2.2)) nodes).map
        (mapNode f) := by
  induction entries generalizing nodes with
  | nil => rfl
  | cons p rest ih =>
    simpa only [List.foldl_cons, Array.map_setIfInBounds, mapNode] using
      ih (nodes.setIfInBounds p.1.1 (.x s p.1.2 p.2.2))

theorem map_applyThread (m : TrapezoidMap A) (s : Segment A)
    (rows : List (CellId × Trapezoid A)) :
    (mapHistory f m).applyThread (mapSegment f s) (rows.map (mapRow f)) =
      mapHistory f (m.applyThread s rows) := by
  simp only [TrapezoidMap.applyThread, mapHistory_nodes, map_cutRuns, map_appendRuns]
  exact congrArg TrapezoidMap.mk (map_replaceCuts f _ _ _)

private theorem map_split (m : TrapezoidMap A) (id : CellId) (p : Point A) (c : Trapezoid A) :
    (mapHistory f m).split id (.y (mapPoint f p).y)
      {mapCell f c with top := some (mapPoint f p)} {mapCell f c with bottom := some (mapPoint f p)} =
      mapHistory f (m.split id (.y p.y) {c with top := some p} {c with bottom := some p}) := by
  simp [mapHistory, TrapezoidMap.split, mapNode, mapCell]

private theorem bindSome {α β : Type} (x : α) (k : α → Option β) :
    (some x >>= k) = k x := rfl

private theorem bindNone {α β : Type} (k : α → Option β) :
    (none >>= k) = none := rfl

theorem map_openWall (m : LinkedMap A) (id : CellId) (p : Point A) :
    (mapLinked f m).openWall id (mapPoint f p) = (m.openWall id p).map (mapLinked f) := by
  cases hc : m.history.cell? id <;> cases hl : m.links[id]? <;>
    simp only [LinkedMap.openWall, mapLinked_history, mapLinked_links, mapHistory_cell, hc, hl,
      Option.map_some, Option.map_none, bindSome, bindNone, mapHistory_size]
  split_ifs <;> simp [mapLinked]
  exact map_split f m.history id p _

private theorem map_nextAbove (m : LinkedMap A) (id : CellId) (y x : A) :
    (mapLinked f m).nextAbove id (f y) (f x) = m.nextAbove id y x := by
  unfold LinkedMap.nextAbove
  simp only [mapLinked_links, mapLinked_history, mapHistory_cell]
  congr 1
  funext ls
  congr 1
  funext n
  cases h : m.history.cell? n <;> simp

private theorem map_walkThread (m : LinkedMap A) (s : Segment A) (id : CellId) (fuel : Nat) :
    LinkedMap.walkThread (mapLinked f m) (mapSegment f s) id fuel =
      (LinkedMap.walkThread m s id fuel).map (List.map (mapRow f)) := by
  induction fuel generalizing id with
  | zero => rfl
  | succ k ih =>
    cases hc : m.history.cell? id with
    | none => simp [LinkedMap.walkThread, hc]
    | some c =>
      cases ht : c.top with
      | none => simp [LinkedMap.walkThread, hc, ht]
      | some p =>
        simp only [LinkedMap.walkThread, mapLinked_history, mapHistory_cell, hc, Option.map_some,
          bindSome, mapCell_top, ht, mapPoint_y, mapSegment_upper, scalar_eq, scalar_lt,
          map_xAt, map_nextAbove, ih]
        split_ifs <;> try rfl
        cases hn : m.nextAbove id p.y (s.xAt p.y) <;> simp [Option.bind]
        rename_i n
        cases LinkedMap.walkThread m s n k <;> rfl

theorem map_findThreadFrom (m : LinkedMap A) (s : Segment A) (id : CellId) :
    (mapLinked f m).findThreadFrom (mapSegment f s) id =
      (m.findThreadFrom s id).map (List.map (mapRow f)) := by
  simpa only [LinkedMap.findThreadFrom, mapLinked_history, mapHistory_size] using
    map_walkThread f m s id m.history.nodes.size

private theorem map_combineBounds (g : A → A → A) (g' : B → B → B)
    (h : ∀ a b, g' (f a) (f b) = f (g a b)) (a b : Option A) :
    Trapezoid.combineBounds g' (a.map f) (b.map f) = (Trapezoid.combineBounds g a b).map f := by
  cases a <;> cases b <;> simp [Trapezoid.combineBounds, h]

private theorem map_boundAt (b : Option (Segment A)) (y : A) :
    (b.map (mapSegment f)).map (·.xAt (f y)) = (b.map (·.xAt y)).map f := by
  cases b <;> simp

private theorem map_overlapAt (a b : Trapezoid A) (y : A) :
    Trapezoid.overlapAt (mapCell f a) (mapCell f b) (f y) = Trapezoid.overlapAt a b y := by
  simp only [Trapezoid.overlapAt, mapCell_left, mapCell_right, map_boundAt,
    map_combineBounds f max max (fun _ _ => f.monotone'.map_max.symm),
    map_combineBounds f min min (fun _ _ => f.monotone'.map_min.symm)]
  cases Trapezoid.combineBounds max (a.left.map (·.xAt y)) (b.left.map (·.xAt y)) <;>
    cases Trapezoid.combineBounds min (a.right.map (·.xAt y)) (b.right.map (·.xAt y)) <;> simp

private theorem map_sharesWallAbove (a b : Trapezoid A) :
    (mapCell f a).sharesWallAbove (mapCell f b) = a.sharesWallAbove b := by
  cases ht : a.top <;> cases hb : b.bottom <;>
    simp [Trapezoid.sharesWallAbove, ht, hb, map_overlapAt]

private theorem map_liveSuccessors (h : TrapezoidMap A) (id : CellId) :
    LinkedMap.liveSuccessors (mapHistory f h) id = LinkedMap.liveSuccessors h id := by
  simp only [LinkedMap.liveSuccessors, mapHistory_nodes, Array.getElem?_map]
  cases h.nodes[id]? with
  | none => rfl
  | some n => cases n <;> rfl

private theorem map_connectIfShared (h : TrapezoidMap A) (ls : Array NeighborLinks) (i j : CellId) :
    LinkedMap.connectIfShared (mapHistory f h) ls i j = LinkedMap.connectIfShared h ls i j := by
  cases hi : h.cell? i <;> cases hj : h.cell? j <;>
    simp [LinkedMap.connectIfShared, hi, hj, map_sharesWallAbove]

private theorem map_repairEdge (h : TrapezoidMap A) (ls : Array NeighborLinks) (i j : CellId) :
    LinkedMap.repairEdge (mapHistory f h) ls i j = LinkedMap.repairEdge h ls i j := by
  simp only [LinkedMap.repairEdge, map_liveSuccessors, map_connectIfShared]

theorem map_cutThread (m : LinkedMap A) (s : Segment A) (rows : List (CellId × Trapezoid A)) :
    (mapLinked f m).cutThread (mapSegment f s) (rows.map (mapRow f)) =
      mapLinked f (m.cutThread s rows) := by
  simp only [LinkedMap.cutThread, mapLinked_history, mapLinked_links, map_applyThread,
    mapHistory_size, map_repairEdge, List.map_map, Function.comp_def, mapRow]
  rfl

end Seidel.Refinement
