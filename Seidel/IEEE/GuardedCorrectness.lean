import Seidel.IEEE.Polygon
import Seidel.IEEE.GuardedTableRef
import Seidel.IEEE.GuardedControllerRef

namespace Seidel.IEEE.Binary64

open Chazelle.Polygon (Triangle)

private theorem triangulateIndexed_correct {input : Array (Point Float)}
    {s : GuardedSweep} (ready : s.Valid input) (simple : (GuardedSweep.original input).Simple)
    (order : List ready.polygon.Index)
    (perm : (order.map ready.polygon.edge).Perm ready.polygon.edges)
    {triangles : List Triangle}
    (run : triangulatePreparedOrder s (order.map Fin.val) = some triangles) :
    (GuardedSweep.original input).Triangulates triangles := by
  have simpleSweep := ready.polygon_simple simple
  obtain ⟨m, built, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨table, read, finished⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r, ran, _, verified, correct⟩ :=
    ready.polygon.trapezoidateIndexed_prefix_correct simpleSweep perm order.length
  rw [List.take_length] at ran correct
  obtain ⟨ref, builtRef, rep⟩ := GuardedMap.build_refines ready simpleSweep order perm built
  have eq := Option.some.inj (builtRef.symm.trans ran)
  subst ref
  have tableEq := GuardedMap.table_refines ready rep read
  have tableValid := Barish.fastTrapTable_valid_of_perm simpleSweep correct verified
    ((List.reverse_perm _).trans perm)
  rw [tableEq] at tableValid
  have out := guardedFinishBoxes_native_correct s.boxes ready.polygon simpleSweep
    ready.boxes_size ready.boxes_enclose table tableValid finished
  rw [ready.interpretedSweep] at out
  exact (Barish.shearPolygon_triangulates_iff _ _ _).mp out

/-- A completed guarded run for any edge permutation of a simple prepared
input gives a conforming triangulation of its original binary64 vertices. -/
theorem triangulatePreparedOrder_correct {input : Array (Point Float)}
    {s : GuardedSweep} (ready : s.Valid input) (simple : (GuardedSweep.original input).Simple)
    {order : List Nat} (perm : order.Perm (List.range input.size)) {ts : List Triangle}
    (run : triangulatePreparedOrder s order = some ts) :
    (GuardedSweep.original input).Triangulates ts := by
  let indexed : List ready.polygon.Index := order.attach.map fun i =>
    ⟨i.val, ready.polygon_size.symm ▸ List.mem_range.mp (perm.mem_iff.mp i.property)⟩
  have vals : indexed.map Fin.val = order := by
    simp [indexed, List.map_map, Function.comp_def]
  have refVals : (List.finRange ready.polygon.vertices.size).map Fin.val = List.range input.size := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  have ip : indexed.Perm (List.finRange ready.polygon.vertices.size) :=
    (List.map_perm_map_iff Fin.val_injective).mp (by rwa [vals, refVals])
  have edges : (indexed.map ready.polygon.edge).Perm ready.polygon.edges := by
    simpa only [Polygon.edges, List.ofFn_eq_map] using ip.map ready.polygon.edge
  exact triangulateIndexed_correct ready simple indexed edges (vals ▸ run)

/-- Every successful draw outcome gives a conforming triangulation. A
simple polygon can still decline at input separation or an interval test. -/
theorem triangulateNative_correct (input : Array (Point Float))
    (simple : (GuardedSweep.original input).Simple) {ts : List Triangle}
    (run : some ts ∈ triangulateNative input (fun k => List.finRange (k + 2))) :
    (GuardedSweep.original input).Triangulates ts := by
  unfold triangulateNative at run
  cases prepared : prepareSweep input with
  | none => simp [prepared] at run
  | some s =>
    simp only [prepared] at run
    have ready := prepareSweep_sound prepared
    let ids := (List.range s.points.size).toArray
    change some ts ∈ (Shuffle.generate (fun k => List.finRange (k + 2)) ids).flatMap
      (fun order => [triangulatePreparedOrder s order.toList]) at run
    obtain ⟨order, draws, answer⟩ := List.mem_flatMap.mp run
    have uniform := Shuffle.generate_uniform ids (by
      simpa only [ids, List.toList_toArray] using List.nodup_range : ids.toList.Nodup)
    have fromDraws : order.toList ∈
        (Shuffle.generate (fun k => List.finRange (k + 2)) ids).map Array.toList :=
      List.mem_map.mpr ⟨order, draws, rfl⟩
    have permutation := List.mem_permutations.mp (uniform.mem_iff.mp fromDraws)
    apply triangulatePreparedOrder_correct ready simple (by simpa [ids, ready.points] using permutation)
    exact (List.mem_singleton.mp answer).symm

/-- The raw-word entry point has the same successful-run guarantee. -/
theorem triangulate_correct (vertices : Array RawPoint)
    (simple : (GuardedSweep.original
      (vertices.map fun v => ⟨Float.ofBits v.x, Float.ofBits v.y⟩)).Simple)
    {ts : List Triangle}
    (run : some ts ∈ triangulate vertices (fun k => List.finRange (k + 2))) :
    (GuardedSweep.original
      (vertices.map fun v => ⟨Float.ofBits v.x, Float.ofBits v.y⟩)).Triangulates ts :=
  triangulateNative_correct _ simple run

end Seidel.IEEE.Binary64
