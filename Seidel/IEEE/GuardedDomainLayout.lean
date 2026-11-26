import Seidel.IEEE.GuardedDomainRef
import Seidel.IEEE.GuardedGraphLayout
import Seidel.IEEE.GuardedDomainMap
import Seidel.IEEE.GuardedGraphPhaseRef

namespace Seidel.IEEE.Binary64.GuardedDomain

open GuardedMap (GraphLayout RingBlock nextVertex ringBlocks ringBlocks_indices)
open private appendRing from Seidel.IEEE.GuardedDomain
open private points_size from Seidel.IEEE.GuardedDomainRef

theorem blocks_partition (r : PolygonRings) :
    r.blocks.flatMap RingBlock.indices = List.range r.points.size := by
  simp [PolygonRings.blocks, PolygonRings.ringSizes, ringBlocks_indices, points_size, List.range_eq_range']

private def BlockReads (successor : Array Nat) (r : RingBlock) : Prop :=
  3 ≤ r.size ∧ r.offset + r.size ≤ successor.size ∧
    ∀ j < r.size, successor[r.offset+j]? = some (r.offset + nextVertex r.size j)

private theorem append_reads {prior next : Array Nat × Array Bool} {p : Array (Point Float)}
    {outer : Bool} (run : appendRing prior p outer = some next) :
    next.1.size = prior.1.size + p.size ∧
      (∀ i < prior.1.size, next.1[i]? = prior.1[i]?) ∧
      BlockReads next.1 ⟨prior.1.size, p.size⟩ := by
  obtain ⟨sign, found, step⟩ := Option.bind_eq_some_iff.mp run
  have minimum : 3 ≤ p.size := by
    unfold winding at found
    split at found
    · contradiction
    · omega
  let chunk := (List.range p.size).toArray.map fun j => prior.1.size + nextVertex p.size j
  have size : chunk.size = p.size := by simp [chunk]
  cases step
  change (prior.1 ++ chunk).size = _ ∧ _ ∧ BlockReads (prior.1 ++ chunk) _
  refine ⟨by simp [size], fun _ hi => Array.getElem?_append_left hi, minimum, ?_, ?_⟩
  · simp [size]
  · intro j hj
    rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp [chunk, hj]

private theorem transfer_reads {source target : Array Nat}
    (size : source.size ≤ target.size) (same : ∀ i < source.size, target[i]? = source[i]?)
    {r : RingBlock} (before : BlockReads source r) : BlockReads target r := by
  refine ⟨before.1, before.2.1.trans size, fun j hj => ?_⟩
  rw [same _ (by have := before.2.1; omega)]
  exact before.2.2 j hj

private theorem fold_reads {initial out : Array Nat × Array Bool} (holes : List (Array (Point Float)))
    (run : holes.foldlM (fun prior p => appendRing prior p false) initial = some out) :
    out.1.size = initial.1.size + (holes.map Array.size).sum ∧
      (∀ i < initial.1.size, out.1[i]? = initial.1[i]?) ∧
      ∀ r ∈ ringBlocks initial.1.size (holes.map Array.size), BlockReads out.1 r := by
  induction holes generalizing initial with
  | nil =>
    cases run
    simp [ringBlocks]
  | cons p ps ih =>
    obtain ⟨state, step, tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨size, keeps, new⟩ := append_reads step
    obtain ⟨total, restKeeps, blocks⟩ := ih tail
    have mono : initial.1.size ≤ state.1.size := by omega
    refine ⟨by simpa only [size, List.map_cons, List.sum_cons, Nat.add_assoc] using total,
      fun i hi => (restKeeps i (hi.trans_le mono)).trans (keeps i hi),
      fun r mem => ?_⟩
    simp only [List.map_cons, ringBlocks, List.mem_cons] at mem
    rcases mem with same | h
    · subst r
      exact transfer_reads (by omega) restKeeps new
    · exact blocks r (by simpa only [size] using h)

/-- The contiguous blocks used by phase tracing agree with the prepared
successors, covering every global vertex ID once. -/
theorem prepare_layout {r : PolygonRings} {d : GuardedDomain} (run : prepare r = some d)
    (ready : d.sweep.Valid r.points) : GraphLayout ready.polygon d.successor r.blocks := by
  obtain ⟨sweep, swept, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨outer, start, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨out, finished, run⟩ := Option.bind_eq_some_iff.mp run
  cases run
  obtain ⟨size, _, outerReads⟩ := append_reads start
  have size : outer.1.size = r.outer.size := by simpa using size
  obtain ⟨total, keep, all⟩ := fold_reads r.holes finished
  have points := points_size r
  have length : out.1.size = ready.polygon.vertices.size := by
    rw [ready.polygon_size, points, total, size]
  refine ⟨fun i => ?_, fun b mem => ?_⟩
  · have hit : i.val ∈ r.blocks.flatMap RingBlock.indices := by
      rw [blocks_partition]
      exact List.mem_range.mpr (by simpa using i.isLt)
    exact List.mem_flatMap.mp hit
  · simp only [PolygonRings.blocks, PolygonRings.ringSizes, ringBlocks, List.mem_cons, Nat.zero_add] at mem
    have found : BlockReads out.1 b := by
      rcases mem with same | rest
      · subst b
        exact transfer_reads (by omega) keep outerReads
      · exact all b (by simpa only [size] using rest)
    exact ⟨found.1, length ▸ found.2.1, found.2.2⟩

/-- The phased domain path inserts exactly the boundary edges once, with
the same underlying history and neighbor links as exact root replay. -/
theorem buildDomainPhasedMap_correct {r : PolygonRings} {d : GuardedDomain}
    {m : GuardedMap} {edges : Array GuardedMap.Edge} {order : List Nat}
    (valid : r.model.Valid) (prepared : prepare r = some d)
    (built : GuardedMap.buildGraphPhased d.sweep d.successor r.blocks order = some (m, edges)) :
    ∃ (ready : d.sweep.Valid r.points) (t : GuardedMap.SuccessorSpec ready.polygon d.successor)
        (indexed : List ready.polygon.Index) (ref : ready.polygon.IndexedMap),
      indexed.map Fin.val = order ∧ indexed.Perm (List.finRange ready.polygon.vertices.size) ∧
      GuardedMap.Represents m ref ∧ ref.VerifiedWith t.segment ∧
        ref.map.CorrectPrefix (indexed.reverse.map t.segment) ∧
        LinkedMap.empty.insertAll (GuardedMap.graphRootCommands t.segment indexed.reverse) = some ref.map ∧
        @GuardedMap.FamilyIds ready.polygon t.family edges := by
  obtain ⟨ready, ⟨t⟩, _, _⟩ := prepare_cycles prepared
  exact ⟨ready, t, GuardedMap.buildGraphPhased_complete ready t (prepare_layout prepared ready)
    (prepare_noncrossing prepared valid ready t) built⟩

end Seidel.IEEE.Binary64.GuardedDomain
