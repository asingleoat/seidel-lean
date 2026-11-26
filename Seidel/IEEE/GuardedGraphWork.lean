import Seidel.GraphPhaseCost
import Seidel.IEEE.GuardedDomainLayout

namespace Seidel.IEEE.Binary64.GuardedMap

open LinkedMap (RingSeed)
open private family_heights from Seidel.IEEE.GuardedGraphRef

private theorem append_flags {old : List (Segment ℝ)} (commands : List (Insertion ℝ)) (last : Insertion ℝ)
    (valid : Insertion.CorrectFlags old commands)
    (more : Insertion.CorrectFlags ((commands.map (·.edge)).reverse ++ old) [last]) :
    Insertion.CorrectFlags old (commands ++ [last]) := by
  induction commands generalizing old with
  | nil => exact more
  | cons c rest ih =>
    exact ⟨valid.1, valid.2.1, ih valid.2.2 (by simpa [List.reverse_cons, List.append_assoc] using more)⟩

private theorem rootCommands_spec {α : Type} (edge : α → Segment ℝ) (ids : List α) :
    (graphRootCommands edge ids).map (·.edge) = (ids.map edge).reverse ∧
      Insertion.CorrectFlags [] (graphRootCommands edge ids) := by
  classical
  induction ids with
  | nil => exact ⟨rfl, trivial⟩
  | cons head tail ih =>
    refine ⟨by simp [graphRootCommands, ih.1], ?_⟩
    apply append_flags _ _ ih.2
    simp [ih.1, Insertion.CorrectFlags]

/-- Reference annotations used by the guarded controller's root-replay proof. -/
noncomputable def graphAnnotations (forward : List (Segment ℝ)) : List (Insertion ℝ) :=
  graphRootCommands id forward.reverse

theorem graphAnnotations_correct (input : Finset (Segment ℝ)) :
    LinkedMap.CorrectAnnotator input graphAnnotations := by
  intro forward _ _
  simpa [graphAnnotations] using rootCommands_spec id forward.reverse

theorem graphAnnotations_eq_rootCommands {α : Type} (edge : α → Segment ℝ) (ids : List α) :
    graphAnnotations ((ids.map edge).reverse) = graphRootCommands edge ids := by
  have auxiliary (xs : List α) : graphRootCommands id (xs.map edge) = graphRootCommands edge xs := by
    induction xs with
    | nil => rfl
    | cons i is ih => simp [graphRootCommands, ih]
  simpa only [graphAnnotations, List.reverse_reverse] using auxiliary ids

namespace SuccessorSpec

open private dir oriented from Seidel.IEEE.GuardedGraphRefreshRef

variable {p : Polygon ℝ} {successor : Array Nat} (t : SuccessorSpec p successor)

private noncomputable def wordEdge := @familyEdge p t.family

private noncomputable def inputEdges := ((List.range p.vertices.size).map t.wordEdge).toFinset

private theorem wordEdges_eq :
    (List.range p.vertices.size).map t.wordEdge = (List.finRange p.vertices.size).map t.segment := by
  apply List.ext_getElem
  · simp
  · intro i left right
    have bound : i < p.vertices.size := by simpa using right
    simp [wordEdge, bound, familyEdge]

private theorem edges_nodup : ((List.range p.vertices.size).map t.wordEdge).Nodup := by
  rw [t.wordEdges_eq]
  exact (List.nodup_finRange _).map t.segment_injective

private theorem input_card : t.inputEdges.card = p.vertices.size := by
  simp [inputEdges, List.toFinset_card_of_nodup t.edges_nodup]

noncomputable def blockSeed (r : RingBlock) : RingSeed ℝ :=
  let i : p.Index := if h : r.offset < p.vertices.size then ⟨r.offset, h⟩ else ⟨0, Nat.zero_lt_of_lt p.atLeastThree⟩
  ⟨t.wordEdge r.offset, dir t i⟩

/-- Exact point and direction of the guarded seed query from the ring offset
towards its successor. -/
theorem blockSeed_query (r : RingBlock) (i : p.Index) (atStart : r.offset = i.val) :
    (t.blockSeed r).origin = vertex p r.offset ∧
    (t.blockSeed r).ray = rayDirection (vertex p) r.offset (t.next i).val := by
  simpa [blockSeed, atStart, wordEdge, LinkedMap.RingSeed.origin, LinkedMap.RingSeed.ray] using
    And.intro (oriented t i).1 (oriented t i).2.2

private noncomputable def blockPhases (r : RingBlock) : List (Segment ℝ) → List Nat :=
  LinkedMap.untouchedSeedPhases p.vertices.size (r.indices.map t.wordEdge).toFinset

/-- Charge the packed graph's actual permutation of integer edge IDs using
its first outgoing edge in each ring and only the still-untouched phases. -/
noncomputable def phasedWork (rings : List RingBlock) (order : Array Nat) : Nat :=
  LinkedMap.graphMapWork t.inputEdges graphAnnotations rings t.blockSeed t.blockPhases
    (order.toList.map t.wordEdge).reverse

theorem randomized_phasedWork_le {rings : List RingBlock} (layout : GraphLayout p successor rings)
    (nc : ∀ i j, i ≠ j → (t.segment i).NonCrossing (t.segment j)) :
    ((((Shuffle.generate (fun i => List.finRange (i + 2)) (List.range p.vertices.size).toArray).map
      (t.phasedWork rings)).sum : ℚ) / p.vertices.size.factorial : ℚ) ≤
        140 * (p.vertices.size + 1 : ℝ) * (logStar2 p.vertices.size + 1 : Nat) +
          12 * (1 + Real.log p.vertices.size) * rings.length := by
  let : p.EdgeFamily := t.family
  have listing : ((List.range p.vertices.size).map t.wordEdge).Perm t.inputEdges.toList :=
    (List.toFinset_toList t.edges_nodup).symm
  have geom : ((List.finRange p.vertices.size).map t.segment).Perm t.inputEdges.toList := t.wordEdges_eq ▸ listing
  have noncross : NonCrossingPrefix t.inputEdges.toList := by
    intro a ha b hb diff
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (geom.mem_iff.mpr ha)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (geom.mem_iff.mpr hb)
    exact nc _ _ (fun eq => diff (congrArg t.segment eq))
  have heights : DistinctVertexHeights t.inputEdges.toList :=
    (family_heights (g := t.family) (List.finRange p.vertices.size)).mono (fun _ => geom.mem_iff.mpr)
  have member (r : RingBlock) (h : r ∈ rings) : (t.blockSeed r).edge ∈ t.inputEdges := by
    have ring := layout.ring r h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r.offset, List.mem_range.mpr (by omega), rfl⟩)
  have expectation := LinkedMap.uniform_graphMapWork_log_le t.inputEdges noncross heights graphAnnotations
    (graphAnnotations_correct _) rings t.blockSeed member t.blockPhases
  have draws := LinkedMap.graphMean_draw (List.range p.vertices.size).toArray (by simpa using List.nodup_range (n := p.vertices.size)) t.wordEdge t.inputEdges
    (by simpa using listing) (LinkedMap.graphMapWork t.inputEdges graphAnnotations rings t.blockSeed t.blockPhases)
  rw [← draws, t.input_card] at expectation
  exact expectation

end SuccessorSpec
end Seidel.IEEE.Binary64.GuardedMap

namespace Seidel.IEEE.Binary64.GuardedDomain

private theorem ringBlocks_length (offset : Nat) (sizes : List Nat) :
    (GuardedMap.ringBlocks offset sizes).length = sizes.length := by
  induction sizes generalizing offset with
  | nil => rfl
  | cons size sizes ih => simp [GuardedMap.ringBlocks, ih]

/-- On a prepared valid polygonal domain, the phased map's exact geometric
charge on the guarded builder's bounded-draw ensemble has the expected
multi-ring bound. The number of rings includes the outer boundary. -/
theorem randomized_domainMapWork_le {rings : PolygonRings} {d : GuardedDomain}
    (valid : rings.model.Valid) (prepared : prepare rings = some d) :
    ∃ (ready : d.sweep.Valid rings.points) (t : GuardedMap.SuccessorSpec ready.polygon d.successor),
      ((((Shuffle.generate (fun i => List.finRange (i + 2)) (List.range d.sweep.points.size).toArray).map
        (t.phasedWork rings.blocks)).sum : ℚ) / rings.points.size.factorial : ℚ) ≤
        140 * (rings.points.size + 1 : ℝ) * (logStar2 rings.points.size + 1 : Nat) +
          12 * (1 + Real.log rings.points.size) * (rings.holes.length + 1 : Nat) := by
  obtain ⟨ready, ⟨t⟩, _, _⟩ := prepare_cycles prepared
  have bound := t.randomized_phasedWork_le (prepare_layout prepared ready) (prepare_noncrossing prepared valid ready t)
  rw [ready.polygon_size] at bound
  refine ⟨ready, t, ?_⟩
  simpa only [ready.points, PolygonRings.blocks, ringBlocks_length, PolygonRings.ringSizes,
    List.length_cons, List.length_map] using bound

end Seidel.IEEE.Binary64.GuardedDomain
