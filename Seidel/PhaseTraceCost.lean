import Seidel.BoundaryTrace
import Seidel.PrefixDistribution
import Mathlib.Data.List.FinRange

namespace Seidel.Polygon

open scoped BigOperators

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (P : Polygon K)

/-- The number of read-only rows used to refresh the cache at rank `r`.
The preceding map is built by replaying the designated prefix. -/
def phaseTraceRows (r : Nat) (order : List P.Index) : Option Nat := do
  let inserted := order.take r
  let m ← P.trapezoidateIndexed inserted
  let cache ← m.cachePhase inserted.reverse
  return cache.rows

private noncomputable def phaseCharge (r : Nat) (order : List (Segment K)) : Nat :=
  let chosen := (order.take r).toFinset
  ∑ s ∈ P.edges.toFinset \ chosen, ((deletionCrossings (insert s chosen) s).card + 1)

private theorem phaseTraceRows_le (simple : P.Simple) (r : Nat) (order : List P.Index)
    (perm : (order.map P.edge).Perm P.edges) :
    ∃ rows, P.phaseTraceRows r order = some rows ∧ rows ≤ P.phaseCharge r (order.map P.edge) := by
  let placed := order.take r
  obtain ⟨m, built, _, verified, good⟩ := P.trapezoidateIndexed_prefix_correct simple perm r
  have initial (empty : placed.reverse = []) : m = IndexedMap.empty P := by
    have noEdges : order.take r = [] := List.reverse_eq_nil_iff.mp empty
    rw [noEdges] at built
    exact (Option.some.inj built).symm
  have valid : m.map.CorrectPrefix (placed.reverse.map P.edge) := by simpa [placed, List.map_reverse] using good
  obtain ⟨result, cache, _, _, _, accesses⟩ := IndexedMap.cachePhase_correct verified simple valid initial
  change P.trapezoidateIndexed placed = some m at built
  refine ⟨result.rows, by simp [phaseTraceRows, ← show placed = order.take r from rfl, built, cache, Option.bind], ?_⟩
  let embedding : P.Index ↪ Segment K := ⟨P.edge, P.edge_injective⟩
  let chosen : Finset P.Index := placed.toFinset
  have allEdges : Finset.univ.map embedding = P.edges.toFinset := by
    ext s
    simp [embedding, edges, List.mem_ofFn]
  have chosenEdges : chosen.map embedding = (placed.reverse.map P.edge).toFinset := by
    ext s
    simp [chosen, embedding, List.mem_map]
  have absent (i : P.Index) : i ∈ (Finset.univ : Finset P.Index) \ chosen ↔ i ∉ placed.reverse := by
    simp [chosen]
  let charge (s : Segment K) :=
    (deletionCrossings (insert s (placed.reverse.map P.edge).toFinset) s).card + 1
  have compare : (∑ i : P.Index, (if i ∈ placed.reverse then 0 else charge (P.edge i))) =
      ∑ i ∈ Finset.univ \ chosen, charge (P.edge i) := by
    have filtered : (Finset.univ : Finset P.Index).filter (fun i => i ∉ placed.reverse) = Finset.univ \ chosen := by
      ext i
      simp [absent]
    rw [← filtered, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : i ∈ placed.reverse <;> simp [same]
  have equivalent : (∑ i ∈ Finset.univ \ chosen, charge (P.edge i)) = P.phaseCharge r (order.map P.edge) := by
    change (∑ i ∈ Finset.univ \ chosen, charge (embedding i)) = _
    rw [← Finset.sum_map, Finset.map_sdiff, allEdges, chosenEdges]
    simp [phaseCharge, charge, placed, List.map_take, List.map_reverse]
  change result.rows ≤ _
  exact accesses.trans_eq (compare.trans equivalent)

/-- The measured cache construction succeeds for every order. At a fixed
rank of a uniform edge order it uses at most `5 * (n-r)` trace rows on
average, including the initial row of each missing edge. -/
theorem sum_uniform_phaseTraceRows_le (simple : P.Simple) {r : Nat}
    (fits : r ≤ P.vertices.size) :
    let orders := (List.finRange P.vertices.size).permutations
    (∀ order ∈ orders, (P.phaseTraceRows r order).isSome) ∧
      (orders.map (fun o => (P.phaseTraceRows r o).getD 0)).sum ≤
        (5 * (P.vertices.size - r)) * P.vertices.size.factorial := by
  let orders := (List.finRange P.vertices.size).permutations
  let input := P.edges.toFinset
  have ordered (order : List P.Index) (mem : order ∈ orders) : (order.map P.edge).Perm P.edges := by
    simpa only [edges, List.ofFn_eq_map] using (List.mem_permutations.mp mem).map P.edge
  have inputPerm : P.edges.Perm input.toList := by
    apply (List.perm_ext_iff_of_nodup P.edges_nodup input.nodup_toList).mpr
    intro s
    simp [input]
  have card : input.card = P.vertices.size := by
    change P.edges.toFinset.card = _
    rw [List.toFinset_card_of_nodup P.edges_nodup]
    simp [edges]
  have distribution : (orders.map (List.map P.edge)).Perm input.toList.permutations := by
    simpa only [orders, List.map_permutations, ← List.ofFn_eq_map, edges] using inputPerm.permutations
  have rowBound := sum_uniform_phase_row_charge_le input ((P.noncrossing_edges simple).mono
    (fun _ hs => inputPerm.mem_iff.mpr hs)) (show r ≤ input.card by rwa [card])
  have comparison : (orders.map (fun o => (P.phaseTraceRows r o).getD 0)).sum ≤
      (orders.map (fun o => P.phaseCharge r (o.map P.edge))).sum := by
    apply List.sum_le_sum
    intro o mem
    obtain ⟨rows, ran, bound⟩ := P.phaseTraceRows_le simple r o (ordered o mem)
    simpa [ran] using bound
  refine ⟨?_, comparison.trans ?_⟩
  · intro o mem
    obtain ⟨rows, ran, _⟩ := P.phaseTraceRows_le simple r o (ordered o mem)
    simp [ran]
  · have same := (distribution.map (P.phaseCharge r)).sum_eq
    rw [List.map_map, Function.comp_def] at same
    rw [same, ← card]
    exact rowBound

end Seidel.Polygon
