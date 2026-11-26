import Seidel.Build
import Mathlib.Data.List.FinRange

namespace Seidel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Segment

omit [IsStrictOrderedRing K] in
/-- Orient two vertices from lower to higher for the horizontal sweep. -/
def between (a b : Point K) (different : a.y ≠ b.y) : Segment K :=
  if h : a.y < b.y then ⟨a, b, h⟩ else ⟨b, a, lt_of_le_of_ne (le_of_not_gt h) different.symm⟩

omit [Field K] [IsStrictOrderedRing K] in
theorem between_endpoints (a b : Point K) (different : a.y ≠ b.y) (p : Point K) :
    (p = (between a b different).lower ∨ p = (between a b different).upper) ↔ p = a ∨ p = b := by
  unfold between
  split <;> simp [or_comm]

end Segment

/-- A polygon in boundary order, with the sweep's distinct-height condition.
Simplicity is a separate geometric property. -/
structure Polygon (K : Type) [LT K] where
  vertices : Array (Point K)
  atLeastThree : 3 ≤ vertices.size
  heights : Function.Injective (fun i : Fin vertices.size => vertices[i].y)

namespace Polygon

variable (P : Polygon K)

abbrev Index := Fin P.vertices.size

def vertex (i : P.Index) : Point K := P.vertices[i]

/-- The next vertex in the cyclic order, with a constant number of index
operations. -/
def next (i : P.Index) : P.Index :=
  if within : i.val + 1 < P.vertices.size then ⟨i.val + 1, within⟩
  else ⟨0, Nat.zero_lt_of_lt P.atLeastThree⟩

omit [Field K] [IsStrictOrderedRing K] in
theorem next_ne (i : P.Index) : P.next i ≠ i := by
  intro equal
  have he := congrArg Fin.val equal
  have n := P.atLeastThree
  have within := i.isLt
  unfold next at he
  split at he <;> simp only at he <;> omega

omit [Field K] [IsStrictOrderedRing K] in
theorem next_injective : Function.Injective P.next := by
  intro i j equal
  apply Fin.ext
  have he := congrArg Fin.val equal
  have hi := i.isLt
  have hj := j.isLt
  unfold next at he
  split at he <;> split at he <;> simp only at he <;> omega

omit [Field K] [IsStrictOrderedRing K] in
theorem next_next_ne (i : P.Index) : P.next (P.next i) ≠ i := by
  intro equal
  have he := congrArg Fin.val equal
  have n := P.atLeastThree
  have within := i.isLt
  unfold next at he
  split at he <;> split at he <;> simp_all <;> omega

/-- The segment corresponding to an edge index, independently of the
orientation of boundary traversal. -/
def edge (i : P.Index) : Segment K :=
  Segment.between (P.vertex i) (P.vertex (P.next i)) (fun eq => P.next_ne i (P.heights eq).symm)

omit [Field K] [IsStrictOrderedRing K] in
theorem edge_endpoints (i : P.Index) (q : Point K) :
    (q = (P.edge i).lower ∨ q = (P.edge i).upper) ↔ q = P.vertex i ∨ q = P.vertex (P.next i) :=
  Segment.between_endpoints _ _ _ q

/-- The cyclically consecutive boundary edges are noncrossing. Distinct vertex
heights already exclude coincident vertices and horizontal edges. -/
def Simple : Prop := ∀ i j : P.Index, i ≠ j → (P.edge i).NonCrossing (P.edge j)

def edges : List (Segment K) := List.ofFn P.edge

omit [Field K] [IsStrictOrderedRing K] in
theorem edge_injective : Function.Injective P.edge := by
  intro i j equal
  have member (k : P.Index) (h : k = i ∨ k = P.next i) : k = j ∨ k = P.next j := by
    have onI := (P.edge_endpoints i (P.vertex k)).mpr (h.imp (congrArg P.vertex) (congrArg P.vertex))
    rw [equal] at onI
    exact ((P.edge_endpoints j (P.vertex k)).mp onI).imp
      (fun e => P.heights (congrArg Point.y e)) (fun e => P.heights (congrArg Point.y e))
  rcases member i (Or.inl rfl) with same | swapped
  · exact same
  · rcases member (P.next i) (Or.inr rfl) with other | other
    · exact (P.next_next_ne j (swapped ▸ other)).elim
    · exact (P.next_ne i (other.trans swapped.symm)).elim

omit [Field K] [IsStrictOrderedRing K] in
theorem edges_nodup : P.edges.Nodup := List.nodup_ofFn_ofInjective P.edge_injective

omit [IsStrictOrderedRing K] in
theorem noncrossing_edges (simple : P.Simple) : NonCrossingPrefix P.edges := by
  intro a ha b hb distinct
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
  exact simple i j (fun eq => distinct (congrArg P.edge eq))

omit [Field K] [IsStrictOrderedRing K] in
theorem isVertex_edges (q : Point K) : IsVertex P.edges q ↔ ∃ i : P.Index, q = P.vertex i := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    rcases (P.edge_endpoints i q).mp h with a | b
    · exact ⟨i, a⟩
    · exact ⟨P.next i, b⟩
  · rintro ⟨i, rfl⟩
    exact ⟨P.edge i, List.mem_ofFn.mpr ⟨i, rfl⟩, (P.edge_endpoints i _).mpr (Or.inl rfl)⟩

omit [Field K] [IsStrictOrderedRing K] in
theorem distinct_edge_heights : DistinctVertexHeights P.edges := by
  intro p q hp hq hY
  obtain ⟨i, rfl⟩ := (P.isVertex_edges p).mp hp
  obtain ⟨j, rfl⟩ := (P.isVertex_edges q).mp hq
  exact congrArg P.vertex (P.heights hY)

/-- Every order of a simple polygon's edges is accepted by the verified
trapezoidal map builder, including orders with disconnected prefixes. -/
theorem trapezoidation_in_every_order (simple : P.Simple) {order : List (Segment K)} (perm : order.Perm P.edges) :
    ∃ schedule : List (Insertion K), schedule.map (·.edge) = order ∧
      ∀ count, ∃ n, (LinkedMap.empty : LinkedMap K).insertAll (schedule.take count) = some n ∧
        n.CorrectPrefix ((order.take count).reverse) := by
  have subset (s : Segment K) (hs : s ∈ order) : s ∈ P.edges := perm.mem_iff.mp hs
  exact LinkedMap.all_orders_correct order (perm.nodup_iff.mpr P.edges_nodup)
    ((P.noncrossing_edges simple).mono subset) (P.distinct_edge_heights.mono subset)

end Polygon
end Seidel
