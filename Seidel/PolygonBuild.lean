import Seidel.Polygon

namespace Seidel.Polygon

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (P : Polygon K)

private def seenAt (seen : Array Bool) (i : P.Index) : Bool := seen[i.val]?.getD false

private def markEdge (seen : Array Bool) (i : P.Index) : Array Bool :=
  (seen.setIfInBounds i.val true).setIfInBounds (P.next i).val true

private def insertion (seen : Array Bool) (i : P.Index) : Insertion K :=
  if (P.vertex i).y < (P.vertex (P.next i)).y then
    ⟨P.edge i, !P.seenAt seen (P.next i), !P.seenAt seen i⟩
  else
    ⟨P.edge i, !P.seenAt seen i, !P.seenAt seen (P.next i)⟩

private def annotateFrom (seen : Array Bool) : List P.Index → List (Insertion K)
  | [] => []
  | i :: rest => P.insertion seen i :: annotateFrom (P.markEdge seen i) rest

/-- Compute the fresh endpoint flags using a Boolean array indexed by vertex
IDs. Each step reads and marks just the two endpoints of its edge. -/
def annotate (order : List P.Index) : List (Insertion K) :=
  P.annotateFrom (Array.replicate P.vertices.size false) order

omit [Field K] [IsStrictOrderedRing K] in
private theorem vertex_seen_at_next_step {seen : Array Bool} {old : List (Segment K)}
    (aligned : seen.size = P.vertices.size)
    (seenSpec : ∀ j : P.Index, P.seenAt seen j = true ↔ IsVertex old (P.vertex j))
    (i j : P.Index) :
    P.seenAt (P.markEdge seen i) j = true ↔ IsVertex (P.edge i :: old) (P.vertex j) := by
  have firstFits : i.val < seen.size := by rw [aligned]; exact i.isLt
  have secondFits : (P.next i).val < seen.size := by rw [aligned]; exact (P.next i).isLt
  have endpoints := P.edge_endpoints i (P.vertex j)
  have after : IsVertex (P.edge i :: old) (P.vertex j) ↔ j = i ∨ j = P.next i ∨ IsVertex old (P.vertex j) := by
    rw [isVertex_cons, ← or_assoc, endpoints, or_assoc]
    constructor
    · rintro (a | b | previous)
      · exact Or.inl (P.heights (congrArg Point.y a))
      · exact Or.inr (Or.inl (P.heights (congrArg Point.y b)))
      · exact Or.inr (Or.inr previous)
    · rintro (rfl | rfl | previous)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr previous)
  rw [after, ← seenSpec j]
  unfold seenAt markEdge
  simp only [Array.getElem?_setIfInBounds, Array.size_setIfInBounds, firstFits, secondFits, ↓reduceIte]
  by_cases first : j.val = i.val
  · have eq := Fin.ext first
    subst j
    simp
  · by_cases second : j.val = (P.next i).val
    · have eq := Fin.ext second
      subst j
      simp
    · have firstNe : j ≠ i := fun eq => first (congrArg Fin.val eq)
      have secondNe : j ≠ P.next i := fun eq => second (congrArg Fin.val eq)
      simp [Ne.symm first, Ne.symm second, firstNe, secondNe]

omit [Field K] [IsStrictOrderedRing K] in
private theorem annotateFrom_spec (seen : Array Bool) (old : List (Segment K))
    (aligned : seen.size = P.vertices.size)
    (seenSpec : ∀ j : P.Index, P.seenAt seen j = true ↔ IsVertex old (P.vertex j))
    (order : List P.Index) : (P.annotateFrom seen order).map (·.edge) = order.map P.edge ∧
      Insertion.CorrectFlags old (P.annotateFrom seen order) := by
  induction order generalizing seen old with
  | nil => exact ⟨rfl, trivial⟩
  | cons i rest ih =>
    have fresh (j : P.Index) : (!P.seenAt seen j) = true ↔ ¬ IsVertex old (P.vertex j) := by
      rw [← seenSpec j]
      cases P.seenAt seen j <;> simp
    have marked : (P.markEdge seen i).size = P.vertices.size := by simp [markEdge, aligned]
    obtain ⟨mapTail, flags⟩ := ih (P.markEdge seen i) (P.edge i :: old) marked
      (vertex_seen_at_next_step P aligned seenSpec i)
    have projected : (P.insertion seen i).edge = P.edge i := by unfold insertion; split <;> rfl
    refine ⟨by simp only [annotateFrom, List.map_cons, projected, mapTail], ?_⟩
    change Insertion.CorrectFlags old (P.insertion seen i :: P.annotateFrom (P.markEdge seen i) rest)
    unfold Insertion.CorrectFlags
    rw [projected]
    by_cases h : (P.vertex i).y < (P.vertex (P.next i)).y
    · have ends : (P.edge i).lower = P.vertex i ∧ (P.edge i).upper = P.vertex (P.next i) :=
        by simp [edge, Segment.between, h]
      exact ⟨by simpa [insertion, h, ends.2] using fresh (P.next i),
        by simpa [insertion, h, ends.1] using fresh i, flags⟩
    · have ends : (P.edge i).lower = P.vertex (P.next i) ∧ (P.edge i).upper = P.vertex i :=
        by simp [edge, Segment.between, h]
      exact ⟨by simpa [insertion, h, ends.2] using fresh i,
        by simpa [insertion, h, ends.1] using fresh (P.next i), flags⟩

omit [Field K] [IsStrictOrderedRing K] in
private theorem annotateFrom_take (seen : Array Bool) (order : List P.Index) (count : Nat) :
    (P.annotateFrom seen order).take count = P.annotateFrom seen (order.take count) := by
  induction order generalizing seen count with
  | nil => simp [annotateFrom]
  | cons i rest ih => cases count <;> simp [annotateFrom, ih]

omit [Field K] [IsStrictOrderedRing K] in
theorem annotate_spec (order : List P.Index) : (P.annotate order).map (·.edge) = order.map P.edge ∧
    Insertion.CorrectFlags [] (P.annotate order) := by
  apply P.annotateFrom_spec _ [] (by simp)
  intro j
  simp [seenAt, j.isLt, IsVertex]

omit [Field K] [IsStrictOrderedRing K] in
theorem annotate_take (order : List P.Index) (count : Nat) :
    (P.annotate order).take count = P.annotate (order.take count) := P.annotateFrom_take _ order count

/-- Trapezoidate a polygon in the given order of edge IDs. -/
def trapezoidate (order : List P.Index) : Option (LinkedMap K) := (LinkedMap.empty : LinkedMap K).insertAll (P.annotate order)

/-- Every prefix of an executable polygon edge order builds its correct map.
The flags used in this execution are computed by `Polygon.annotate`. -/
theorem trapezoidate_prefix_correct (simple : P.Simple) {order : List P.Index}
    (perm : (order.map P.edge).Perm P.edges) (count : Nat) :
    ∃ m, P.trapezoidate (order.take count) = some m ∧ m.CorrectPrefix (((order.take count).map P.edge).reverse) := by
  obtain ⟨segments, flags⟩ := P.annotate_spec order
  have subset (s : Segment K) (hs : s ∈ (order.map P.edge).reverse) : s ∈ P.edges :=
    perm.mem_iff.mp (List.mem_reverse.mp hs)
  have ds : (order.map P.edge).reverse.Nodup := by simpa using perm.nodup_iff.mpr P.edges_nodup
  have nc := (P.noncrossing_edges simple).mono subset
  have hs := P.distinct_edge_heights.mono subset
  obtain ⟨m, run, valid⟩ := LinkedMap.insertAll_prefix_correct (LinkedMap.empty_endpointStage (K := K)) flags
    (by simpa [segments] using ds) (by simpa [segments] using nc) (by simpa [segments] using hs) count
  have ann := P.annotate_take order count
  exact ⟨m, by simpa [trapezoidate, ann] using run, by simpa [ann, (P.annotate_spec (order.take count)).1] using valid⟩

end Seidel.Polygon
