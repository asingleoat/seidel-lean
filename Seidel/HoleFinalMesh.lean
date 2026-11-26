import Chazelle.Jordan.Winding
import Seidel.DivisionFree.Radix

namespace Seidel.HoleFinal.MeshCheck
open Chazelle Chazelle.Jordan
open Chazelle.Polygon (Triangle)
abbrev Edge := Nat × Nat

noncomputable def ringWinding (P : Chazelle.Polygon) (q : Chazelle.Point) : ℝ :=
  Chazelle.Mountain.orient P * (windSum P q : ℝ)

noncomputable def edgeSum (P : Chazelle.Polygon) (es : List Edge) (q : Chazelle.Point) : ℤ :=
  (es.map fun (a,b) => windInd q (P.vtx a) (P.vtx b)).sum

def triEdges (t : Triangle) : List Edge :=
  [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]

-- Partition by the undirected key so an edge and its reverse always
-- reach the same bucket. The native word bounds the depth of the radix pass.
private def edgeBit (wordWidth : Nat) (e : Edge) (i : Nat) : Bool :=
  let (key, bit) := if i < wordWidth then (min e.1 e.2, i) else (max e.1 e.2, i - wordWidth)
  (key.toUInt64 >>> bit.toUInt64) &&& 1 != 0

private def pairedBuckets (wordWidth : Nat) : Nat → List Edge → Bool
  | _, [] => true
  | _, [_] => false
  | _, [a,b] => a.swap == b && a.1 != a.2
  | 0, _ => false
  | width + 1, es =>
    let buckets := es.partition (fun e => edgeBit wordWidth e width)
    pairedBuckets wordWidth width buckets.1 && pairedBuckets wordWidth width buckets.2

private def incidenceEdges (boundary : List Edge) (ts : List Triangle) : List Edge :=
  ts.flatMap triEdges ++ boundary.map Prod.swap

private def wordWidth (es : List Edge) : Nat :=
  min 64 ((es.foldl (fun (bound : Nat) (edge : Edge) =>
    max bound (max edge.1 edge.2)) 0).log2 + 1)

/-- The triangle cycles and reversed boundary cycles cancel in opposite
pairs. A bounded radix traversal checks the incidences independently of hash
collisions, using at most two native words per edge key. -/
def incidence (boundary : List Edge) (ts : List Triangle) : Bool :=
  let es := incidenceEdges boundary ts
  let width := wordWidth es
  pairedBuckets width (2 * width) es

open private partition_nodup partition_perm from Seidel.DivisionFree.Radix

private theorem pairedBuckets_sound (wordWidth width : Nat) (es : List Edge)
    (accepted : pairedBuckets wordWidth width es = true) :
    es.Nodup ∧ ∀ e ∈ es, e.swap ∈ es := by
  induction width generalizing es with
  | zero =>
    rcases es with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp
    · simp [pairedBuckets] at accepted
    · simp only [pairedBuckets, Bool.and_eq_true_iff, beq_iff_eq, bne_iff_ne] at accepted
      obtain ⟨ab,different⟩ := accepted
      subst b
      have notSelf : a ≠ a.swap := fun same => different (congrArg Prod.fst same)
      exact ⟨by simp [notSelf], by simp⟩
    · simp [pairedBuckets] at accepted
  | succ width ih =>
    rcases es with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp
    · simp [pairedBuckets] at accepted
    · simp only [pairedBuckets, Bool.and_eq_true_iff, beq_iff_eq, bne_iff_ne] at accepted
      obtain ⟨ab,different⟩ := accepted
      subst b
      have notSelf : a ≠ a.swap := fun same => different (congrArg Prod.fst same)
      exact ⟨by simp [notSelf], by simp⟩
    · let xs := a :: b :: c :: rest
      let pred (e : Edge) := edgeBit wordWidth e width
      change (pairedBuckets wordWidth width (xs.partition pred).1 &&
        pairedBuckets wordWidth width (xs.partition pred).2) = true at accepted
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp accepted
      have first := ih _ left
      have second := ih _ right
      refine ⟨(partition_nodup pred xs).mp ⟨first.1, second.1⟩, fun e he => ?_⟩
      have part := partition_perm pred xs
      rcases List.mem_append.mp (part.mem_iff.mpr he) with h | h
      · exact part.mem_iff.mp (List.mem_append_left _ (first.2 e h))
      · exact part.mem_iff.mp (List.mem_append_right _ (second.2 e h))

private def pairClassifications (wordWidth : Nat) : Nat → List Edge → Nat
  | _, [] | _, [_] | _, [_,_] | 0, _ => 0
  | width + 1, es =>
    let buckets := es.partition (fun e => edgeBit wordWidth e width)
    es.length + pairClassifications wordWidth width buckets.1 +
      pairClassifications wordWidth width buckets.2

private theorem pairClassifications_le (wordWidth width : Nat) (es : List Edge) :
    pairClassifications wordWidth width es ≤ width * es.length := by
  induction width generalizing es with
  | zero =>
    rcases es with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [pairClassifications]
  | succ width ih =>
    have count (xs : List Edge) :
        xs.length + pairClassifications wordWidth width (xs.partition (edgeBit wordWidth · width)).1 +
          pairClassifications wordWidth width (xs.partition (edgeBit wordWidth · width)).2 ≤
          (width + 1) * xs.length := by
      let buckets := xs.partition (edgeBit wordWidth · width)
      have total : buckets.1.length + buckets.2.length = xs.length := by
        simpa only [List.length_append] using (partition_perm (edgeBit wordWidth · width) xs).length_eq
      calc
        _ ≤ xs.length + width * buckets.1.length + width * buckets.2.length :=
          Nat.add_le_add (Nat.add_le_add_left (ih buckets.1) _) (ih buckets.2)
        _ = _ := by rw [Nat.add_assoc, ← Nat.mul_add, total, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rcases es with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [pairClassifications]
    · simp [pairClassifications]
    · simp [pairClassifications]
    · exact count (a :: b :: c :: rest)

/-- At most 128 bit classifications per input edge occurrence. Bucket
initialization, leaf checks and the key-width scan take linear additional work. -/
theorem incidence_classifications_le (boundary : List Edge) (ts : List Triangle) :
    let es := incidenceEdges boundary ts
    pairClassifications (wordWidth es) (2 * wordWidth es) es ≤ 128 * es.length := by
  dsimp only
  apply (pairClassifications_le _ _ _).trans
  apply Nat.mul_le_mul_right
  have width : wordWidth (incidenceEdges boundary ts) ≤ 64 := min_le_left _ _
  omega

private theorem swap_sum (P : Chazelle.Polygon) (es : List Edge) (q : Chazelle.Point) :
    edgeSum P (es.map Prod.swap) q = -edgeSum P es q := by
  induction es with
  | nil => simp [edgeSum]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [edgeSum, List.map_cons, Prod.swap_prod_mk, List.sum_cons] at ih ⊢
    rw [ih, windInd_swap]; ring

private theorem append_sum (P : Chazelle.Polygon) (a b : List Edge) (q : Chazelle.Point) :
    edgeSum P (a++b) q = edgeSum P a q + edgeSum P b q := by
  simp [edgeSum]

private theorem incidence_opposite {es : List Edge} {ts : List Triangle}
    (h : incidence es ts = true) :
    let allEdges := ts.flatMap triEdges ++ es.map Prod.swap
    allEdges.Nodup ∧ ∀ e ∈ allEdges, e.swap ∈ allEdges :=
  pairedBuckets_sound _ _ _ h

theorem incidence_edge_pair {es : List Edge} {ts : List Triangle} (h : incidence es ts = true)
    {e : Edge} (hm : e ∈ ts.flatMap triEdges) : e ∈ es ∨ e.swap ∈ ts.flatMap triEdges := by
  have he := (incidence_opposite h).2 e (List.mem_append_left _ hm)
  rcases List.mem_append.mp he with h₁ | h₂
  · exact Or.inr h₁
  · obtain ⟨u, hu, eq⟩ := List.mem_map.mp h₂
    exact Or.inl (Prod.swap_injective eq ▸ hu)

theorem incidence_sound {es : List Edge} {ts : List Triangle} (h : incidence es ts = true)
    (P : Chazelle.Polygon) (q : Chazelle.Point) :
    edgeSum P (ts.flatMap triEdges) q = edgeSum P es q := by
  let allEdges := ts.flatMap triEdges ++ es.map Prod.swap
  obtain ⟨nd,opp⟩ := incidence_opposite h
  have perm : allEdges.Perm (allEdges.map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup nd (nd.map Prod.swap_injective)).mpr
    intro ⟨a,b⟩
    constructor
    · intro hab
      exact List.mem_map.mpr ⟨(b,a), opp (a,b) hab, rfl⟩
    · rintro hm
      obtain ⟨u, hu, eq⟩ := List.mem_map.mp hm
      exact eq ▸ opp u hu
  have sameSum : edgeSum P allEdges q = edgeSum P (allEdges.map Prod.swap) q := (perm.map _).sum_eq
  rw [swap_sum] at sameSum
  dsimp only [allEdges] at sameSum
  rw [append_sum, swap_sum] at sameSum
  omega

end Seidel.HoleFinal.MeshCheck
