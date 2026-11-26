import Seidel.OrientationBridge
import Seidel.TrapTable
import Chazelle.Final.Transfer

namespace Seidel.Barish

open Chazelle.Mountain Chazelle.Final

private def lowerVertex {K : Type} [LinearOrder K] (P : Polygon K) (i j : P.Index) : P.Index :=
  if (P.vertex j).y < (P.vertex i).y then j else i

/-- A linear scan of the original polygon heights. -/
def lowestVertex {K : Type} [LinearOrder K] (P : Polygon K) : P.Index :=
  (List.finRange P.vertices.size).foldl (lowerVertex P) ⟨0, Nat.zero_lt_of_lt P.atLeastThree⟩

private theorem lowest_le {K : Type} [Field K] [LinearOrder K] (P : Polygon K) (j : P.Index) :
    (P.vertex (lowestVertex P)).y ≤ (P.vertex j).y := by
  have aux (xs : List P.Index) (start : P.Index) :
      (P.vertex (xs.foldl (lowerVertex P) start)).y ≤ (P.vertex start).y ∧
        ∀ k ∈ xs, (P.vertex (xs.foldl (lowerVertex P) start)).y ≤ (P.vertex k).y := by
    induction xs generalizing start with
    | nil => exact ⟨le_rfl, by simp⟩
    | cons a xs ih =>
      obtain ⟨base, others⟩ := ih (lowerVertex P start a)
      have both : (P.vertex (lowerVertex P start a)).y ≤ (P.vertex start).y ∧
          (P.vertex (lowerVertex P start a)).y ≤ (P.vertex a).y := by
        unfold lowerVertex
        split <;> grind
      exact ⟨base.trans both.1, fun k hk => (List.mem_cons.mp hk).elim
        (fun eq => eq ▸ base.trans both.2) (others k)⟩
  exact (aux _ _).2 j (List.mem_finRange _)

def previousVertex {K : Type} [LinearOrder K] (P : Polygon K) (i : P.Index) : P.Index :=
  ⟨(i.val + P.vertices.size - 1) % P.vertices.size, Nat.mod_lt _ (Nat.zero_lt_of_lt P.atLeastThree)⟩

/-- Read one corner determinant after the minimum scan. -/
def orientationSign {K : Type} [Ring K] [LinearOrder K] (P : Polygon K) : K :=
  let k := lowestVertex P
  let a := P.vertex (previousVertex P k)
  let b := P.vertex k
  let c := P.vertex (P.next k)
  if 0 < (b.x-a.x)*(c.y-a.y) - (c.x-a.x)*(b.y-a.y) then 1 else -1

theorem orientationSign_eq (P : Polygon ℝ) (hP : P.Simple) :
    orientationSign P = orient (polygon P) := by
  let k := lowestVertex P
  apply Eq.symm
  apply Chazelle.Final.orient_eq_of_ylexMin (simple P hP) (k := k.val) (by simp)
  · intro i hi
    let j : P.Index := ⟨i, by simpa using hi⟩
    change ylexLE ((polygon P).vtx k.val) ((polygon P).vtx j.val)
    rw [vtx,vtx]
    rcases (lowest_le P j).lt_or_eq with lt | eq
    · exact Or.inl lt
    · have same : k = j := P.heights eq
      rw [same]
      exact Or.inr ⟨rfl, le_rfl⟩
  · rw [vtx_next,vtx]
    have prev : (k.val + (polygon P).n - 1) % (polygon P).n = (previousVertex P k).val := by
      simp [previousVertex]
    rw [prev,vtx]
    rfl

/-- A constant number of metadata reads and comparisons per sink. -/
def fastRecord? {K : Type} [Ring K] [LinearOrder K] {P : Polygon K} (σ : K)
    (m : P.IndexedMap) (id : CellId) : Option TrapRec := do
  let _ ← m.map.history.cell? id
  let tags ← m.indices[id]?
  let i ← tags.left
  if σ * directedHeight P i < 0 then tagsRecord? tags else none

def fastTrapTable {K : Type} [Ring K] [LinearOrder K] {P : Polygon K} (m : P.IndexedMap) : TrapTable :=
  let σ := orientationSign P
  (List.range m.map.history.nodes.size).filterMap (fastRecord? σ m)

theorem fastTrapTable_length_le {K : Type} [Field K] [LinearOrder K] {P : Polygon K} (m : P.IndexedMap) :
    (fastTrapTable m).length ≤ m.map.history.nodes.size := by
  simpa only [fastTrapTable, List.length_range] using
    List.length_filterMap_le (fastRecord? (orientationSign P) m) (List.range m.map.history.nodes.size)

theorem fastRecord_eq {P : Polygon ℝ} (hP : P.Simple) (m : P.IndexedMap)
    (verified : m.Verified) (realizes : m.map.history.Realizes P.edges)
    (bounds : ∀ {id c}, m.map.history.cell? id = some c → c.BoundsFrom P.edges (IsVertex P.edges))
    (id : CellId) : fastRecord? (orientationSign P) m id = readRecord? m id := by
  cases live : m.map.history.cell? id with
  | none => simp [fastRecord?,readRecord?,live]
  | some c =>
    obtain ⟨tags,stored,geometry⟩ := verified.2 live
    subst c
    cases hl : tags.left with
    | none => simp [fastRecord?,readRecord?,live,stored,hl,tagsRecord?]
    | some i =>
      cases hr : tags.right <;> cases hb : tags.bottom <;> cases ht : tags.top
      all_goals try
        simp [fastRecord?,readRecord?,live,stored,hl,hr,hb,ht,tagsRecord?]
      rename_i j b t
      have eq := selected_iff_orient hP realizes live (bounds live) i j
        (b := P.vertex b) (t := P.vertex t)
        (by simp [Polygon.CellIndices.geometry,hb]) (by simp [Polygon.CellIndices.geometry,ht])
        (by simp [Polygon.CellIndices.geometry,hl]) (by simp [Polygon.CellIndices.geometry,hr])
      rw [orientationSign_eq P hP]
      by_cases s : P.sampleIsInside tags.geometry = true
      · simp [s,eq.mp s]
      · simpa [s] using (le_of_not_gt (fun h => s (eq.mpr h)))

theorem fastTrapTable_valid {P : Polygon ℝ} (hP : P.Simple) (m : P.IndexedMap)
    (verified : m.Verified) (realizes : m.map.history.Realizes P.edges)
    (bounds : ∀ {id c}, m.map.history.cell? id = some c → c.BoundsFrom P.edges (IsVertex P.edges))
    (unique : ∀ q i j, m.map.history.Contains i q → m.map.history.Contains j q → i = j) :
    IsTrapTable (polygon P) (fastTrapTable m) := by
  have agree : fastRecord? (orientationSign P) m = readRecord? m :=
    funext (fastRecord_eq hP m verified realizes bounds)
  simpa only [fastTrapTable, agree, readTrapTable] using readTrapTable_valid hP m verified realizes bounds unique

/-- Read the table from a completed Seidel polygon map in any insertion order. -/
theorem fastTrapTable_valid_of_perm {P : Polygon ℝ} (hP : P.Simple) {m : P.IndexedMap}
    {edges : List (Segment ℝ)} (correct : m.map.CorrectPrefix edges)
    (verified : m.Verified) (perm : edges.Perm P.edges) :
    IsTrapTable (polygon P) (fastTrapTable m) :=
  fastTrapTable_valid hP m verified
    (correct.realizes_map.congr (onMapBoundary_congr fun _ => perm.mem_iff))
    (polygonBounds_of_perm correct perm) (TrapezoidMap.Locates.unique correct.locates)

end Seidel.Barish
