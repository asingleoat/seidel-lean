import Seidel.RecordBridge
import Seidel.IndexedMap

namespace Seidel.Barish

open Chazelle.Mountain Chazelle.Final

/-- Read the original polygon IDs of a bounded trapezoid in the table's field order. -/
def tagsRecord? {K : Type} [LinearOrder K] {P : Polygon K} (tags : P.CellIndices) : Option TrapRec := do
  let i ← tags.left
  let j ← tags.right
  let t ← tags.top
  let b ← tags.bottom
  return ⟨i.val,j.val,t.val,b.val⟩

/-- The reference reader classifies each live cell once. -/
def readRecord? {K : Type} [Field K] [LinearOrder K] {P : Polygon K}
    (m : P.IndexedMap) (id : CellId) : Option TrapRec := do
  let c ← m.map.history.cell? id
  if P.sampleIsInside c then
    let tags ← m.indices[id]?
    tagsRecord? tags
  else none

def readTrapTable {K : Type} [Field K] [LinearOrder K] {P : Polygon K}
    (m : P.IndexedMap) : TrapTable :=
  (List.range m.map.history.nodes.size).filterMap (readRecord? m)

private theorem tagsRecord_spec {P : Polygon ℝ} {tags : P.CellIndices} {r : TrapRec} :
    tagsRecord? tags = some r ↔ ∃ i j b t : P.Index, tags.left = some i ∧ tags.right = some j ∧
        tags.bottom = some b ∧ tags.top = some t ∧ r = ⟨i.val,j.val,t.val,b.val⟩ := by
  cases hl : tags.left <;> cases hr : tags.right <;> cases hb : tags.bottom <;> cases ht : tags.top <;>
    simp [tagsRecord?,hl,hr,hb,ht,eq_comm]

private theorem read_spec {P : Polygon ℝ} (m : P.IndexedMap) (verified : m.Verified)
    {id : CellId} {rec : TrapRec} :
    readRecord? m id = some rec ↔ ∃ c, m.map.history.cell? id = some c ∧ P.sampleIsInside c = true ∧
      ∃ i j b t : P.Index, c.left = some (P.edge i) ∧ c.right = some (P.edge j) ∧
        c.bottom = some (P.vertex b) ∧ c.top = some (P.vertex t) ∧ rec = ⟨i.val,j.val,t.val,b.val⟩ := by
  cases live : m.map.history.cell? id with
  | none => simp [readRecord?,live]
  | some c =>
    obtain ⟨tags, stored, geom⟩ := verified.2 live
    subst c
    by_cases inside : P.sampleIsInside tags.geometry = true
    · have mapEq {A B : Type} {f : A → B} (inj : Function.Injective f) (o : Option A) (a : A) :
          o.map f = some (f a) ↔ o = some a := by
        cases o <;> simp [inj.eq_iff]
      have vertexInj : Function.Injective P.vertex := fun _ _ h => P.heights (congrArg Point.y h)
      have read : readRecord? m id = tagsRecord? tags := by simp [readRecord?, live, inside, stored]
      simp only [read, tagsRecord_spec, Option.some.injEq, exists_eq_left', inside, true_and]
      simp only [Polygon.CellIndices.geometry, mapEq P.edge_injective, mapEq vertexInj]
    · simp [readRecord?,live,inside]

private theorem recorded_of_selected {P : Polygon ℝ} (m : P.IndexedMap) (verified : m.Verified)
    (realizes : m.map.history.Realizes P.edges) (hP : P.Simple) {id c}
    (live : m.map.history.cell? id = some c) (bounds : c.BoundsFrom P.edges (IsVertex P.edges))
    (selected : P.sampleIsInside c = true) : ∃ rec, readRecord? m id = some rec := by
  obtain ⟨q,hq,inside⟩ := (P.sampleIsInside_spec hP realizes live bounds).mp selected
  obtain ⟨b,t,l,r,hb,ht,hl,hr⟩ := P.inside_bounded_cell realizes live bounds hq inside
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (bounds.side _ (Or.inl hl)).1
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (bounds.side _ (Or.inr hr)).1
  obtain ⟨bi,rfl⟩ := (P.isVertex_edges _).mp (bounds.wall b (Or.inl hb))
  obtain ⟨ti,rfl⟩ := (P.isVertex_edges _).mp (bounds.wall t (Or.inr ht))
  exact ⟨_,(read_spec m verified).mpr ⟨c,live,selected,i,j,bi,ti,hl,hr,hb,ht,rfl⟩⟩

/-- The executable table reader emits precisely one canonical record per Barish region. -/
theorem readTrapTable_valid {P : Polygon ℝ} (hP : P.Simple) (m : P.IndexedMap)
    (verified : m.Verified) (realizes : m.map.history.Realizes P.edges)
    (bounds : ∀ {id c}, m.map.history.cell? id = some c → c.BoundsFrom P.edges (IsVertex P.edges))
    (unique : ∀ q i j, m.map.history.Contains i q → m.map.history.Contains j q → i = j) :
    IsTrapTable (polygon P) (readTrapTable m) := by
  have geometry {id r} (read : readRecord? m id = some r) :
      ∃ c, m.map.history.cell? id = some c ∧
        ∃ D : TrapData (polygon P), D.region = cellSet c ∧ trapRecOf D = r := by
    obtain ⟨c,live,sel,i,j,b,t,hl,hr,hb,ht,rfl⟩ := (read_spec m verified).mp read
    obtain ⟨q,hq,hp⟩ := (P.sampleIsInside_spec hP realizes live (bounds live)).mp sel
    obtain ⟨D,eq⟩ := exists_trapData_of_cell P hP realizes live (bounds live) hq hp
    exact ⟨c,live,D,eq,trapRecOf_eq_indices P hP (bounds live) i j b t hb ht hl hr D eq⟩
  refine (isTrapTable_iff (simple P hP) _).mpr ⟨?_,?_⟩
  · apply List.Nodup.filterMap _ List.nodup_range
    intro i j r hi hj
    obtain ⟨a,ha,A,hA,idA⟩ := geometry hi
    obtain ⟨b,hb,B,hB,idB⟩ := geometry hj
    have eq := (trapRecOf_eq_iff (simple P hP) A B).mp (idA.trans idB.symm)
    obtain ⟨q,hq⟩ := realizes.nonempty ha
    have qA : point q ∈ cellSet a := hq
    have qB : point q ∈ cellSet b := (hA.symm.trans (eq.trans hB)) ▸ qA
    exact unique q i j ⟨a,ha,hq⟩ ⟨b,hb,qB⟩
  · intro r
    constructor
    · intro mem
      obtain ⟨id,_,hit⟩ := List.mem_filterMap.mp mem
      obtain ⟨_,_,D,_,eq⟩ := geometry hit
      exact ⟨D,eq⟩
    · rintro ⟨D,rfl⟩
      obtain ⟨id,c,live,selected,eq⟩ := (regions_iff_selected_cell P hP realizes bounds D.region).mp
        (D.region_mem_regions (simple P hP))
      obtain ⟨r,read⟩ := recorded_of_selected m verified realizes hP live (bounds live) selected
      obtain ⟨e,le,E,hE,eqE⟩ := geometry read
      have same := Option.some.inj (le.symm.trans live)
      subst e
      have value := trapRecOf_eq_of_region_eq (simple P hP) E D (hE.trans eq.symm)
      exact List.mem_filterMap.mpr ⟨id,List.mem_range.mpr (TrapezoidMap.cell_lt_size live),
        read.trans (congrArg some (eqE.symm.trans value))⟩

theorem polygonBounds_of_perm {P : Polygon ℝ} {m : P.IndexedMap} {edges : List (Segment ℝ)}
    (correct : m.map.CorrectPrefix edges) (perm : edges.Perm P.edges) :
    ∀ {id c}, m.map.history.cell? id = some c → c.BoundsFrom P.edges (IsVertex P.edges) := by
  intro id c live
  have bounds := correct.bounds live
  refine ⟨?_, ?_⟩
  · intro p wall
    have present : IsVertex edges p := by simpa using bounds.wall p wall
    simpa only [IsVertex, perm.mem_iff] using present
  · intro edge side
    obtain ⟨present, span⟩ := bounds.side edge side
    exact ⟨perm.mem_iff.mp present, span⟩

end Seidel.Barish
