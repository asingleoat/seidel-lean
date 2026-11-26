import Seidel.CellGeometry
import Seidel.History
import Seidel.Walls
import Mathlib.Algebra.Order.Field.Basic

namespace Seidel
namespace TrapezoidMap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Conditions under which a live-cell representation realizes the clipped-wall
decomposition of the edge set. These are geometric, with no history-path premise. -/
structure RealizesBoundary (m : TrapezoidMap K) (boundary : Point K → Prop) : Prop where
  covers : ∀ q, ¬boundary q → ∃ id, m.Contains id q
  interiorOff : ∀ {id cell}, m.cell? id = some cell →
    ∀ {q}, cell.Interior q → ¬boundary q
  facetOn : ∀ {id cell}, m.cell? id = some cell →
    ∀ {q}, cell.OnFacet q → boundary q
  nonempty : ∀ {id cell}, m.cell? id = some cell → ∃ q, cell.Interior q

/-- The geometric invariant between insertions, when there are no temporary
endpoint walls. -/
abbrev Realizes (m : TrapezoidMap K) (edges : List (Segment K)) : Prop :=
  m.RealizesBoundary (OnMapBoundary edges)

omit [IsStrictOrderedRing K] in
theorem RealizesBoundary.congr {m : TrapezoidMap K} {a b : Point K → Prop}
    (valid : m.RealizesBoundary a) (same : ∀ q, a q ↔ b q) : m.RealizesBoundary b where
  covers q off := valid.covers q (fun h => off ((same q).mp h))
  interiorOff hc q h off := valid.interiorOff hc h ((same q).mpr off)
  facetOn hc q h := (same q).mp (valid.facetOn hc h)
  nonempty := valid.nonempty

/-- A partition by open cells realizes its stated boundary once it covers
the complement and every nonempty interior avoids that boundary. -/
theorem realizesBoundary_of_partition {m : TrapezoidMap K} {boundary : Point K → Prop}
    (covers : ∀ q, ¬ boundary q → ∃ i, m.Contains i q)
    (off : ∀ {id c}, m.cell? id = some c → ∀ {q}, c.Interior q → ¬ boundary q)
    (nonempty : ∀ {id c}, m.cell? id = some c → ∃ q, c.Interior q)
    (unique : ∀ q i j, m.Contains i q → m.Contains j q → i = j) : m.RealizesBoundary boundary where
  covers := covers
  interiorOff := off
  nonempty := nonempty
  facetOn hc q facet := by
    by_contra outside
    obtain ⟨j, d, hd, hq⟩ := covers q outside
    obtain ⟨p, hp⟩ := nonempty hc
    obtain ⟨weak, notInterior⟩ := (Trapezoid.onFacet_iff _ _).mp facet
    let v : Point K := ⟨p.x - q.x, p.y - q.y⟩
    obtain ⟨radius, hr, insideD⟩ := d.interior_stays_along q v hq
    obtain ⟨ε, he, hε⟩ := exists_between (lt_min hr (show (0 : K) < 1 by simp))
    have small := lt_min_iff.mp hε
    have move : p.blend q (1 - ε) = q.advance v ε := by
      simp only [Point.blend, Point.advance, v, Point.mk.injEq]
      constructor <;> ring
    have insideC := (Trapezoid.interior_blend_to_weak _ hp weak (sub_nonneg.mpr small.2.le)
      (sub_lt_self _ he))
    rw [move] at insideC
    have ids := unique _ _ j ⟨_, hc, insideC⟩ ⟨d, hd, insideD ε he small.1⟩
    rw [ids, hd] at hc
    have same := Option.some.inj hc
    exact notInterior (same ▸ hq)

/-- A short ray in the complement enters a single fixed live cell for
all sufficiently small positive steps. -/
theorem RealizesBoundary.exists_cell_on_ray {m : TrapezoidMap K} {boundary : Point K → Prop}
    (valid : m.RealizesBoundary boundary) (q d : Point K) {radius : K} (hr : 0 < radius)
    (off : ∀ ε, 0 < ε → ε < radius → ¬ boundary (q.advance d ε)) :
    ∃ id c δ, m.cell? id = some c ∧ 0 < δ ∧
      ∀ ε, 0 < ε → ε < δ → c.Interior (q.advance d ε) := by
  have stable (nodes : List (Node K)) :
      ∃ δ : K, 0 < δ ∧ ∀ c, Node.sink c ∈ nodes → ∀ ε τ : K,
        0 < ε → ε < δ → 0 < τ → τ < δ →
        (c.Interior (q.advance d ε) ↔ c.Interior (q.advance d τ)) := by
    induction nodes with
    | nil => exact ⟨1, zero_lt_one, fun _ h => (List.not_mem_nil h).elim⟩
    | cons head tail ih =>
      obtain ⟨t, ht, rest⟩ := ih
      cases head with
      | sink c =>
        obtain ⟨r, hr, one⟩ := c.interior_stable_along q d
        refine ⟨min r t, lt_min hr ht, fun cell hc ε τ he her hτ hτr => ?_⟩
        rcases List.mem_cons.mp hc with hc | hc
        · cases hc
          exact one ε τ he (lt_min_iff.mp her).1 hτ (lt_min_iff.mp hτr).1
        · exact rest cell hc ε τ he (lt_min_iff.mp her).2 hτ (lt_min_iff.mp hτr).2
      | y => exact ⟨t, ht, fun cell hc => rest cell (by simpa using hc)⟩
      | x => exact ⟨t, ht, fun cell hc => rest cell (by simpa using hc)⟩
  obtain ⟨δ, hδ, hs⟩ := stable m.nodes.toList
  obtain ⟨τ, hτ, small⟩ := exists_between (lt_min hr hδ)
  obtain ⟨id, c, hc, inside⟩ := valid.covers _ (off τ hτ (lt_min_iff.mp small).1)
  have hnode : m.nodes[id]? = some (.sink c) := by
    simp only [cell?] at hc
    split at hc <;> simp_all
  have hmem := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hnode)
  exact ⟨id, c, δ, hc, hδ, fun ε he her =>
    (hs c hmem τ ε hτ (lt_min_iff.mp small).2 he her).mp inside⟩

omit [Field K] [IsStrictOrderedRing K] in
theorem empty_cell_cases {id : CellId} {c : Trapezoid K}
    (h : (empty : TrapezoidMap K).cell? id = some c) : id = 0 ∧ c = {} := by
  cases id with
  | zero =>
    have he : some ({} : Trapezoid K) = some c := h
    exact ⟨rfl, (Option.some.inj he).symm⟩
  | succ n =>
    have out : (empty : TrapezoidMap K).nodes.size ≤ n + 1 := by simp [empty]
    simp [cell?, Array.getElem?_eq_none out] at h

theorem empty_realizes : (empty : TrapezoidMap K).Realizes [] := by
  constructor
  · intro q _
    exact ⟨0, {}, rfl, trivial, trivial, trivial, trivial⟩
  · intro _ _ _ q _
    simp [OnMapBoundary]
  · intro id c hc q hf
    have he := (empty_cell_cases hc).2
    subst c
    simp [Trapezoid.onFacet_iff, Trapezoid.Interior, Trapezoid.OpenSlice] at hf
  · intro id c hc
    have he := (empty_cell_cases hc).2
    subst c
    exact ⟨⟨0, 0⟩, trivial, trivial, trivial, trivial⟩

private theorem interior_subset_of_common_point {edges other : List (Segment K)}
    {m n : TrapezoidMap K} (same : ∀ s, s ∈ edges ↔ s ∈ other)
    (hm : m.Realizes edges) (hn : n.Realizes other) {i j : CellId} {c d : Trapezoid K}
    (hc : m.cell? i = some c) (hd : n.cell? j = some d) {p : Point K}
    (hpc : c.Interior p) (hpd : d.Interior p) {q : Point K} (hqc : c.Interior q) :
    d.Interior q := by
  by_contra hqd
  obtain ⟨u, hu, hu', hfacet⟩ := d.exists_facet_on_exit hpd hqd
  exact hm.interiorOff hc (c.interior_blend hpc hqc hu.le hu')
    ((onMapBoundary_congr same _).mpr (hn.facetOn hd hfacet))

/-- Any two valid geometric realizations of the same edge set have the same
open cells. Their history node IDs need not agree. -/
theorem same_open_cells {edges other : List (Segment K)} {m n : TrapezoidMap K}
    (same : ∀ s, s ∈ edges ↔ s ∈ other) (hm : m.Realizes edges) (hn : n.Realizes other)
    {id : CellId} {cell : Trapezoid K} (hcell : m.cell? id = some cell) :
    ∃ j d, n.cell? j = some d ∧ ∀ q, cell.Interior q ↔ d.Interior q := by
  obtain ⟨p, hp⟩ := hm.nonempty hcell
  obtain ⟨j, d, hd, hpd⟩ := hn.covers p (fun h =>
    hm.interiorOff hcell hp ((onMapBoundary_congr same p).mpr h))
  exact ⟨j, d, hd, fun _ =>
    ⟨interior_subset_of_common_point same hm hn hcell hd hp hpd,
      interior_subset_of_common_point (fun s => (same s).symm) hn hm hd hcell hpd hp⟩⟩

end TrapezoidMap
end Seidel
