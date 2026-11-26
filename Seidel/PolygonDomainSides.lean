import Seidel.PolygonDomain
import Chazelle.Visibility.Trapezoid
import Chazelle.Mountain.Orientation

namespace Seidel.PolygonDomain

open Set Filter Topology
open Chazelle.Jordan Chazelle.Mountain

def boundary (d : PolygonDomain) : Set Chazelle.Point :=
  d.outer.boundary ∪ {p | ∃ h ∈ d.holes, p ∈ h.boundary}

def openRegion (d : PolygonDomain) : Set Chazelle.Point :=
  interior d.outer.filled \ {p | ∃ h ∈ d.holes, p ∈ h.filled}

theorem isClosed_filled (d : PolygonDomain) : IsClosed d.filled := by
  apply (Chazelle.Jordan.isClosed_filled _).sdiff
  rw [show {p | ∃ h ∈ d.holes, p ∈ interior h.filled}
      = ⋃ h ∈ d.holes, interior h.filled from by ext p; simp]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior

theorem mem_openRegion_of_offBoundary {d : PolygonDomain} (ok : d.Valid)
    {p : Chazelle.Point} (off : p ∉ d.boundary) :
    p ∈ d.openRegion ↔ p ∈ d.filled := by
  have outsideOuter : p ∉ d.outer.boundary := fun h => off (Or.inl h)
  have outer : p ∈ interior d.outer.filled ↔ p ∈ d.outer.filled := by
    simp [interior_filled ok.1, outsideOuter]
  have hole (h : Chazelle.Polygon) (mem : h ∈ d.holes) :
      p ∈ interior h.filled ↔ p ∈ h.filled := by
    have outside : p ∉ h.boundary := fun hit => off (Or.inr ⟨h, mem, hit⟩)
    simp [interior_filled (ok.2.1 h mem).1, outside]
  constructor
  · rintro ⟨ho, absent⟩
    exact ⟨outer.mp ho, fun ⟨h, hm, hp⟩ => absent ⟨h, hm, (hole h hm).mp hp⟩⟩
  · rintro ⟨ho, absent⟩
    exact ⟨outer.mpr ho, fun ⟨h, hm, hp⟩ => absent ⟨h, hm, (hole h hm).mpr hp⟩⟩

/-- The filled status is constant on a connected region that avoids all rings. -/
theorem same_filled {d : PolygonDomain} (ok : d.Valid)
    {U : Set Chazelle.Point} (connected : IsPreconnected U) (off : ∀ q ∈ U, q ∉ d.boundary)
    {a b : Chazelle.Point} (ha : a ∈ U) (hb : b ∈ U) :
    a ∈ d.filled ↔ b ∈ d.filled := by
  have ring (p : Chazelle.Polygon) (simple : p.Simple) (included : p.boundary ⊆ d.boundary) :
      a ∈ p.filled ↔ b ∈ p.filled := by
    have avoid : ∀ q ∈ U, q ∉ p.boundary := fun q hq hit => off q hq (included hit)
    rw [mem_filled_iff simple (avoid a ha), mem_filled_iff simple (avoid b hb),
      parity_eq_of_isPreconnected p connected avoid ha hb]
  rw [← mem_openRegion_of_offBoundary ok (off a ha), ← mem_openRegion_of_offBoundary ok (off b hb)]
  have outer := ring d.outer ok.1 (fun _ h => Or.inl h)
  have hole (p : Chazelle.Polygon) (mem : p ∈ d.holes) :=
    ring p (ok.2.1 p mem).1 (fun _ h => Or.inr ⟨p, mem, h⟩)
  have outerOpen : a ∈ interior d.outer.filled ↔ b ∈ interior d.outer.filled := by
    rw [interior_filled ok.1]
    have avoidA : a ∉ d.outer.boundary := fun h => off a ha (Or.inl h)
    have avoidB : b ∉ d.outer.boundary := fun h => off b hb (Or.inl h)
    simpa [avoidA, avoidB] using outer
  exact ⟨fun ⟨h, away⟩ => ⟨outerOpen.mp h, fun ⟨p, hp, hb⟩ => away ⟨p, hp, (hole p hp).mpr hb⟩⟩,
    fun ⟨h, away⟩ => ⟨outerOpen.mpr h, fun ⟨p, hp, ha⟩ => away ⟨p, hp, (hole p hp).mp ha⟩⟩⟩

private theorem near_all {A : Type} {X : Type} {f : Filter X} (xs : List A)
    (test : A → X → Prop) (cert : ∀ a ∈ xs, ∀ᶠ x in f, test a x) :
    ∀ᶠ x in f, ∀ a ∈ xs, test a x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    filter_upwards [cert a List.mem_cons_self, ih fun a h => cert a (List.mem_cons_of_mem _ h)]
      with x yes others p h
    rcases List.mem_cons.mp h with rfl | mem
    · exact yes
    · exact others p mem

private theorem on_edge {p : Chazelle.Polygon} {i : ℕ} (hi : i < p.n)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Chazelle.Geometry.lerp (p.vtx i) (p.vtx ((i + 1) % p.n)) t ∈ p.boundary :=
  ⟨i, hi, Chazelle.Geometry.mem_segment_iff_lerp.mpr ⟨t, ht.1.le, ht.2.le, rfl⟩⟩

/-- A sufficiently short step toward the interior of the exterior ring is
inside the domain. The opposite step is exterior. -/
theorem sides_outer {d : PolygonDomain} (ok : d.Valid) {i : ℕ} (hi : i < d.outer.n)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      offset (d.outer.vtx i) (d.outer.vtx ((i + 1) % d.outer.n)) t
        (orient d.outer * δ) ∈ d.filled ∧
      offset (d.outer.vtx i) (d.outer.vtx ((i + 1) % d.outer.n)) t
        (-(orient d.outer * δ)) ∉ d.filled := by
  have base := on_edge hi ht
  have clear (h : Chazelle.Polygon) (mem : h ∈ d.holes) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        offset (d.outer.vtx i) (d.outer.vtx ((i + 1) % d.outer.n)) t
          (orient d.outer * δ) ∉ h.filled := by
    apply eventually_offset_mem (orient d.outer) (Chazelle.Jordan.isClosed_filled h).isOpen_compl
    intro hit
    exact ((interior_filled ok.1) ▸ (ok.2.1 h mem).2 hit).2 base
  filter_upwards [eventually_offset_orient ok.1 hi ht, near_all d.holes _ clear] with δ side clear
  exact ⟨⟨side.1.1, fun ⟨h, hm, hp⟩ => clear h hm (interior_subset hp)⟩, fun h => side.2 h.1⟩

private theorem other_disjoint {d : PolygonDomain} (valid : d.Valid)
    {h k : Chazelle.Polygon} (hm : h ∈ d.holes) (km : k ∈ d.holes) (ne : h ≠ k) :
    Disjoint h.filled k.filled := by
  obtain ⟨outer, holes⟩ := d
  have relation : holes.Pairwise (fun h k => Disjoint h.filled k.filled) := valid.2.2
  change h ∈ holes at hm
  change k ∈ holes at km
  clear valid
  induction holes with
  | nil => simp at hm
  | cons first rest ih =>
    obtain ⟨front, tail⟩ := List.pairwise_cons.mp relation
    rcases List.mem_cons.mp hm with rfl | htail
    · exact front k ((List.mem_cons.mp km).resolve_left ne.symm)
    · rcases List.mem_cons.mp km with same | ktail
      · subst k
        exact (front h htail).symm
      · exact ih tail htail ktail

/-- At a hole edge, the domain lies on the exterior side of the hole. -/
theorem sides_hole {d : PolygonDomain} (ok : d.Valid) {h : Chazelle.Polygon}
    (mem : h ∈ d.holes) {i : ℕ} (hi : i < h.n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      offset (h.vtx i) (h.vtx ((i + 1) % h.n)) t (-(orient h * δ)) ∈ d.filled ∧
      offset (h.vtx i) (h.vtx ((i + 1) % h.n)) t (orient h * δ) ∉ d.filled := by
  have base := boundary_subset_filled h (on_edge hi ht)
  have outer := eventually_offset_mem (-orient h) isOpen_interior ((ok.2.1 h mem).2 base)
  let outside (k : Chazelle.Polygon) (δ : ℝ) :=
    k ≠ h → offset (h.vtx i) (h.vtx ((i + 1) % h.n)) t (-orient h * δ) ∉ k.filled
  have away (k : Chazelle.Polygon) (km : k ∈ d.holes) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), outside k δ := by
    by_cases same : k = h
    · simp [outside, same]
    · have clear := (other_disjoint ok mem km (Ne.symm same)).notMem_of_mem_left base
      filter_upwards [eventually_offset_mem (-orient h) (Chazelle.Jordan.isClosed_filled k).isOpen_compl clear]
        with δ out _
      exact out
  filter_upwards [eventually_offset_orient (ok.2.1 h mem).1 hi ht, outer, near_all d.holes _ away]
    with δ side ho away
  rw [neg_mul] at ho
  refine ⟨⟨interior_subset ho, ?_⟩, ?_⟩
  · rintro ⟨k, km, hit⟩
    by_cases same : k = h
    · exact side.2 (interior_subset (same ▸ hit))
    · exact away k km same (by simpa only [neg_mul] using interior_subset hit)
  · intro inside
    exact inside.2 ⟨h, mem, (interior_filled (ok.2.1 h mem).1).symm ▸ side.1⟩

/-- Distinct rings of a valid domain have disjoint boundaries. -/
theorem separated_boundaries {dom : PolygonDomain} (ok : dom.Valid) {a b : Chazelle.Polygon}
    (ma : a = dom.outer ∨ a ∈ dom.holes) (mb : b = dom.outer ∨ b ∈ dom.holes) (distinct : a ≠ b)
    {q : Chazelle.Point} (qa : q ∈ a.boundary) (qb : q ∈ b.boundary) : False := by
  have separate {hole : Chazelle.Polygon} (hm : hole ∈ dom.holes)
      (hout : q ∈ dom.outer.boundary) (h : q ∈ hole.boundary) : False := by
    have inside := (ok.2.1 hole hm).2 (Chazelle.Jordan.boundary_subset_filled _ h)
    rw [Chazelle.Jordan.interior_filled ok.1] at inside
    exact inside.2 hout
  rcases ma with rfl | ha <;> rcases mb with rfl | hb
  · exact distinct rfl
  · exact separate hb qa qb
  · exact separate ha qb qa
  · exact (other_disjoint ok ha hb distinct).notMem_of_mem_left
      (Chazelle.Jordan.boundary_subset_filled _ qa) (Chazelle.Jordan.boundary_subset_filled _ qb)

end Seidel.PolygonDomain
