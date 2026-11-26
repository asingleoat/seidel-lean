import Seidel.IndexedMap
import Mathlib.Algebra.Order.Hom.Ring

namespace Seidel.Refinement

variable {A B : Type} [Field A] [LinearOrder A] [Field B] [LinearOrder B]

theorem scalarInjective (f : A →+*o B) : Function.Injective f := by
  intro a b same
  by_contra different
  have nz : a - b ≠ 0 := sub_ne_zero.mpr different
  apply one_ne_zero (α := B)
  calc
    1 = f ((a - b) * (a - b)⁻¹) := by rw [mul_inv_cancel₀ nz, map_one]
    _ = 0 := by rw [map_mul, map_sub, same, sub_self, zero_mul]

theorem scalarStrictMono (f : A →+*o B) : StrictMono f :=
  f.monotone'.strictMono_of_injective (scalarInjective f)

@[simp] theorem scalar_lt (f : A →+*o B) {a b : A} : f a < f b ↔ a < b :=
  (scalarStrictMono f).lt_iff_lt

@[simp] theorem scalar_le (f : A →+*o B) {a b : A} : f a ≤ f b ↔ a ≤ b :=
  (scalarStrictMono f).le_iff_le

@[simp] theorem scalar_eq (f : A →+*o B) {a b : A} : f a = f b ↔ a = b :=
  (scalarInjective f).eq_iff

@[simp] theorem scalar_pos (f : A →+*o B) {a : A} : 0 < f a ↔ 0 < a := by
  rw [← map_zero f, scalar_lt]

@[simp] theorem scalar_neg (f : A →+*o B) {a : A} : f a < 0 ↔ a < 0 := by
  rw [← map_zero f, scalar_lt]

@[simp] theorem scalar_eq_zero (f : A →+*o B) {a : A} : f a = 0 ↔ a = 0 := by
  rw [← map_zero f, scalar_eq]

def mapPoint (f : A →+*o B) (p : Point A) : Point B := ⟨f p.x, f p.y⟩

@[simp] theorem mapPoint_x (f : A →+*o B) (p : Point A) : (mapPoint f p).x = f p.x := rfl
@[simp] theorem mapPoint_y (f : A →+*o B) (p : Point A) : (mapPoint f p).y = f p.y := rfl

theorem mapPoint_injective (f : A →+*o B) : Function.Injective (mapPoint f) := by
  intro a b eq
  exact congrArg₂ Point.mk (scalarInjective f (congrArg Point.x eq))
    (scalarInjective f (congrArg Point.y eq))

@[simp] theorem mapPoint_eq (f : A →+*o B) {a b : Point A} : mapPoint f a = mapPoint f b ↔ a = b :=
  (mapPoint_injective f).eq_iff

def mapSegment (f : A →+*o B) (s : Segment A) : Segment B :=
  ⟨mapPoint f s.lower, mapPoint f s.upper, (scalar_lt f).mpr s.lower_lt_upper⟩

@[simp] theorem mapSegment_lower (f : A →+*o B) (s : Segment A) :
    (mapSegment f s).lower = mapPoint f s.lower := rfl

@[simp] theorem mapSegment_upper (f : A →+*o B) (s : Segment A) :
    (mapSegment f s).upper = mapPoint f s.upper := rfl

theorem mapSegment_injective (f : A →+*o B) : Function.Injective (mapSegment f) := by
  intro a b eq
  have lower := mapPoint_injective f (congrArg Segment.lower eq)
  have upper := mapPoint_injective f (congrArg Segment.upper eq)
  cases a
  cases b
  simp_all

@[simp] theorem mapSegment_eq (f : A →+*o B) {a b : Segment A} :
    mapSegment f a = mapSegment f b ↔ a = b :=
  (mapSegment_injective f).eq_iff

@[simp] theorem map_xAt (f : A →+*o B) (s : Segment A) (y : A) :
    (mapSegment f s).xAt (f y) = f (s.xAt y) := by
  simp [Segment.xAt]

@[simp] theorem map_orient (f : A →+*o B) (s : Segment A) (p : Point A) :
    (mapSegment f s).orient (mapPoint f p) = f (s.orient p) := by
  simp [Segment.orient]

@[simp] theorem map_orientDir (f : A →+*o B) (s : Segment A) (d : Point A) :
    (mapSegment f s).orientDir (mapPoint f d) = f (s.orientDir d) := by
  simp [Segment.orientDir]

@[simp] theorem map_direction (f : A →+*o B) (s : Segment A) :
    (mapSegment f s).direction = mapPoint f s.direction := by
  simp [Segment.direction, mapPoint]

@[simp] theorem map_negVector (f : A →+*o B) (d : Point A) :
    (⟨-f d.x, -f d.y⟩ : Point B) = mapPoint f ⟨-d.x, -d.y⟩ := by
  simp [mapPoint]

@[simp] theorem map_onSegment (f : A →+*o B) (s : Segment A) (q : Point A) :
    (mapSegment f s).OnSegment (mapPoint f q) ↔ s.OnSegment q := by
  simp [Segment.OnSegment]

def mapCell (f : A →+*o B) (c : Trapezoid A) : Trapezoid B :=
  ⟨c.bottom.map (mapPoint f), c.top.map (mapPoint f), c.left.map (mapSegment f), c.right.map (mapSegment f)⟩

@[simp] theorem mapCell_bottom (f : A →+*o B) (c : Trapezoid A) :
    (mapCell f c).bottom = c.bottom.map (mapPoint f) := rfl

@[simp] theorem mapCell_top (f : A →+*o B) (c : Trapezoid A) :
    (mapCell f c).top = c.top.map (mapPoint f) := rfl

@[simp] theorem mapCell_left (f : A →+*o B) (c : Trapezoid A) :
    (mapCell f c).left = c.left.map (mapSegment f) := rfl

@[simp] theorem mapCell_right (f : A →+*o B) (c : Trapezoid A) :
    (mapCell f c).right = c.right.map (mapSegment f) := rfl

@[simp] theorem map_openSlice (f : A →+*o B) (c : Trapezoid A) (y x : A) :
    (mapCell f c).OpenSlice (f y) (f x) ↔ c.OpenSlice y x := by
  cases l : c.left <;> cases r : c.right <;> simp [Trapezoid.OpenSlice, l, r]

def mapNode (f : A →+*o B) : Node A → Node B
  | .sink c => .sink (mapCell f c)
  | .y y lo hi => .y (f y) lo hi
  | .x s lo hi => .x (mapSegment f s) lo hi

def mapHistory (f : A →+*o B) (m : TrapezoidMap A) : TrapezoidMap B := ⟨m.nodes.map (mapNode f)⟩

@[simp] theorem mapHistory_nodes (f : A →+*o B) (m : TrapezoidMap A) :
    (mapHistory f m).nodes = m.nodes.map (mapNode f) := rfl

@[simp] theorem mapHistory_size (f : A →+*o B) (m : TrapezoidMap A) :
    (mapHistory f m).nodes.size = m.nodes.size := Array.size_map

@[simp] theorem mapHistory_cell (f : A →+*o B) (m : TrapezoidMap A) (i : CellId) :
    (mapHistory f m).cell? i = (m.cell? i).map (mapCell f) := by
  unfold TrapezoidMap.cell?
  simp only [mapHistory_nodes, Array.getElem?_map]
  cases h : m.nodes[i]? with
  | none => rfl
  | some n => cases n <;> rfl

def mapLinked (f : A →+*o B) (m : LinkedMap A) : LinkedMap B := ⟨mapHistory f m.history, m.links⟩

@[simp] theorem mapLinked_history (f : A →+*o B) (m : LinkedMap A) :
    (mapLinked f m).history = mapHistory f m.history := rfl

@[simp] theorem mapLinked_links (f : A →+*o B) (m : LinkedMap A) :
    (mapLinked f m).links = m.links := rfl

@[simp] theorem mapLinked_empty (f : A →+*o B) :
    mapLinked f (LinkedMap.empty : LinkedMap A) = LinkedMap.empty := by
  simp [mapLinked, mapHistory, LinkedMap.empty, TrapezoidMap.empty, mapNode, mapCell]

end Seidel.Refinement
