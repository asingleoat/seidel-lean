import Seidel.Geometry
import Mathlib.Basic.ExistsUnique

namespace Seidel

/-- A live cell is identified by the index of its sink. -/
abbrev CellId := Nat

inductive Node (K : Type) [LT K] where
  | sink (cell : Trapezoid K)
  | y (height : K) (below above : Nat)
  | x (segment : Segment K) (left right : Nat)

namespace Node

def children {K : Type} [LT K] : Node K → List CellId
  | .sink _ => []
  | .y _ below above => [below, above]
  | .x _ left right => [left, right]

/-- Route a historical horizontal tie to the upper child. -/
def tieUp {K : Type} [LT K] : Node K → Option Nat
  | .y _ _ above => some above
  | _ => none

variable {K : Type} [Ring K] [LinearOrder K]

def select (node : Node K) (q : Point K) (tie : Node K → Option Nat)
    (visit : Nat → Option CellId) : Option CellId :=
  match node with
  | .sink _ => none
  | .y height below above =>
    if q.y < height then visit below
    else if height < q.y then visit above
    else (tie node).bind visit
  | .x s left right =>
    let side := s.orient q
    if 0 < side then visit left
    else if side < 0 then visit right
    else (tie node).bind visit

theorem select_eq_bind (node : Node K) (q : Point K) (tie : Node K → Option Nat)
    (visit : Nat → Option CellId) :
    node.select q tie visit = (node.select q tie some).bind visit := by
  cases node with
  | sink => rfl
  | y height below above =>
    simp only [select]
    split_ifs <;> try rfl
    cases tie (.y height below above) <;> rfl
  | x segment left right =>
    simp only [select]
    split_ifs <;> try rfl
    cases tie (.x segment left right) <;> rfl

/-- Select a child at a tied decision using the ray's direction. -/
def tieAlong (d : Point K) : Node K → Option Nat
  | .sink _ => none
  | .y _ below above => if d.y < 0 then some below else if 0 < d.y then some above else none
  | .x s left right =>
    let side := s.orientDir d
    if 0 < side then some left else if side < 0 then some right else none

end Node

/-- Node 0 is the root. Child indices allow multiple decisions to share a sink. -/
structure TrapezoidMap (K : Type) [LT K] where
  nodes : Array (Node K)

namespace TrapezoidMap

section Graph

variable {K : Type} [LT K]

def empty : TrapezoidMap K :=
  ⟨#[.sink {}]⟩

/-- Index order is a topological order of the stored history. -/
def Forward (m : TrapezoidMap K) : Prop :=
  ∀ {i node}, m.nodes[i]? = some node → ∀ j ∈ node.children, i < j ∧ j < m.nodes.size

theorem empty_forward : (empty : TrapezoidMap K).Forward := by
  intro i node stored j child
  cases i with
  | zero =>
    have eq : Node.sink ({} : Trapezoid K) = node := Option.some.inj stored
    subst node
    exact (List.not_mem_nil child).elim
  | succ k =>
    have out : (empty : TrapezoidMap K).nodes.size ≤ k + 1 := by simp [empty]
    simp [Array.getElem?_eq_none out] at stored

def cell? (m : TrapezoidMap K) (id : CellId) : Option (Trapezoid K) :=
  match m.nodes[id]? with
  | some (.sink cell) => some cell
  | _ => none

theorem cell_lt_size {m : TrapezoidMap K} {id : CellId} {c : Trapezoid K}
    (h : m.cell? id = some c) : id < m.nodes.size := by
  by_contra hn
  simp [cell?, Array.getElem?_eq_none (Nat.le_of_not_gt hn)] at h

def split (m : TrapezoidMap K) (id : Nat) (fork : Nat → Nat → Node K)
    (first second : Trapezoid K) : TrapezoidMap K :=
  let next := m.nodes.size
  let nodes := m.nodes.setIfInBounds id (fork next (next + 1))
  ⟨(nodes.push (.sink first)).push (.sink second)⟩

theorem cell?_split_y (m : TrapezoidMap K) (id j : CellId) (y : K)
    (below above : Trapezoid K) (h : id < m.nodes.size) :
    (m.split id (.y y) below above).cell? j =
      if j = m.nodes.size + 1 then some above else if j = m.nodes.size then some below
      else if j = id then none else m.cell? j := by
  simp only [split, cell?, Array.getElem?_push, Array.size_push, Array.size_setIfInBounds,
    Array.getElem?_setIfInBounds, h, ↓reduceIte]
  by_cases ha : j = m.nodes.size + 1
  · simp only [if_pos ha]
  by_cases hb : j = m.nodes.size
  · simp only [if_neg ha, if_pos hb]
  by_cases hi : j = id
  · simp only [if_neg ha, if_neg hb, if_pos hi, if_pos hi.symm]
  · simp only [if_neg ha, if_neg hb, if_neg hi, if_neg (Ne.symm hi)]

end Graph

section Search

variable {K : Type} [Ring K] [LinearOrder K]

/-- Follow decisions with a budget of node visits. `tie` resolves equality at a decision. -/
def walk (m : TrapezoidMap K) (q : Point K) (tie : Node K → Option Nat)
    (id : Nat) : Nat → Option CellId
  | 0 => none
  | fuel + 1 =>
    match m.nodes[id]? with
    | none => none
    | some (.sink _) => some id
    | some node => node.select q tie (fun next => walk m q tie next fuel)

theorem walk_at_node (m : TrapezoidMap K) (q : Point K) (tie : Node K → Option Nat)
    {id fuel : Nat} {node : Node K} (h : m.nodes[id]? = some node) :
    m.walk q tie id (fuel + 1) = match node with
      | .sink _ => some id
      | _ => (node.select q tie some).bind (fun next => m.walk q tie next fuel) := by
  cases node <;> simp only [walk, h] <;> apply Node.select_eq_bind

/-- Locate a point starting at a history node, rejecting equality at any visited decision.
The node count bounds the number of visits in an acyclic graph. -/
def locateFrom (m : TrapezoidMap K) (id : Nat) (q : Point K) : Option CellId :=
  walk m q (fun _ => none) id m.nodes.size

def locate (m : TrapezoidMap K) (q : Point K) : Option CellId :=
  m.locateFrom 0 q

/-- Use the outgoing direction at an equal-height or collinear decision. A ray that
stays on a visited decision boundary cannot be routed at that node. -/
def locateAlongFrom (m : TrapezoidMap K) (id : Nat) (q d : Point K) : Option CellId :=
  m.walk q (Node.tieAlong d) id m.nodes.size

/-- Route an interior query through historical horizontal walls using the upper child on a tie.
The geometric specification of this traversal is for queries off the live boundary. -/
def locateUpFrom (m : TrapezoidMap K) (id : Nat) (q : Point K) : Option CellId :=
  m.walk q Node.tieUp id m.nodes.size

def locateUp (m : TrapezoidMap K) (q : Point K) : Option CellId :=
  m.locateUpFrom 0 q

end Search

variable {K : Type} [Field K] [LinearOrder K]

def Contains (m : TrapezoidMap K) (id : CellId) (q : Point K) : Prop :=
  ∃ cell, m.cell? id = some cell ∧ cell.Interior q

end TrapezoidMap
end Seidel
