import Seidel.History

namespace Seidel
namespace TrapezoidMap

variable {K : Type} [Ring K] [LinearOrder K]

theorem walk_returns_cell (m : TrapezoidMap K) (q : Point K) (tie : Node K → Option Nat)
    {id fuel dest : Nat} (found : m.walk q tie id fuel = some dest) :
    ∃ c, m.cell? dest = some c := by
  induction fuel generalizing id with
  | zero => simp [walk] at found
  | succ fuel ih =>
    cases hnode : m.nodes[id]? with
    | none => simp [walk, hnode] at found
    | some node =>
      rw [m.walk_at_node q tie hnode] at found
      cases node with
      | sink c =>
        have eq := Option.some.inj found
        subst dest
        exact ⟨c, by simp [cell?, hnode]⟩
      | y | x =>
        obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp found
        exact ih tail

/-- A successful traversal is unaffected by adding fuel. -/
theorem walk_some_of_more_fuel (m : TrapezoidMap K) (q : Point K)
    (tie : Node K → Option Nat) {id fuel budget dest : Nat}
    (found : m.walk q tie id fuel = some dest) (enough : fuel ≤ budget) :
    m.walk q tie id budget = some dest := by
  induction fuel generalizing id budget with
  | zero => simp [walk] at found
  | succ fuel ih =>
    cases budget with
    | zero => omega
    | succ budget =>
      cases hnode : m.nodes[id]? with
      | none => simp [walk, hnode] at found
      | some node =>
        rw [m.walk_at_node q tie hnode] at found ⊢
        cases node <;> try exact found
        all_goals
          obtain ⟨next, hnext, htail⟩ := Option.bind_eq_some_iff.mp found
          exact Option.bind_eq_some_iff.mpr ⟨next, hnext, ih htail (Nat.le_of_succ_le_succ enough)⟩

/-- A search through a refined history follows the old decisions up to the old
sink, then continues from that same node in the refined history. -/
theorem walk_refine (old updated : TrapezoidMap K) (q : Point K) (tie : Node K → Option Nat)
    (preserves : ∀ (i : Nat) (node : Node K), old.nodes[i]? = some node →
      match node with
      | .sink _ => True
      | _ => updated.nodes[i]? = some node)
    {id leaf dest fuel extra : Nat} (found : old.walk q tie id fuel = some leaf)
    (suffix : updated.walk q tie leaf extra = some dest) :
    updated.walk q tie id (fuel + extra) = some dest := by
  induction fuel generalizing id with
  | zero => simp [walk] at found
  | succ fuel ih =>
    cases hnode : old.nodes[id]? with
    | none => simp [walk, hnode] at found
    | some node =>
      rw [old.walk_at_node q tie hnode] at found
      cases node with
      | sink =>
        have eq := Option.some.inj found
        subst leaf
        exact updated.walk_some_of_more_fuel q tie suffix (Nat.le_add_left _ _)
      | y | x =>
        rw [Nat.succ_add, updated.walk_at_node q tie (preserves id _ hnode)]
        obtain ⟨next, hnext, htail⟩ := Option.bind_eq_some_iff.mp found
        exact Option.bind_eq_some_iff.mpr ⟨next, hnext, ih htail⟩

/-- If decisions always advance to a larger valid index, a run that succeeds
with any fuel also succeeds with the number of slots at or after its start. -/
theorem walk_with_forward_budget (m : TrapezoidMap K) (q : Point K) (tie : Node K → Option Nat)
    (forward : ∀ (i j : Nat) (node : Node K), m.nodes[i]? = some node → node.select q tie some = some j →
      i < j ∧ j < m.nodes.size)
    {id fuel dest : Nat} (found : m.walk q tie id fuel = some dest) :
    m.walk q tie id (m.nodes.size - id) = some dest := by
  induction fuel generalizing id with
  | zero => simp [walk] at found
  | succ fuel ih =>
    cases hnode : m.nodes[id]? with
    | none => simp [walk, hnode] at found
    | some node =>
      have bound : id < m.nodes.size := by
        by_contra h
        have no : m.nodes[id]? = none := Array.getElem?_eq_none (Nat.le_of_not_gt h)
        simp [no] at hnode
      obtain ⟨rest, count⟩ : ∃ rest, m.nodes.size - id = rest + 1 := ⟨m.nodes.size - id - 1, by omega⟩
      rw [m.walk_at_node q tie hnode] at found
      rw [count, m.walk_at_node q tie hnode]
      cases node <;> try exact found
      all_goals
        obtain ⟨next, hnext, htail⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨advances, nextIn⟩ := forward id next _ hnode hnext
        exact Option.bind_eq_some_iff.mpr
          ⟨next, hnext, m.walk_some_of_more_fuel q tie (ih htail) (by omega)⟩

end TrapezoidMap
end Seidel
