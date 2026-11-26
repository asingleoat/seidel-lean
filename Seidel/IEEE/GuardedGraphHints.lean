import Seidel.IEEE.GuardedGraphPhases
import Seidel.IEEE.GuardedGraphRef

namespace Seidel.IEEE.Binary64.GuardedMap

/-- Every populated slot supplies a certified history start for both directional
queries of its edge. The certificate can survive further insertions. -/
def GraphHintsValid {p : Polygon ℝ} [g : p.EdgeFamily] (ref : p.IndexedMap)
    (cache : GraphHints) : Prop :=
  ∀ (i : p.Index) {up down : CellId}, cache[i.val]?.join = some (up, down) →
    ref.DirectionalHint (g.edge i).upper ⟨-(g.edge i).direction.x, -(g.edge i).direction.y⟩ up ∧
    ref.DirectionalHint (g.edge i).lower (g.edge i).direction down

end Seidel.IEEE.Binary64.GuardedMap
