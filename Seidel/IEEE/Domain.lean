import Seidel.IEEE.DomainBoundary
import Seidel.HoleFinalMeshGeometry
import Seidel.Shuffle

namespace Seidel.IEEE.Binary64

open Chazelle.Polygon (Triangle)

/-- Execute the guarded Seidel construction for a domain with holes in
an explicit insertion order. Triangle IDs refer to the concatenated rings. -/
def triangulatePreparedDomainOrder (rings : PolygonRings) (d : GuardedDomain)
    (order : List Nat) : Option (List Triangle) := do
  let (map, edges) ← GuardedMap.buildGraphPhased d.sweep d.successor rings.blocks order
  let table ← d.table map
  let ts ← HoleFinal.finish d.sweep.points edges table
  let boundary ← rings.signedBoundary
  if ts.length + 2 = d.sweep.points.size + 2 * d.holeCount &&
      HoleFinal.MeshCheck.incidence boundary ts && HoleFinal.MeshCheck.positive d.sweep.points ts then
    return ts
  else none

def triangulateDomainOrder (rings : PolygonRings) (order : List Nat) : Option (List Triangle) := do
  let d ← GuardedDomain.prepare rings
  triangulatePreparedDomainOrder rings d order

/-- Triangulate the outer ring with its hole interiors removed. The caller
supplies disjoint simple holes strictly inside the outer ring. -/
def triangulateDomain {M : Type → Type} [Monad M] (rings : PolygonRings)
    (draw : (k : Nat) → M (Fin (k + 2))) : M (Option (List Triangle)) :=
  match GuardedDomain.prepare rings with
  | none => pure none
  | some d => do
    let order ← Shuffle.generate draw (List.range d.sweep.points.size).toArray
    return triangulatePreparedDomainOrder rings d order.toList

end Seidel.IEEE.Binary64
