import Seidel.IEEE.Domain

namespace Seidel.IEEE.Binary64

open Chazelle.Polygon (Triangle)

private def rectangularRing : Array (Point Float) :=
  #[⟨0, 0⟩, ⟨8, 0⟩, ⟨8, 8⟩, ⟨0, 8⟩]

private def triangularHole : Array (Point Float) :=
  #[⟨2, 2⟩, ⟨4, 2⟩, ⟨3, 4⟩]

private def rectangularHole : Array (Point Float) :=
  #[⟨2, 2⟩, ⟨4, 2⟩, ⟨4, 4⟩, ⟨2, 4⟩]

private def edge (a b : Nat) : Nat × Nat := (min a b, max a b)

private def ringEdges (offset count : Nat) : List (Nat × Nat) :=
  (List.range count).map fun i => edge (offset + i) (offset + (i + 1) % count)

private def edgeUses (ts : List Triangle) : List (Nat × Nat) :=
  ts.flatMap fun (a,b,c) => [edge a b, edge b c, edge c a]

private def area2 (p : Array (Point Float)) (t : Triangle) : Float :=
  let a := p[t.1]?.getD ⟨0, 0⟩
  let b := p[t.2.1]?.getD ⟨0, 0⟩
  let c := p[t.2.2]?.getD ⟨0, 0⟩
  (b.x-a.x)*(c.y-a.y) - (b.y-a.y)*(c.x-a.x)

private def checks (r : PolygonRings) (expectedArea2 : Float) (ts : List Triangle) : Bool :=
  let (_, boundary) := (r.outer :: r.holes).foldl (fun (offset, boundary) ring =>
    (offset + ring.size, boundary ++ ringEdges offset ring.size)) (0, [])
  let used := edgeUses ts
  let count e := (used.filter (· == e)).length
  let areas := ts.map (area2 r.points)
  ts.length + 2 == r.points.size + 2*r.holes.length &&
    areas.all (0 < ·) && areas.foldl (· + ·) 0 == expectedArea2 &&
    boundary.all (fun e => count e == 1) &&
    used.all (fun e => boundary.contains e || count e == 2)

-- A repeated-height outer ring and a triangular hole, in either winding.
#guard
  let sample : PolygonRings := ⟨rectangularRing, [triangularHole]⟩
  let outerReversed := { sample with outer := sample.outer.reverse }
  let holesReversed := { sample with holes := [triangularHole.reverse] }
  let bothReversed := { outerReversed with holes := holesReversed.holes }
  [sample, outerReversed, holesReversed, bothReversed].all fun r =>
    let forward := triangulateDomain (M := Id) r (fun k => ⟨k+1, by omega⟩)
    let backward := triangulateDomain (M := Id) r (fun _ => 0)
    forward.any (checks r 124) && backward.any (checks r 124)

-- Interleaved height ranges do not join one hole to the other boundary ring.
#guard
  let r : PolygonRings := ⟨rectangularRing,
    [rectangularHole, #[⟨5, 1⟩, ⟨7, 1⟩, ⟨6, 3⟩]]⟩
  (triangulateDomain (M := Id) r (fun _ => 0)).any (checks r 116)

-- The symmetric annulus also exercises a certified zero turn in a mountain.
#guard
  let r : PolygonRings := ⟨rectangularRing, [rectangularHole]⟩
  (triangulateDomainOrder r (List.range 8)).any (checks r 120)

#guard (GuardedDomain.prepare ⟨rectangularRing, [#[⟨1, 1⟩, ⟨2, 2⟩]]⟩).isNone

end Seidel.IEEE.Binary64
