import Seidel.IEEE.FirstInsertionExact
import Seidel.IEEE.PolygonExact

namespace Seidel.IEEE.Binary64

-- The two binary64 zero encodings mean the same geometric coordinate.
#guard decodeUnits 0x0000000000000000 == some 0
#guard decodeUnits 0x8000000000000000 == some 0
#guard decodeUnits 0x0000000000000001 == some 1
#guard decodeUnits 0x8000000000000001 == some (-1)
#guard decodeUnits 0x7fefffffffffffff == some (((2 ^ 53 : Nat) - 1) * 2 ^ 2045 : Nat)
#guard (decodeUnits 0x7ff0000000000000).isNone
#guard (decodeUnits 0xfff0000000000000).isNone
#guard (decodeUnits 0x7ff8000000000001).isNone

-- Round halfway cases to the even subnormal significand.
#guard (roundToUnits (gridScale / 2)).map Rounded.units == some 0
#guard (roundToUnits (3 * gridScale / 2)).map Rounded.units == some 2

private def origin : RawPoint := ⟨0, 0⟩
private def one : Bits := 0x3ff0000000000000
private def two : Bits := 0x4000000000000000
private def half : Bits := 0x3fe0000000000000

private def exampleSegment := insertFirstExact origin ⟨one, two⟩

#guard exampleSegment.bind (locateFirstExact · ⟨half, 0x4008000000000000⟩) == some 2 -- y = 3
#guard exampleSegment.bind (locateFirstExact · ⟨half, 0xbff0000000000000⟩) == some 3 -- y = -1
#guard exampleSegment.bind (locateFirstExact · ⟨0, one⟩) == some 5
#guard exampleSegment.bind (locateFirstExact · ⟨one, one⟩) == some 6
#guard exampleSegment.bind (locateFirstExact · ⟨half, one⟩) == none
#guard (insertFirstExact origin ⟨0, 0x8000000000000000⟩).isNone

-- The interval filter certifies an ordinary, well-separated determinant.
#guard (do
  let s ← exampleSegment
  let q ← decodePoint ⟨0, one⟩
  orientationFilter s q) == some .gt

-- With u = 2⁻⁵², the exact determinant is (1+u)(1-u) - 1 = -u².
-- A multiplication rounded to binary64 loses the nonzero term.
#guard (do
  let s ← insertFirstExact origin ⟨0x3ff0000000000001, one⟩
  let raw : RawPoint := ⟨one, 0x3feffffffffffffe⟩
  let q ← decodePoint raw
  return orientRounded s q == some 0 && (orientationFilter s q).isNone &&
    locateFirstExact s raw == some 6) == some true

-- Even finite input coordinates can overflow at an intermediate step.
#guard (do
  let s ← insertFirstExact ⟨0xffefffffffffffff, 0⟩ ⟨0x7fefffffffffffff, one⟩
  let raw : RawPoint := ⟨0, 0x3fd0000000000000⟩ -- y = 1/4
  let q ← decodePoint raw
  return (orientRounded s q).isNone && locateFirstExact s raw == some 6) == some true

private def nativePoint (p : RawPoint) : Point Float := ⟨Float.ofBits p.x, Float.ofBits p.y⟩

-- In the well-separated case, the sign actually comes from the native path.
#guard (do
  let s ← exampleSegment
  let q ← decodePoint ⟨0, one⟩
  nativeOrientationFilter (nativePoint origin) (nativePoint ⟨one, two⟩)
    (nativePoint ⟨0, one⟩) s q) == some .gt

private def mesh (ts : List Chazelle.Polygon.Triangle) : List (List Nat) :=
  (ts.map fun (a, b, c) => [a, b, c].mergeSort).mergeSort

private def rectangleMesh (ts : List Chazelle.Polygon.Triangle) : Bool :=
  mesh ts == [[0, 1, 2], [0, 2, 3]] || mesh ts == [[0, 1, 3], [1, 2, 3]]

-- The exact reference triangulates the smallest-subnormal square.
#guard
  let tiny := Float.ofBits 1
  let corners : Array (Point Float) := #[⟨0, 0⟩, ⟨tiny, 0⟩, ⟨tiny, tiny⟩, ⟨0, tiny⟩]
  (triangulateNativeExact (M := Id) corners (fun k => ⟨0, by omega⟩)).any rectangleMesh

-- At the largest x span the exact reference can resolve the least height gap.
#guard
  let wide := Float.ofBits 0x7fefffffffffffff
  let tiny := Float.ofBits 1
  let corners : Array (Point Float) := #[⟨-wide, 0⟩, ⟨wide, 0⟩, ⟨wide, tiny⟩, ⟨-wide, tiny⟩]
  let outcomes := triangulateNativeExact corners (fun k => List.finRange (k + 2))
  outcomes.length == 24 && outcomes.all (fun out => out.any rectangleMesh)

-- The duplicate check can partition the keys without reordering decoded vertices.
#guard (prepareInputExact #[⟨one, 1⟩, ⟨0, 2⟩, ⟨one, 0⟩]).map
  (fun input => input.vertices.map Point.y) == some #[1, 2, 0]

end Seidel.IEEE.Binary64
