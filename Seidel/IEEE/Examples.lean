import Seidel.IEEE.FirstInsertion
import Seidel.IEEE.Polygon

namespace Seidel.IEEE.Binary64

private def origin : RawPoint := ⟨0, 0⟩
private def one : Bits := 0x3ff0000000000000
private def two : Bits := 0x4000000000000000
private def half : Bits := 0x3fe0000000000000

#guard locateFirst origin ⟨one, two⟩ ⟨half, 0x4008000000000000⟩ == some 2 -- y = 3
#guard locateFirst origin ⟨one, two⟩ ⟨half, 0xbff0000000000000⟩ == some 3 -- y = -1
#guard locateFirst origin ⟨one, two⟩ ⟨0, one⟩ == some 5
#guard locateFirst origin ⟨one, two⟩ ⟨one, one⟩ == some 6
#guard locateFirst origin ⟨one, two⟩ ⟨half, one⟩ == none
#guard locateFirst origin ⟨0, 0x8000000000000000⟩ ⟨half, one⟩ == none

-- The native multiplication rounds the small negative determinant to zero.
#guard locateFirst origin ⟨0x3ff0000000000001, one⟩ ⟨one, 0x3feffffffffffffe⟩ == none

-- Even finite inputs can overflow in an intermediate calculation.
#guard locateFirst ⟨0xffefffffffffffff, 0⟩ ⟨0x7fefffffffffffff, one⟩
  ⟨0, 0x3fd0000000000000⟩ == none

private def mesh (ts : List Chazelle.Polygon.Triangle) : List (List Nat) :=
  (ts.map fun (a, b, c) => [a, b, c].mergeSort).mergeSort

private def rectangleMesh (ts : List Chazelle.Polygon.Triangle) : Bool :=
  mesh ts == [[0, 1, 2], [0, 2, 3]] || mesh ts == [[0, 1, 3], [1, 2, 3]]

-- The full native driver runs every phase and emits either valid diagonal.
#guard
  let corners : Array (Point Float) := #[⟨0, -0.0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨0, 1⟩]
  let outcomes := triangulateNative corners (fun k => List.finRange (k + 2))
  outcomes.length == 24 && outcomes.all (fun out => out.any rectangleMesh)

-- Concavity and a horizontal edge exercise the build and final stages.
#guard
  let corners : Array (Point Float) := #[⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 1⟩, ⟨0, 3⟩]
  let outcomes := triangulateNative corners (fun k => List.finRange (k + 2))
  outcomes.length == 24 && outcomes.all (fun out => out.any (fun ts => mesh ts == [[0, 1, 2], [0, 2, 3]]))

-- The raw-word driver uses the same path, including signed-zero aliases.
#guard
  let corners : Array RawPoint := #[⟨0, 0x8000000000000000⟩, ⟨two, 0⟩, ⟨two, one⟩, ⟨0, one⟩]
  let outcomes := triangulate corners (fun k => List.finRange (k + 2))
  outcomes.length == 24 && outcomes.all (fun out => out.any rectangleMesh)

-- None of the candidate shears certifies separation at these scales.
#guard
  let tiny := Float.ofBits 1
  let corners : Array (Point Float) := #[⟨0, 0⟩, ⟨tiny, 0⟩, ⟨tiny, tiny⟩, ⟨0, tiny⟩]
  (triangulateNative (M := Id) corners (fun k => ⟨0, by omega⟩)).isNone

#guard
  let wide := Float.ofBits 0x7fefffffffffffff
  let tiny := Float.ofBits 1
  let corners : Array (Point Float) := #[⟨-wide, 0⟩, ⟨wide, 0⟩, ⟨wide, tiny⟩, ⟨-wide, tiny⟩]
  (prepareSweep corners).isNone

#guard (prepareInput #[⟨0, 0⟩, ⟨one, 0⟩, ⟨0, 0x8000000000000000⟩]).isNone
#guard (prepareInput #[⟨0, 0⟩, ⟨one, 0⟩, ⟨0, 0x7ff0000000000000⟩]).isNone

#guard (prepareInput #[⟨0, 1⟩, ⟨one, 1⟩, ⟨0, 2⟩, ⟨0x8000000000000000, 1⟩]).isNone

end Seidel.IEEE.Binary64
