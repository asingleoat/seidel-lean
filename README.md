# Seidel polygon triangulation in Lean 4

A Lean formalization of [Seidel’s randomized incremental triangulation algorithm](https://www.ibr.cs.tu-bs.de/courses/ws2223/ag/papers/seidel-trapezoidal.pdf).
The implementation builds a trapezoidal map with horizontal walls and a
point-location DAG. It traces the input boundary in phases to cache directional
endpoint searches.

| Result | Checked guarantee |
|---|---|
| [Exact insertion](Seidel/Build.lean) | Every admissible insertion order preserves the open cells, neighbor links, and history searches. |
| [Exact simple-polygon triangulation](Seidel/PhaseExecution.lean) | Every shuffle outcome yields a conforming triangulation. The RAM model gives expected $O(n\log^* n)$ work and $O(n)$ peak space. The [rational driver](Seidel/LexTriangulation.lean) also covers repeated heights and horizontal edges. |
| [Guarded binary64](Seidel/IEEE/GuardedCorrectness.lean) | Every successful run on a simple polygon yields a conforming triangulation of the original vertices. Ambiguous predicates can return `none`. |
| [Domains with holes](Seidel/IEEE/DomainCorrectness.lean) | Every successful run on a valid domain returns $n+2h-2$ conforming triangles for $n$ vertices and $h$ holes. The [geometric map-work model](Seidel/IEEE/GuardedGraphWork.lean) gives expected $O(n\log^* n+(h+1)\log n)$ work over a uniform shuffle. |

The [proof guide](docs/proofs.md) lists the exact theorem names, input
hypotheses, and cost models.

## Build

Build from the repository root with Git and Nix flakes enabled.

```sh
nix develop --command lake build
```

This builds the proofs and the default exact-rational and binary64 examples.
Build the optional exact binary64 reference examples separately.

```sh
nix develop --command lake build +Seidel.IEEE.ExamplesExact
```

The flake provides Lean 4.35.0-rc2 and Lake. The lockfiles pin Nixpkgs, mathlib,
and [Barish’s Lean development](https://github.com/RBarish-UTokyo/LinearTimeTriangulation-ChazelleAlgorithm-Lean4).
Seidel’s map construction and phase analysis live in this repository. The
Barish dependency supplies reusable polygon geometry and the verified final
stage that turns visibility tables into a simple-polygon triangulation.

The map construction and its expected-work analysis can be imported on
their own with `import Seidel.PhasedWork`.
