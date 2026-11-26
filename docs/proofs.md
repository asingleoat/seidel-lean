# Proofs and cost model

## Lean model

The implementation starts with the whole plane, opens fresh endpoint walls, threads the edge
from its lower endpoint, cuts the visited cells, and coalesces consecutive
halves with matching supports. Horizontal walls record their origin vertex.
Neighbors share a positive-width open wall slice. The history uses an
upward branch at historical height ties and a directional query to find the
first cell entered by an outgoing edge at a shared vertex. [Seidel’s 1991 paper, Sections 2–3](https://www.ibr.cs.tu-bs.de/courses/ws2223/ag/papers/seidel-trapezoidal.pdf)

The phase cache stores a hint for each outgoing edge direction. At a shared
vertex, the position alone does not identify the cell the next edge enters.
The backwards count assigns a crossed wall to its origin and uses only
crossings in the open inserted segment. This avoids counting a shared
endpoint or two cell sides on the same wall as additional thread steps.
The phase schedule uses integer binary logarithms and exact rank
arithmetic, and the search analysis bounds the decisions made by the
actual directional walks. [Seidel’s 1991 paper, Lemmas 2–5](https://www.ibr.cs.tu-bs.de/courses/ws2223/ag/papers/seidel-trapezoidal.pdf)

The geometry is over a linearly ordered field. Inputs require noncrossing,
nonhorizontal segments and distinct heights for distinct vertices. Shared
endpoints, vertical edges, zero-width wall slices, and disconnected prefixes
are covered. The executable `LinkedMap.insertAll` takes flags identifying new
endpoints. `all_orders_correct` establishes the flags and prefix invariants for
any admissible order. `Polygon.trapezoidate` computes the flags by vertex ID.

| Theorem | Result |
|---|---|
| `Seidel.Segment.orient_pos_iff`, `orient_neg_iff`, `orient_zero_iff` | Orientation agrees with comparing the query x-coordinate to the line’s interpolated x-coordinate. |
| `Seidel.TrapezoidMap.insertFirst_contains_iff`, `insertFirst_locate_iff`, `insertFirst_correct` | The singleton evaluator exactly locates the unique open cell for a query off the two endpoint walls and the closed segment. |
| `Seidel.TrapezoidMap.insertAcross_locate_iff`, `insertAcross_correct` | The explicit one-wall crossing also locates erased-wall points that lie in the merged cell. |
| `Seidel.TrapezoidMap.locateAlongFrom_eventually_up` | A nonhorizontal directional query agrees with nearby ordinary queries along its ray. |
| `Seidel.LinkedMap.findThreadFrom_crossing_count` | The executable thread visits one cell plus the number of distinct old extension origins crossed in the inserted edge’s relative interior. |
| `Seidel.LinkedMap.Threaded.cut_realizes`, `cut_neighborsCorrect`, `cut_locates` | Cutting and coalescing establish the new geometry, reciprocal neighbor links, and correct history search. |
| `Seidel.LinkedMap.insert_correct`, `all_orders_correct` | Every admissible insertion succeeds and preserves the invariants, including a forward topological order of the history graph. All prefixes of any admissible order are covered. |
| `Seidel.LinkedMap.CorrectPrefix.locate_iff`, `same_open_cells` | Off the boundary, the history returns exactly the containing sink. Prefixes with the same edge set have the same open cells. |
| `Seidel.Polygon.trapezoidate_prefix_correct` | The public polygon builder realizes every prefix of an edge permutation of a simple polygon satisfying the height condition. |
| `Seidel.Polygon.trapezoidateIndexed_prefix_correct` | Each live cell additionally retains the original input IDs of its side edges and wall origins. |
| `Seidel.Segment.onSegment_iff_blend` | The sweep’s height-interpolation test agrees with the usual affine closed segment. |
| `Seidel.TrapezoidMap.diagonal?_interior`, `diagonal?_nonCrossing_edge`, `diagonals_nonCrossing` | An emitted top-to-bottom diagonal candidate has its relative interior inside its cell. Candidates meet input edges and each other only at common endpoints. |
| `Seidel.Polygon.same_slice_rayIntersectionCount` | The half-open even-odd crossing count is constant across each horizontal slice of a live cell. |
| `Seidel.Polygon.same_cell_inside` | Even-odd interior classification is constant on a whole live cell, including at heights strictly inside the cell that contain other vertices. |
| `Seidel.Barish.freeRegion_iff`, `fastTrapTable_valid_of_perm` | The indexed visibility table has one record per interior component cut by the clipped extensions. Extraction computes orientation once and examines each history slot in constant work. |
| `Seidel.Barish.triangulate_correct` | For every input edge permutation, the executable builder and final-stage program return exactly `n - 2` nondegenerate triangles on original vertices, covering the filled polygon with pairwise disjoint interiors and conforming intersections. The real-plane specification corresponds to Seidel’s `Polygon.ClosedRegion` by `Seidel.Barish.closedRegion_iff`. |
| `Seidel.Barish.triangulate_exec_correct` | The final-stage RAM execution uses at most `10000 * (n + 1)` instructions after the table is loaded. |
| `Seidel.sum_deletionCrossings_le_four`, `meanDeletionCrossings_le_four` | The total crossing count over last-edge choices of a fixed admissible prefix of size `r` is at most `4 * r`. The mean for a uniformly selected last edge is at most four. |
| `Seidel.reverseOrders_group_last`, `reverseOrders_last_block_length` | Uniform permutations of a fixed nonempty prefix give equally sized blocks for every last-edge choice. |
| `Seidel.sum_uniform_lastCrossings_le_four` | For a uniformly random permutation of a fixed nonempty prefix, the last insertion crosses at most four extensions in expectation. |
| `Seidel.sum_uniform_allCrossings_le`, `sum_uniform_threadRows_le` | Over uniform permutations of a fixed input, the expected totals are at most four crossings and five threading rows per input edge. |
| `Seidel.LinkedMap.findThreadFrom_deletionCrossings` | A successful threading walk performs one initial row in addition to the crossings counted in the backwards analysis. |
| `Seidel.LinkedMap.insert_nodes_le_deletionCrossings` | One insertion allocates at most six history slots plus two per extension crossed. |
| `Seidel.LinkedMap.sum_uniform_rootHistorySlots_le` | The root-based builder with correct endpoint flags allocates at most `1 + 14 * n` history slots in expectation for a fixed admissible input of `n` edges. |
| `Seidel.TrapezoidMap.cell_survives_deletion`, `Seidel.LinkedMap.query_last_edge_candidates` | The query cell survives when four fixed defining edges are retained. Thus at most four choices for the last edge of a fixed prefix can add search decisions. |
| `Seidel.LinkedMap.insert_comparisons` | One insertion adds at most three history decisions to a successful path from an existing node. It adds zero if the inserted segment misses the old open cell. |
| `Seidel.LinkedMap.uniform_rootSearchComparisons_off_segments_le`, `uniform_rootDirectionalComparisons_le` | The executable history takes at most `12 * harmonic n` expected decisions for a fixed point off the input segments or a nonhorizontal direction whose short ray avoids them. Upper horizontal ties and shared vertices are covered. |
| `Seidel.LinkedMap.uniform_forwardEndpointCost_le`, `uniform_forwardEndpointCost_log_le` | Root-based construction uses at most `∑ i < n, (24 * harmonic i + 1)` expected endpoint-search decisions, bounded by `n * (25 + 24 * log n)`. |
| `Seidel.LinkedMap.uniform_forwardThreadCount_le` | The measured forward construction succeeds on every input permutation and processes at most `5 * n` threading rows in expectation. |
| `Seidel.LinkedMap.uniform_rootWork_log_le` | For fixed nonnegative integer weights `decision`, `row`, and `setup`, the expected weighted sum of endpoint decisions, threaded rows, and insertions is at most `n * (decision * (25 + 24 * log n) + 5 * row + setup)`. |
| `Seidel.LinkedMap.cutNeighborRepairCount_le`, `cutNeighborPairTests_le` | The reciprocal link repair loops visit at most four old adjacencies and test at most sixteen successor pairs per threaded row. |
| `Seidel.LinkedMap.cutLinkActions_length_le`, `Threaded.cutLinkActions_address_length_le` | The exact repair script has at most twenty-one actions per threaded row. Every neighbor list addressed by a repair has at most four entries at that step, including during rewiring. |
| `Seidel.sum_uniform_subset_crossings_le` | For a uniform subset of size `r`, all remaining edges together cross at most `4 * (n - r)` horizontal extensions in expectation. |
| `Seidel.LinkedMap.SweepDir.readOnlyThread_correct`, `change_direction_at_free_vertex` | A missing edge can be traced in either direction in the fixed map. It reaches the far inward directional cell in at most one plus the number of crossed extension origins. At a vertex off the map boundary, that cell also starts the next outgoing ray. |
| `Seidel.Polygon.IndexedMap.wallBuckets_total_length_le`, `thread_from_anchor` | Original-vertex buckets contain at most two live cell entries per history slot in aggregate. One bucket suffices to seed a missing edge at an inserted vertex and trace it to its far directional cell. |
| `Seidel.Polygon.IndexedMap.insertFrom_eq_root`, `insertFrom_cached_verified` | Insertion from two valid phase hints has the same result as root-based insertion and preserves the correctness of all other stored hints. |
| `Seidel.TrapezoidMap.walkCount_cached` | A search from a saved sink uses exactly the difference between the current and old root decision counts, provided the history retains the old internal decisions. |
| `Seidel.Polygon.IndexedMap.tracePhase_correct`, `cachePhase_correct` | The cyclic boundary pass fills both directional hints for every missing edge. It follows the fixed map through free vertices, and it initializes all hints to cell `0` at the empty prefix. |
| `Seidel.Polygon.trapezoidatePhased_eq_indexed`, `Seidel.Barish.triangulateRandomized_correct` | Every schedule whose sizes sum to the permutation length yields the same indexed history as the root builder and the randomized phased program triangulates every simple real polygon in its input domain. |
| `Seidel.Shuffle.generate_uniform`, `generateFrom_count`, `Seidel.Polygon.drawEdges_uniform` | Streaming Fisher–Yates produces the uniform distribution of edge permutations with independent uniform bounded draws. One draw and one array swap are executed per iteration, with `n - 1` iterations on nonempty input. |
| `Seidel.sum_uniform_prefix_subsets`, `Seidel.Polygon.sum_uniform_phaseTraceRows_le` | Each size-`r` prefix set occurs in exactly `r! * (n-r)!` full orders. The measured cache refresh uses at most `5 * (n-r)` read-only rows in expectation over those orders. |
| `Seidel.LinkedMap.uniform_cachedDirectionalComparisons_le`, `insertionEndpointComparisonsFrom_le` | For a fixed outgoing ray clear of a fixed set of `m` predecessor edges, a search from a hint cached at rank `r ≤ m` uses at most `12 * (harmonic m - harmonic r)` expected decisions. Opening the next edge's upper wall adds at most one decision to its lower search. |
| `Seidel.logarithmicPhaseSizes_sum`, `logarithmicPhaseSizes_length`, `logarithmicPhaseSizes_budget` | The integer phase schedule covers all edges. After a one-edge bootstrap, the rank advances from `n / d` to `n / log₂ d` using integer division. Each phase has endpoint budget at most `73n`. |
| `Seidel.Barish.triangulateSeidel_correct` | The public randomized program computes its own schedule and yields a conforming triangulation for every outcome of the bounded-draw sampler. |
| `Seidel.Polygon.phaseEndpointAt_eq_replay`, `uniform_logarithmicEndpointCount_le` | The measured searches from the executable phase hints have expected total at most `73n * (1 + logStar2 n)`. The estimate conditions on the predecessor set and next edge, so both queried directions can depend on the order. |
| `Seidel.LinkedMap.Threaded.indexedCutFieldCharge_le`, `Seidel.LinkedMap.indexedWallCharge_le` | A cut charges at most 900 enumerated field, coordinate, slot, and list operations per threaded row. A fresh endpoint split charges at most 31 slot and list operations, apart from its search and input vertex lookup. |
| `Seidel.Polygon.randomized_logarithmicWork_le` | The weighted construction charges over the actual shuffle outcomes are bounded by `w.linearConstant * (n + 1) * (logStar2 n + 1)` for each fixed set `w` of operation costs. |
| `Seidel.Polygon.IndexedMap.prefix_storedRecords_le`, `Seidel.Polygon.randomized_peakStoredRecords_le` | At every prefix, history, index, and link arrays including their stored neighbor IDs use at most seven records per history slot. Their expected peak is at most `7 * (1 + 14n)`. |
| `Seidel.LinkedMap.Threaded.cutScratchWords_le`, `Seidel.Polygon.IndexedMap.phaseScratchWords_le` | A cut with `r` rows reserves at most `64 + 900r` scratch words. A cache refresh with `H` history slots reserves at most `64 + 23n + 34H`. |
| `Seidel.Polygon.IndexedMap.insertFromCost_spec`, `insertPhasesCost_spec` | The charged update and phased loop reproduce the ordinary result. They record endpoint decisions, threaded rows, and scanned history slots and bound the temporary buffers throughout. |
| `Seidel.Barish.triangulateSeidelMetered_outputs` | Erasing the time and space charges gives exactly the ordinary solver’s output for every bounded-draw sequence. |
| `Seidel.Barish.triangulateSeidelMetered_correct`, `triangulateSeidelMetered_expectations_le` | For every fixed simple real input in the stated domain, every sampler outcome returns a conforming triangulation. Its expected time charge is at most `29154 * (n + 1) * (logStar2 n + 1)`, and its expected peak space reservation is at most `2048 * (1 + 14n) + 768 * (n + 1)` words. |

## Repeated heights and horizontal edges

The core sweep uses distinct heights. The public `Barish.triangulateLex`
driver also accepts `PolygonInput` boundaries with equal heights or
horizontal edges. It shears the coordinates by `(x, y) ↦ (x, y + εx)`.
`PolygonInput.tilt_lt_iff` proves that the new heights compare by the
original `(y, x)` order. `Barish.triangulateLex_correct` proves that
every outcome on a simple real polygon triangulates the original closed
polygon on the original vertex IDs. The shear also preserves vertical
edges and straight angles. The general exact-field driver sorts a copy of
the heights before the sweep, so its preprocessing takes `O(n log n)`.

`Barish.triangulateRationalLex ℚ` executes the same construction on exact
rational inputs using linear preprocessing. If the largest input height
denominator is `d`, then `1/d²` bounds every positive height gap from
below. The rational driver uses that bound to pick its shear. The
real-plane correctness theorem is `Barish.triangulateRationalLex_correct`.
`Barish.triangulateRationalLexMetered_expectations_le` adds the linear
preprocessing allowance to the verified `O(n log* n)` expected time and
`O(n)` expected space bounds in the model with unit-cost access to
rational denominators and field embedding.

`SymbolicWall.compareEdgesAt_uniform` proves that all indexed wall
comparisons of a finite input agree with every sufficiently small positive
shear. The comparison uses a constant number of field operations and handles
horizontal input edges and equal hits. The general driver uses the concrete
shear described above.

The reused final program splits the selected cells into monotone pieces
and triangulates them using the original vertex IDs. [Barish’s Lean development](https://github.com/RBarish-UTokyo/LinearTimeTriangulation-ChazelleAlgorithm-Lean4)

## IEEE binary64 execution

`Seidel.IEEE.Binary64.triangulateNative` takes native `Float` vertices and
a bounded-index draw function. The raw-word entry point
`Seidel.IEEE.Binary64.triangulate` uses the same guarded path. The prepared
entry points accept an input from `prepareSweep` or `prepareInput`.
Masking signed-zero aliases and checking duplicate locations use two
`UInt64` words per vertex. The stable radix order uses those two words
to order the vertex IDs lexicographically by `(y, x)`.

Preparation tries the original heights and a fixed sequence of positive
binary64 shears. It accepts a candidate only when adjacent height intervals
are strictly separated in the original lexicographic order. This realizes
horizontal edges and repeated heights without changing any strict input
height ordering. A run returns `none` if no candidate separates every
pair, if its input fails validation, or if construction or triangulation
encounters an unresolved comparison. For example, the rectangle succeeds
for all 24 orders, while the smallest-subnormal square is declined.

The phased map stores original indices for all vertices, supports and
links. Directional history lookup, threading and link repair use the
interval predicates. Exact endpoint and support identities are handled by
index. The same interval arithmetic executes the final program on the
enclosed sweep coordinates. The native geometry uses binary64 and
fixed-width word operations throughout this path.

`Interval.nativeContract` proves the interval bounds against the pinned
Lean binary64 model. `prepareSweep_sound` proves that the guarded input
represents an exact affine shear, with the same vertex IDs and the certified
lexicographic height order. `GuardedMap.build_refines` proves that every
completed map for a simple polygon and an edge permutation agrees with the
exact indexed sweep of that order, including its history and neighbor links.
`triangulatePreparedOrder_correct` proves that every successful prepared
run in a valid order triangulates the original simple polygon.
`triangulateNative_correct` and `triangulate_correct` give the same
guarantee for every successful shuffle outcome on native and raw-word
inputs respectively. Each result contains exactly `n - 2` nondegenerate
triangles on the original vertex IDs, with closed coverage, disjoint
interiors, and conforming intersections.

`Seidel.IEEE.Binary64.locateFirstNative` handles singleton queries with the
same interval policy. `locateFirst` is its raw-word equivalent.
`locateFirstNative_correct` and `locateFirst_correct` prove that an accepted
cell contains the query in the exact open-cell geometry. Boundary queries
and unresolved predicates return `none`.

The opt-in `Seidel.IEEE.PolygonExact` and `Seidel.IEEE.FirstInsertionExact`
modules retain the exact comparison implementations for regression checks.
`triangulatePreparedExact_order_correct` and `triangulateNativeExact_correct`
cover every permutation and shuffle outcome on simple finite inputs,
including repeated heights, horizontal edges, straight angles, signed zeros
and subnormals. Run their examples with
`nix develop --command lake build +Seidel.IEEE.ExamplesExact`.
The division-free reference also supplies the Zig regression fixtures.

### Polygon domains with holes

`Seidel.IEEE.Binary64.triangulateDomain` takes a `PolygonRings` with one
outer ring and a list of hole rings. `triangulateDomainOrder` accepts an
explicit edge permutation for reproducibility. Each ring may use either
winding. Supply each ring without a duplicate closing vertex. The
correctness hypothesis requires simple rings and pairwise disjoint closed
holes strictly inside the outer ring. All original vertex IDs are
concatenated in input order with the outer ring first.

`GuardedDomain.buildDomainPhasedMap_correct` relates a successful phased
map to exact root-search replay of the same edge order. The output stage splits
interior trapezoids into monotone pieces and checks triangle orientation
and directed edge incidence. `triangulateDomainOrder_correct` and
`triangulateDomain_correct` prove that a successful run returns exactly
`n + 2h - 2` nondegenerate triangles, where `n` counts all vertices and
`h` counts holes. They cover the closed domain, including its ring
boundaries, with disjoint interiors and conforming intersections. An
unresolved binary64 decision can still cause the driver to return `none`.

The first chunk starts at the root. Its size is `floor(n / floor(log2 n))`.
Later chunks use Seidel's logarithmic phase schedule and refresh endpoint
hints by tracing each ring. A ring with an inserted edge starts at that
edge's wall. An untouched ring resumes the same directional query from its
previous sink, so the searches across all phases charge one accumulated DAG
path per ring. [Seidel's Theorem 3](https://www.ibr.cs.tu-bs.de/courses/ws2223/ag/papers/seidel-trapezoidal.pdf#page=12)

`GuardedDomain.randomized_domainMapWork_le` bounds the expected map work
over the uniform shuffle of a fixed, valid, prepared domain by
`140(n+1)(logStar2(n)+1) + 12(h+1)(1+ln n)`. The abstract counters charge
endpoint decisions, traced and inserted rows, history slots, and the linear
boundary scan per phase. The seed term covers one query per ring even when
the ring stays untouched for several phases. These are operation counts in
the geometric RAM model. The output stage uses bounded wall buckets and
word-radix incidence checks. `MeshCheck.incidence_classifications_le` bounds
the latter by 128 bit classifications per directed edge occurrence.

## Cost model

The search counter charges one decision per visited internal history node.
The direct backward proof uses a uniform upper bound of three decisions for
each of the at most four last edges that can change the open cell. This gives
the constant `12` in the harmonic search bound. At a horizontal tie, the
upper branch agrees with a sufficiently short ray pointing upwards. For the
conditional endpoint bound, the next edge is fixed and the order among its
predecessors is uniform. This permits the queried vertices to depend on which
edge comes next.

The weighted root bound charges each decision, threaded row, and insertion
a fixed amount. One history decision reads a node and evaluates a
constant-size predicate. A terminal sink read belongs to the per-edge
charge because each edge makes at most two endpoint searches. Cut repairs
inspect bounded neighbor lists, including the intermediate lists while
links change. The source model counts exact field arithmetic, word
arithmetic and array accesses, list visits, and one operation per bounded
uniform draw. Arrays are in-place with amortized constant-cost pushes.
Lean’s runtime array copying, memory management, and rational bit complexity
are outside this cost model.

Phase setup records two directional hints per missing edge. The boundary
pass skips inserted edges. At an inserted vertex it seeds a missing edge
from the wall-origin bucket, including wedges of zero width at the vertex.
At a free vertex the preceding missing edge supplies the cell directly.
The shuffle charges one primitive operation for each bounded uniform draw.

The charged solver uses a fixed word/field RAM tariff. Each internal
decision, insertion row, and read-only trace row allows 64 operations.
Each refresh slot allows 512 operations for collecting wall events and
testing anchor candidates. Each phase reserves 64 operations per input
vertex for enumeration, flags, and hint setup. The one-time allowance is
256 operations per vertex plus one extra vertex for setup, shuffling,
and terminal reads. Table extraction reserves 128 operations per history
slot, and the checked final-stage RAM program reserves `10000 * (n + 1)`
instructions. The local cut and split charges are added separately. The
space charge includes the phase and cut scratch buffers, the indexed map,
and the extraction and final-stage workspace. Collecting the observations
is instrumentation of the source program.
