# Erdős #195 in Lean 4 — verified partial results

**No numerical resolution is claimed.** [Erdos195.lean](Erdos195.lean)
imports the entire development and quotes the open theorem header as a
target, not as a declaration. There is no placeholder value for the
answer. [FC.lean](Erdos195/FC.lean) copies the three list-based predicate
definitions from the pinned Formal Conjectures source with attribution.
[Bounds.lean](Erdos195/Bounds.lean) proves

```lean
theorem three_or_four :
    (3 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}) ∨
    (4 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k})
```

in namespace `Erdos195`. See the [Wave 1 report](../../problems/erdos-195/RESULTS.md),
[Wave 2 synthesis](../../problems/erdos-195/wave2/RESULTS.md) and
[Wave 3 synthesis](../../problems/erdos-195/wave3/RESULTS.md) for precise statements and proofs.

**What remains open: 3 versus 4.** `Erdos195.three_iff_no_cross` reduces
answer 3 to the existence of two internally four-free ray rankings
without a crossing rectangle. Neither their existence nor a universal
rectangle obstruction is proved. In particular `Erdos195.Switch.sharp`
and `Erdos195.Switch.Ledge.sharp` give sharp frontiers for *additional*
local priority rules, not for arbitrary permutations.

## Wave 3: opposite demands and the missing rank inequalities

[Results and proof map](../../problems/erdos-195/wave3/RESULTS.md) ·
[Wave 3 imports](Erdos195/Wave3.lean) ·
[Construction tests](../../problems/erdos-195/wave3/dispatch.md)

**3 versus 4 remains open after Wave 3.** For opposite pushes
$B(j)\to A(x)$ and $A(i)\to B(y)$, a crossing requires both
$A(x)\le A(i)$ and $B(y)\le B(j)$. The new results couple the two
directions but do not force both inequalities for arbitrary clean rays.

| Lean entry points (in `Erdos195`) | What is proved |
|---|---|
| [Winch.mass](Erdos195/WinchMass.lean), [Winch.braid](Erdos195/WinchBraid.lean) | Independent cuts covering the first $100N$ sites per ray, $N\ge21$, yield at least $24N^2$ pairs of opposite direct pushes. An angular push can be continued alternately at growing steps, using the previous target rank. |
| [Torque.stitch](Erdos195/TorqueTransfer.lean), [Torque.rectangle](Erdos195/TorqueRectangle.lean) | At sealed cuts, absence of a crossing forces opposed switches of equal exact 2-adic valuation on an extremal old triple. They can use different splits. A further switch must cross the original split. |
| [Ripple.crossing](Erdos195/RippleCross.lean), [Spiral.crossing](Erdos195/SpiralCross.lean) | Too few failures of the two pivot tests force a crossing inside finite boxes. Spiral covers every odd diameter; Ripple gives a stronger bound under a doubling-orbit hypothesis. |
| [Rivet.reschedule](Erdos195/RivetChains.lean), [Rivet.thin_reschedule](Erdos195/RivetGrid.lean) | Preserving the two internal tail orders of the island chains or thin remixes cannot eliminate all fours, regardless of interleaving. |
| [Loom.no_cross_iff](Erdos195/LoomComplete.lean), [Reel.Seeded.obstruction](Erdos195/ReelSpine.lean) | An equivalent live-shuffle formulation, and an obstruction to signed binary first pairs with arbitrary directions shared by depth. The hypothesis on first pairs is essential to the stated scope. |

## Wave 2: necessary conditions for general rankings

[Results and proof map](../../problems/erdos-195/wave2/RESULTS.md) ·
[Diagnostic searches](../../problems/erdos-195/wave2/probes.md) ·
[Wave 1 baseline](../../problems/erdos-195/RESULTS.md)

**3 versus 4 remains open after Wave 2.** These theorems use neither of
the switched-priority hypotheses. In particular, `Wharf.board` and
`Foam.valleys` already apply to injective `NoCross` rays without internal
four-avoidance. A forced inversion or one direction of a mixed demand
does not by itself give a forbidden rectangle.

| Lean entry points (in `Erdos195`) | What is proved |
|---|---|
| [Wharf.inversions](Erdos195/WharfOrderType.lean), [Wharf.fleet](Erdos195/WharfFleet.lean) | Every prefix of size $N$ forces at least $10\lfloor N/80\rfloor^2$ distinct inversions between unvisited sites, each with two visited anchors. Separately, $\lfloor N/116\rfloor$ disjoint six-site witnesses have distinct steps. |
| [Foam.valleys](Erdos195/FoamBunch.lean), [Foam.square](Erdos195/FoamFleet.lean) | Synchronized mixed demands with a divergent reciprocal sum of common landing sites; long runs on an index-36 progression of anchors. |
| [Yard.ray](Erdos195/YardRay.lean), [Kite.rose](Erdos195/KiteRose.lean) | Reversals just above tripling on each ray; shrinking apertures on a common side for all meshes at a vertex. |
| [Jetty](Erdos195/JettyRays.lean), [Squall](Erdos195/SquallRays.lean) | Inward and outward triples at exponents strictly below $1/2$, with different guarantees on the odd factor, columns and deletions. |
| [Gale](Erdos195/GaleRays.lean), [Crest](Erdos195/CrestRays.lean) | Many monotone triples straddling every sufficiently late time cut, including disjoint triples of distinct steps. |

## Setup

* [lean-toolchain](lean-toolchain): `leanprover/lean4:v4.34.1`
  (`5045d0056413266e57c625dcd7c365b10e377c52`).
* [lakefile.toml](lakefile.toml): Mathlib `v4.34.1`
  (`d13f23b723b8a846827a245b89c10fc7d3f11612`).
  Keep [lake-manifest.json](lake-manifest.json) for the transitive pins.
* No external solver or scripts are needed to verify the theorems.
  Solvers were used to **discover** finite proofs and example orders.
  The generated proofs prove their hypotheses and implications in Lean;
  finite witness checks use kernel reduction, not native evaluation.

From a new checkout with Elan:

```sh
cd lean/erdos-195
export LEAN_NUM_THREADS=6
lake env lean --version
lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' Erdos195/*.lean | sort -u)
lake build
lake env lean CheckAxioms.lean
lake env leanchecker --fresh Erdos195
```

The cache invocation selects every direct Mathlib import and its
dependencies. Stop if that download is incomplete; the procedure does
not rely on compiling Mathlib from source. For a fresh project rebuild
in an already populated checkout, move the **local** `.lake/build`
directory aside before `lake build`, retaining the pinned package caches.
For instance, in this package:

```sh
if test -d .lake/build; then
  backup=$(mktemp -d .lake/local-build.XXXXXXXX)
  mv .lake/build "$backup/old"
fi
```

## Verification record

### Wave 3 — current library

The [inventory](verification/wave3/inventory.txt) records 129 additions:
128 components and [Wave3.lean](Erdos195/Wave3.lean). All 1,154 prior
component files match `50b37df` byte for byte. The original aggregate
has one added import, `import Erdos195.Wave3`. All 1,284 library modules
are reachable from [Erdos195.lean](Erdos195.lean).

The [toolchain and dependency pins](verification/wave3/toolchain.txt)
are unchanged. Verification used the existing Mathlib cache and
`LEAN_NUM_THREADS=3`. The archive records combined output, elapsed time
and exit status.

| Command | Result | Transcript |
|---|---|---|
| `lake build` | Exit 0, 4,618 jobs | [build](verification/wave3/build.txt) |
| `lake env lean CheckAxioms.lean` | Exit 0, 145,724 declarations in 1,284 modules | [axioms](verification/wave3/axioms.txt) |
| `lake env leanchecker --fresh Erdos195` | Exit 0, silent in 12m23.446s | [replay](verification/wave3/leanchecker.txt) |

[CheckAxioms.lean](CheckAxioms.lean) retains the 1,123 prior headlines
and adds 130. The whole-library check found exactly
`[propext, Classical.choice, Quot.sound]`. All three commands completed
without warnings or errors. The source scan found no
`sorry`, `admit` or `native_decide` tokens. The six optional certificate
generators reproduced the checked-in proofs. All four finite-predecessor
policies failed the [radius-1,024 audit](verification/wave3/diagnostics.txt);
none gives a four-free enumeration.

### Wave 2 — historical record at `50b37df`

The [inventory](verification/wave2/inventory.txt) checks that the original
615 module paths at `b501fb4` are present and all **540 new modules** are
reachable from [Erdos195.lean](Erdos195.lean). The baseline is extended, not
byte-identical: ten existing component files expose or generalize shared
lemmas. All 319 prior headline checks are retained.

The [pinned toolchain](verification/wave2/toolchain.txt) and Mathlib
dependency are unchanged. This run used the existing package and Mathlib
caches with `LEAN_NUM_THREADS=5`. The logs include the invocation, combined
output, elapsed time and exit status.

| Command | Result | Transcript |
|---|---|---|
| `lake build` | Exit 0, 3,542 jobs | [build](verification/wave2/build.txt) |
| `lake env lean CheckAxioms.lean` | Exit 0, 142,928 declarations from 1,155 modules | [axioms](verification/wave2/axioms.txt) |
| `lake env leanchecker --fresh Erdos195` | Exit 0, silent in 9m18.968s | [replay](verification/wave2/leanchecker.txt) |

[CheckAxioms.lean](CheckAxioms.lean) prints 1,123 distinct headlines
(804 new) and independently checks **every** local declaration in the
import closure. The union is exactly `[propext, Classical.choice, Quot.sound]`.
Of the headlines, 1,063 use all three, 49 use `[propext, Quot.sound]`,
nine use only `[propext]` and two use none. The source scan found no
`sorry`, `admit` or `native_decide` tokens. None of the three verification
commands emitted warnings or errors. The diagnostic searches are not proof
dependencies.

### Wave 1 — historical record at `b501fb4`

The following counts, times and expanded output describe the original
[Wave 1 archive](https://doi.org/10.5281/zenodo.25447486), not a second
description of the current build.

A fresh local build was run with the previous package-local build
directory moved aside; all three commands exited 0. The axiom audit covered
**132,558 declarations from 615 modules**; their axiom union was
`[propext, Classical.choice, Quot.sound]`. No warning or error
lines were emitted. The full unedited build output, including per-module
timings, is [verification/build.txt](verification/build.txt).
The last two lines were:

```text
✔ [3001/3002] Built Erdos195 (1.1s)
Build completed successfully (3002 jobs).
```

At that revision [CheckAxioms.lean](CheckAxioms.lean) printed the dependencies
of 319 headline results. It then used `Lean.collectAxioms` on **every**
declaration of every imported `Erdos195` module, not just public names or
a selected namespace. It rejected missing declarations and dependencies
outside the three standard axioms. The [full output](verification/axioms.txt)
records each of those results and the final module-wide count. Of the
319 headline results, 305 use the full whitelist, 13 use only
`[propext, Quot.sound]`, and one uses no axioms. The transcript follows:

<details>
<summary>All 319 headline results and the module-wide audit</summary>

```text
'Erdos195.fourFree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.three_or_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.three_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.four_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.binary_tail_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.sharp_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.sharp_swap_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.sharp_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.sharp_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.packet_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.eventually_no_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.eventually_no_triple_free_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.local_ray_triples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.exposed_rectangles' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.parallel_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.directional_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.near_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.outward_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.short_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.fixed_inward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.fixed_outward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.half_line_bands' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.island_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.gauge_exceptions' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.mantissa_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.power_four_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.radix_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.three_iff_no_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Hinge.sharp_hinge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Hinge.weak_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Hinge.rare' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.CutBand.eightfold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Hinge.Octave.resilient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.escape_or_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.escape_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.directional_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.ordinary_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.directional_nonordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Album.permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.directional_limits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.prescribed_fibres' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.half_fibres' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Fibre.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.prescribed_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.sieved_islands' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Sieve.outward_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Sieve.levels_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Sieve.harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Travel.grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Travel.Grid.few' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Travel.superlinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Runs.growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Runs.rare' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Runs.rare_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.all_or_many' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.frequent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.frequent_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.logarithmic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Climb.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Event.Moves.signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.power' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.epoch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.weak_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.visits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Peak.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Peak.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Strip.layers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Strip.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Strip.robust_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Strip.dense' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Strip.packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.Ladder.model' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.stencil' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.finite_stencil' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.clusters' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.Carry.periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.Carry.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.three_deadlines' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.four_deadlines' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.sample_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.generator_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.overload' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Prism.no_full_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Endpoint.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Endpoint.forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Endpoint.one_or_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Endpoint.lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Endpoint.octave' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Endpoint.ray' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Endpoint.abundant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.Binary.refines' depends on axioms: [propext, Quot.sound]
'Erdos195.Palette.test_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.packets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.probes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.priority_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.tube' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.trains' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.Tip.form' depends on axioms: [propext, Quot.sound]
'Erdos195.Palette.Cone.stair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.Cone.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.sharp_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Pivot.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Pivot.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Pivot.stencil' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Pivot.unforked_of_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Pivot.outliers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Pivot.harvest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Pivot.Orchard.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Pivot.Fork.alternates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Pivot.halo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Pivot.lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Rotor.Sheet.impossible' depends on axioms: [propext, Quot.sound]
'Erdos195.Rotor.attract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Rotor.Ternary.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Rotor.spray' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Rotor.lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Rotor.one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.Wide.escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Palette.Wide.ramp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Shortcut.Frame.impossible' depends on axioms: [propext, Quot.sound]
'Erdos195.Shortcut.square' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Climb.Slow.square' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Shortcut.maximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Shortcut.cost_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Shortcut.path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Shortcut.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Event.Moves.walk' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Event.Moves.stripe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Event.Moves.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Event.Moves.distribution' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Event.Moves.cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Event.Moves.signed_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.perfect_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.cube_sample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.cube_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.cube_visits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.cubic_sample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.cubic_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Mirror.cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.Budget.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.Budget.long' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.Budget.inner' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.Budget.opposed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.Budget.oriented' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.Budget.single' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.Seat.blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.no_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.no_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.Budget.outlier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.trio' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Beacon.dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stack.scarce' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stack.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stack.Tower.Phase.renew' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stack.Tower.blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stack.startup' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stack.sheets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stack.cylinder' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stack.flanks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stack.no_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stack.no_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stack.mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.wellFounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.close' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.reflection_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.thin_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.small_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.burst_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.construct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.Profile.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.Aligned.wave' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.Aligned.many' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.Aligned.four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Harbour.aligned_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Line.splice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Direction.Window.continue_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Direction.Tunnel.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Direction.Tunnel.chord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Direction.Tunnel.reverse_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Corner.Stage.trade' depends on axioms: [propext, Quot.sound]
'Erdos195.Corner.Stage.force' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Direction.Loaded.signal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Direction.Loaded.deck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Direction.Deck.returning' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Direction.Deck.enter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Direction.Deck.far' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Direction.Deck.far_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Corner.Watch.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Corner.Stage.sharp_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Corner.Build.digits' depends on axioms: [propext, Quot.sound]
'Erdos195.Corner.Build.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Corner.sharp_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Corner.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Corner.perfect_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Corner.Stage.spray' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Corner.Stage.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Arm.Frame.collision' depends on axioms: [propext, Quot.sound]
'Erdos195.Arm.Frame.grid_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Arm.Frame.sharp_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Arm.Build.Setup.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Arm.sharp_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Arm.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Arm.forward_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Arm.Frame.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Drum.Spaced.double' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Drum.Spaced.contract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Drum.Spaced.rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Drum.Spaced.must_pulse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Drum.Pulse.escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Drum.close' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Drum.nearby' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Drum.patterns' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Drum.lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Drum.Pentagon.centers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Drum.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Multiplier.noFrame' does not depend on any axioms
'Erdos195.Multiplier.Window.inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Multiplier.centred' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Multiplier.root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Multiplier.recurrent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.period' depends on axioms: [propext, Quot.sound]
'Erdos195.Stretch.step' depends on axioms: [propext, Quot.sound]
'Erdos195.Stretch.price' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.universal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.superquadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.beyond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.Tree.safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.Tree.free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.Tree.translates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.Tree.minimax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.Tree.packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.Tree.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Stretch.Tree.covering' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Tide.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Tide.Rule.row' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Tide.Rule.octave' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Tide.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Tide.harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Tide.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Tide.harvest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Tide.lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Tide.lattice_pack' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Tide.natural' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Direction.tier_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Flood.divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Flood.burst' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Flood.general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Flood.ray' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Flood.lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Flood.natural' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.payment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.row' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.local_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.oscillation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.variation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.travel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.trail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.line' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.deadlines' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.scan' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.powers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.superpowers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.sparse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.plateau' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.delayed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.frequent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Wake.natural' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Lane.double' depends on axioms: [propext, Quot.sound]
'Erdos195.Switch.Lane.charge' depends on axioms: [propext, Quot.sound]
'Erdos195.Switch.Loose.middle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Loose.boost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Loose.wing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Loose.blocked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Loose.shorter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Uniform.nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.single' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.corner' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.relaxed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.strip' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.critical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Sweep.bill' depends on axioms: [propext, Quot.sound]
'Erdos195.Switch.Ledge.Bill.sweep' depends on axioms: [propext, Quot.sound]
'Erdos195.Switch.Ledge.Screen.seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Screen.eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Screen.nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Screen.square' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Bare.loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Bare.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Mask.centre' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Mask.first' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Mask.second' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Mask.third' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Mask.fourth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.Mask.draw' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.relaxed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.Switch.Ledge.symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 132558 declarations from 615 modules; union: [propext, Classical.choice, Quot.sound]
```

</details>

`lake env leanchecker --fresh Erdos195`: **PASS (exit 0)**.
The exact combined stdout and stderr were **empty (0 bytes)**. The
checker did not print a success banner. Recorded UTC start/end times:

| Command | Start on 2026-12-20 | End | Exit |
|---|---:|---:|---:|
| `lake build` | 10:05:24 | 10:09:17 | 0 |
| `lake env lean CheckAxioms.lean` | 10:09:17 | 10:09:19 | 0 |
| `lake env leanchecker --fresh Erdos195` | 10:09:19 | 10:18:09 | 0 |

## Reading guide

The table below covers Wave 1. See the [Wave 2 proof map](../../problems/erdos-195/wave2/RESULTS.md#proof-map)
for the subsequent arguments.

| Starting module | What to look for |
|---|---|
| [Multiplier](Erdos195/Multiplier.lean), [MultiplierFrame](Erdos195/MultiplierFrame.lean), [MultiplierReplay](Erdos195/MultiplierReplay.lean) | Six forced comparison changes as alternatives; one fixed inversion pattern recurs in every multiplicative cone. |
| [StretchFree](Erdos195/StretchFree.lean), [StretchPacking](Erdos195/StretchPacking.lean), [StretchUpper](Erdos195/StretchUpper.lean) | Arbitrary ternary fronts, exact moving-window law, and upper and lower bounds for local extrema. |
| [FC](Erdos195/FC.lean), [Bounds](Erdos195/Bounds.lean) | The exact list predicate, two-sided closure, reindexing and numerical alternatives. |
| [Criterion](Erdos195/Criterion.lean), [Sharp](Erdos195/Sharp.lean), [SwapSharp](Erdos195/SwapSharp.lean) | Exact binary-tail test and the distinct radius thresholds 57 and 37. |
| [DrumPattern](Erdos195/DrumPattern.lean), [DrumSharp](Erdos195/DrumSharp.lean) | [Two turns within three steps](../../problems/erdos-195/drum.md), fixed-anchor doubling, contraction to a common subline and sharp threshold for arbitrary orders. |
| [ArmSharp](Erdos195/ArmSharp.lean), [ArmMass](Erdos195/ArmMass.lean) | [Exact one-third threshold](../../problems/erdos-195/arm.md) for a single priority bit, including long chords and a robust lower bound. |
| [CornerSharp](Erdos195/CornerSharp.lean), [CornerMass](Erdos195/CornerMass.lean) | [Exact seven/nine threshold](../../problems/erdos-195/corner.md) for alternating blocks, constructive converse and quadratic supersaturation with deletion. |
| [TunnelChord](Erdos195/TunnelChord.lean), [DeckFar](Erdos195/DeckFar.lean) | [Constant-cost directional transport](../../problems/erdos-195/tunnel.md), with no endpoint margin under the repeated-bit condition on a loaded interval. |
| [HarbourLaw](Erdos195/HarbourLaw.lean), [HarbourThreshold](Erdos195/HarbourThreshold.lean) | [Outward-only fours and the exact third-term series test](../../problems/erdos-195/harbour.md) for aligned blocks; sharp reflection-closure criteria on active levels. |
| [SwitchSharp](Erdos195/SwitchSharp.lean), [LedgeSharp](Erdos195/LedgeSharp.lean) | [Two exact coverage frontiers](../../problems/erdos-195/switch.md): chronological rails at mixed nodes and order-free same-ray payments. |
| [Wake](Erdos195/Wake.lean), [WakeNat](Erdos195/WakeNat.lean), [WakePlateau](Erdos195/WakePlateau.lean) | [Many triples on one dyadic line or rank escape](../../problems/erdos-195/wake.md); uniform variation and simultaneous plateaux for finite lists. |
| [Tide](Erdos195/Tide.lean), [TideNat](Erdos195/TideNat.lean), [Flood](Erdos195/Flood.lean), [FloodNat](Erdos195/FloodNat.lean) | [Adaptive divergence laws](../../problems/erdos-195/tide.md) for dyadic turns and for seven-level directional pressure; disjoint common-step packings on one ray. |
| [BeaconTriple](Erdos195/BeaconTriple.lean), [BeaconMixed](Erdos195/BeaconMixed.lean) | [Three edge-disjoint monotone triples on one progression line](../../problems/erdos-195/beacon.md), the dyadic line-budget dichotomy and incompatible direction rules. |
| [StackGrid](Erdos195/StackGrid.lean), [StackShell](Erdos195/StackShell.lean), [StackDelete](Erdos195/StackDelete.lean) | [Full wrong-way grids](../../problems/erdos-195/stack.md), simultaneous narrow shells and resistance to arbitrary bounded deletion. |
| [ParallelSteps](Erdos195/ParallelSteps.lean), [LocalTail](Erdos195/LocalTail.lean) | Obstructions to cofinal completion strategies and quantitative consequences. |
| [Radial](Erdos195/Radial.lean), [HingeDensity](Erdos195/HingeDensity.lean), [OctaveFan](Erdos195/OctaveFan.lean) | Sharp radius-40 inversion, prefix discrepancy, parallel fours forced at eightfold seams. |
| [Rotor](Erdos195/Rotor.lean), [RotorPin](Erdos195/RotorPin.lean), [RotorSpray](Erdos195/RotorSpray.lean), [RotorPalette](Erdos195/RotorPalette.lean) | Perturbed ternary contraction, forced bounded-step inversion runs on every lattice and the wider priority law. |
| [PivotSharp](Erdos195/PivotSharp.lean), [PivotStencil](Erdos195/PivotStencil.lean), [PivotCommon](Erdos195/PivotCommon.lean), [PivotLattice](Erdos195/PivotLattice.lean) | Sharp two-lane model, forced common endpoints or a fivefold outlier price; consequences for folded tails on all lattices. |
| [PaletteLaw](Erdos195/PaletteLaw.lean), [PaletteTrain](Erdos195/PaletteTrain.lean), [PaletteCap](Erdos195/PaletteCap.lean) | Exact periodic priority classification on a ray; parallel inversions and staircase obstruction on the full line. |
| [EndpointForcing](Erdos195/EndpointForcing.lean), [EndpointSharp](Erdos195/EndpointSharp.lean), [EndpointRay](Erdos195/EndpointRay.lean) | Two short meshes, unit misses, sharp radius 23 and odd extension families on every ray. |
| [PrismDeadlines](Erdos195/PrismDeadlines.lean), [PrismBarrier](Erdos195/PrismBarrier.lean), [PrismLimit](Erdos195/PrismLimit.lean) | Exact compactness criterion with local sample and equation budgets; limit of the coordinate method. |
| [PeakTotal](Erdos195/PeakTotal.lean), [StripWindow](Erdos195/StripWindow.lean), [StripPacking](Erdos195/StripPacking.lean) | Unconditional quadratic counts of ordered triples in prefixes and moving windows, even after deleting centres. |
| [Shortcut](Erdos195/Shortcut.lean), [ShortcutProof](Erdos195/ShortcutProof.lean), [ShortcutPath](Erdos195/ShortcutPath.lean) | Weighted grid certificate, square-root gain, and paths covering the endpoint interval. |
| [EventStripe](Erdos195/EventStripe.lean), [EventHeavy](Erdos195/EventHeavy.lean), [MirrorCube](Erdos195/MirrorCube.lean) | [Two-thirds bounds](../../problems/erdos-195/shortcuts.md) for poor reflection centres by packing disjoint walks. |
| [MirrorFinite](Erdos195/MirrorFinite.lean), [MirrorLinear](Erdos195/MirrorLinear.lean), [MirrorMass](Erdos195/MirrorMass.lean), [MirrorPacking](Erdos195/MirrorPacking.lean) | Power bounds on exceptional centres, linear arm counts and simultaneous signed-residue tests under four-avoidance. |
| [CrossingVariation](Erdos195/CrossingVariation.lean), [RunLocalRare](Erdos195/RunLocalRare.lean) | Superlinear travel and a uniform bound on cuts with few arithmetic runs. |
| [FibreSpectrum](Erdos195/FibreSpectrum.lean) | Prescribed signed step fibres, two consecutive preference wins, joint half-line and odd-factor exclusions. |
| [SieveSpectrum](Erdos195/SieveSpectrum.lean), [SieveCriterion](Erdos195/SieveCriterion.lean), [SieveLevels](Erdos195/SieveLevels.lean) | Avoiding whole valuation levels, sharp saturation criterion and explicit harmonic example. |
| [HalfLine](Erdos195/HalfLine.lean), [Universal](Erdos195/Universal.lean), [RadixSpectrum](Erdos195/RadixSpectrum.lean) | Positive constructions on every integer: protected starts, thin exception sets, exact odd-part spectra. |
| [NearGrid](Erdos195/NearGrid.lean), [ShortNat](Erdos195/ShortNat.lean), [FixedInward](Erdos195/FixedInward.lean) | Short inward, outward and dyadic triples in hypothetical avoiding rankings. |
| [AlbumSignal](Erdos195/AlbumSignal.lean) | Exact classification of one-sided directional limits in the 2-adics. |
| [TwinRays](Erdos195/TwinRays.lean) and its imports | Reduction to two ray orders without a crossing pair of demands. |

The two mixed-node results and their independent checks can also
be reproduced directly from this package directory:

```sh
lake build Erdos195.SwitchSharp Erdos195.LedgeSharp
python3 -B ../../problems/erdos-195/switch.py
python3 -B ../../problems/erdos-195/ledge.py
```

The optional [diagnostic runner](../../problems/erdos-195/reproduce.py)
reconstructs the proof files in memory for byte comparison and runs all
the independent finite audits and synthesis experiments. Full certificate
reconstruction uses the bundled CaDiCaL and a C++20 compiler; these are
not needed to build or check the Lean package:

```sh
lake env python3 -B ../../problems/erdos-195/reproduce.py
```

In the archived Wave 1 run, **84 commands** passed: 65 audits, 16 certificate reconstructions
and three seed searches. See the [complete diagnostic output](../../problems/erdos-195/diagnostics.txt).
The kernel verification above is independent of these diagnostics.
