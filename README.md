# Negami's planar cover conjecture

This repository contains the integer certificate for Rishikesh Gajjala's proposed computer-assisted proof. The manuscript rules out a finite planar cover of the octahedron with an additional universal vertex. It reduces the argument for every number of sheets to bounds at the links, nodes and bounded faces of a plane map.

## Verify the calculation

Use a little-endian machine with a C++20 compiler, 32-bit C++ `int` and Python 3.9 or later with the standard `lzma` module. Allow a few gigabytes of memory and several minutes per run. From this directory run

```sh
python3 -B colors/verify.py
```

The [primary verifier](colors/verify.py) reconstructs the catalog, verifies the three SHA-256 digests, checks the local inequalities and runs the three face tests described in the manuscript. It returns zero on success and reports `All inequalities verified.` Compare the [output](colors/runs/replay.log) apart from the times.

For a separate check, run

```sh
python3 -B alternative/verify.py
```

The [alternative verifier](alternative/README.md) reconstructs the disks from incidences, explicitly sums every assignment at every node and splits the face tests into six cases. It returns zero on success and reports `All link, node and face inequalities verified.` See its [recorded run](alternative/verify.log).

Either command checks all numerical assertions needed for the proof. Both scripts compile and run in a temporary directory. They use only the [integer table](colors/charges.xz) and the supplied sources. They need no network access or numerical optimizer. Set `CXX` to a compiler executable if necessary.

## Lean proof of the graph obstruction

The [Lean project](formal/README.md) starts with a finite graph and a surjection onto Mathlib's complete multipartite graph with four parts of sizes 1, 2, 2 and 2. The map must induce a bijection on every neighborhood. [The two geometric theorems](formal/real/K1222.lean) exclude continuous plane drawings and continuous injections of the geometric realization. A [standard library version](formal/graph/NoPlanarCover.lean) excludes genus-zero rotations.

The [guide to the proof](formal/PROOF.md) separates the general implications from the numerical evaluations. A full replay uses Lean's native compiler to perform 17 closed tests. The command with `--logic` leaves their conjunction as a hypothesis. The extension from this graph to Negami's conjecture is the published reduction cited in the paper.

## What to compare

| Quantity | Result |
| --- | ---: |
| Rooted types of disks | 1,245 |
| Directed link records | 841,392 |
| Lists of colors | 25,069 |
| Colors | 35,230 |
| Link inequalities with specified colors | 1,086,557 |
| Node assignments including strip parameters | 2,349,036,154 |
| Node assignments over budget | **0** |
| Returns below the threshold with identity permutation for zero or one apex | **0** |
| Returns below the threshold passing the two-interval and count tests with identity permutation | **0** |

The [verification guide](VERIFICATION.md) specifies the ordering, data format, proof of the pruning rules, bounds on integer arithmetic and examples. The two programs share the same mathematical argument and were developed in the same AI-assisted project. Both check the finite inequalities. The geometric reduction from a cover to the plane map requires separate mathematical review.

## Additional checks

```sh
python3 -B colors/examples.py
python3 -B tests/check.py
python3 -B colors/verify.py --sanitize
```

The [examples](colors/runs/examples.log) include exact equalities and a closed walk that fails the permutation test. The [supplementary tests](tests/README.md) compare two constructions of the catalog, follow faces in synthetic maps and check the search against examples with known answers. The last two commands require a compiler with the undefined behavior sanitizer.

The [earlier version](earlier/README.md) uses a different table and more local variables. Its files also remain at [revision 5c2c8bf9d28f](https://github.com/rishigajjala/negami-planar-cover/tree/5c2c8bf9d28fb37c86fbf2fe4793c3ab87de274e). The two C++ checks use `colors/` and `alternative/`. The Lean replay uses `formal/` and two inputs in `colors/`.
