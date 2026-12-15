# Independent audits of the logical implications

The project proves the obstruction in two steps. It derives a contradiction from a planar cover and the equality `Negami.Concrete.allChecks = true`. Separately it establishes that equality by evaluating a fixed, finite set of tests. [This script](check.py) checks the **first step**. The [full replay](../check.py) includes both.

## Statements

| Exported theorem | Conclusion under the numerical hypothesis |
| --- | --- |
| [Negami.no_cover_of_checks](../graph/Reduction.lean) | No finite planar cover in the rotation-system formulation |
| [Negami.Plane.no_embedding_of_checks](../real/PartiteReduction.lean) | No continuous injection of the geometric realization of a finite cover into the real plane |

Both logs print the theorem that the external checker read. For the geometric theorem, `Parts` in [Multipartite](../real/Multipartite.lean) gives the part sizes 1, 2, 2 and 2. The projection must be surjective and map each neighborhood bijectively onto the neighborhood of its image. The domain `space G` is the [union of the standard basis vectors and the segments for adjacent pairs](../real/Realization.lean).

## Run from the formal directory

Use Python 3 and the official Lean 4.36.0 release. The recorded toolchain contains `leanexport` 3.1.0, Nanoda 0.4.17 (`nanoda_bin`) and `leanchecker-paranoid` from Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The script prints the Lean version and the SHA-256 of each executable. Binary hashes vary by platform.

For the [rotation audit](replay.log), choose a new directory to hold the build.

~~~sh
python3 -B check.py --logic --keep build-rotation
python3 -B independent/check.py --build build-rotation/formal/.build
~~~

For the [geometric audit](plane.log), first obtain the [Mathlib checkout and cache](../README.md). A geometric build also supplies all modules needed for the rotation audit.

~~~sh
python3 -B check.py --logic --mathlib ../mathlib4 --keep build-plane
python3 -B independent/check.py --build build-plane/formal/.build --mathlib ../mathlib4
~~~

Either command for the audit can reuse a corresponding full build created with `--keep`. The script creates a temporary directory for the export and Nanoda configuration, then removes it. To run only the independent Rust checker, add `--nanoda-only` to the audit command.

## What the audit checks

1. `leanexport` selects the specified theorem and the definitions and proofs on which it depends. The script checks the name, the list of axioms and the two embedded data literals. The SHA-256 values cover the ASCII catalog and the decoded payment table.
2. Nanoda typechecks the exported declarations with an explicit allowlist of `propext`, `Classical.choice` and `Quot.sound`. Its natural-number and string literal extensions are enabled. The printed theorem omits the proof body for brevity. The typechecker checks that body.
3. `leanchecker-paranoid --from-export` replays the same export through Lean's kernel. Neither checker loads the compiled numerical search library.

The numerical assertion remains a hypothesis in both exports. These audits leave the correctness of the native compiler and the interpretation of the graph definitions to the reader. See [the main instructions](../README.md) for ways to check the numerical assertion.
