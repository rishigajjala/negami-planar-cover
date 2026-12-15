# The finite planar cover obstruction in Lean

The target is **Theorem 2** of the manuscript. It excludes a finite planar cover of the complete multipartite graph with part sizes 1, 2, 2 and 2. There is no upper bound on the number of sheets. The implication for general base graphs uses the published reduction cited in the manuscript. That implication is outside this Lean development.

## Two ways to read the statement

* [K1222.lean](real/K1222.lean) states the result using Mathlib's `SimpleGraph`, `completeMultipartiteGraph` and `Set.BijOn`. The projection is surjective and induces a bijection on each neighborhood. [Parts](real/Multipartite.lean) gives the four part sizes. The theorem `Negami.Plane.no_curve_cover` excludes a [drawing by continuous curves](real/PlaneGraph.lean). The theorem `Negami.Plane.no_embedding` excludes every continuous injection of the [geometric realization](real/Realization.lean) into ℝ².
* [NoPlanarCover.lean](graph/NoPlanarCover.lean) proves `Negami.no_planar_cover` using Lean's standard library. The [definitions](graph/Graph.lean) use cyclic orders at vertices and count face circuits by rotating and reversing a dart. The stronger result `Negami.cover_euler_bound` says that in **every** rotation of a finite cover, the number of vertices plus the number of face circuits is at most the number of edges.

The real-plane proof derives the rotation and its positive Euler characteristic directly from a drawing. It allows disconnected graphs, and imposes no differentiability or piecewise linearity condition on the curves. [Guide to the argument](PROOF.md).

## Replay with Lean 4.36.0

Use Python 3.9 or later with `lzma` and an Elan installation of `leanprover/lean4:v4.36.0`, including `leanc`. Each command below starts in this directory. The script creates an empty directory, generates the candidate data from [the catalog generator](../colors/catalog.py) and [the compressed charges](../colors/charges.xz), and builds from source. It runs one Lean thread at low priority and treats warnings as errors.

For the combinatorial version run

~~~sh
python3 -B check.py
~~~

For the real-plane and combinatorial versions together, use a checkout of Mathlib at [v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). These commands use a separate directory for Mathlib and its precompiled dependencies from the Mathlib cache. The replay loads those files directly. To avoid using cached Mathlib modules, rebuild the required modules and their dependencies from the pinned sources. The separate export audits check the loaded declarations. They cannot confirm that the compiled modules came from a particular checkout.

~~~sh
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4
(
  cd ../mathlib4
  lake exe cache get \
    Mathlib/Basic/Real/Basic.lean \
    Mathlib/Combinatorics/SimpleGraph/Maps.lean \
    Mathlib/Data/Fintype/Basic.lean \
    Mathlib/Tactic/FieldSimp.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/Ring.lean \
    Mathlib/Analysis/Normed/Module/Convex.lean Mathlib/Analysis/Convex/Topology.lean \
    Mathlib/Topology/Connected/PathConnected.lean \
    Mathlib/Topology/MetricSpace/HausdorffDistance.lean \
    Mathlib/Topology/Order/Compact.lean Mathlib/Topology/Separation/Regular.lean \
    Mathlib/Topology/UnitInterval.lean
)
python3 -B check.py --mathlib ../mathlib4
~~~

Both versions include the large numerical evaluations. Allow several hours and several gigabytes of memory. Keep the emitted C, object files and Lean modules by passing `--keep` followed by a directory that does not yet exist. A run with `--logic` stops after checking the conditional theorems and their dependencies. It explicitly leaves the numerical assertion open.

## Comparing builds

The `Input SHA-256` line covers all Lean modules used by the selected target, the Lean toolchain file, the two input generators and the compressed table. For each file, in increasing order of repository path, the digest receives the UTF-8 path, one zero byte and the raw SHA-256 digest of its contents. This value differs between the four builds. The replay script reports its own SHA-256 separately.

For the geometric build, compare the reported Mathlib revision with `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This records the checkout's commit when available. It cannot detect local edits or guarantee the provenance of a cached compiled module. The input digest excludes Mathlib and the compiler. The log also records the Lean version and, for native evaluations, the C compiler version.

## What a successful run certifies

1. [The numerical assertion](graph/NoModel.lean) is a single closed Boolean expression called `Negami.Concrete.allChecks`. The proof of [the implication for rotation systems](graph/Reduction.lean) and [the implication for the real plane](real/PartiteReduction.lean) uses only `propext`, `Classical.choice` and `Quot.sound`. [The independent audits](independent/README.md) export both implications and recheck each with Nanoda and Lean's paranoid checker. The [rotation log](independent/replay.log) covers 9,937 declarations. The [geometric log](independent/plane.log) covers 22,924 declarations.
2. Lean evaluates 17 closed propositions by `native_decide`. For each successful evaluation of a proposition `P`, Lean introduces an axiom of type `decide P = true`. This step trusts the Lean compiler, its runtime and the native toolchain. The numerical tests use natural numbers and integers. The implementations are written in Lean. Neither C++ verifier participates in these evaluations. The Python generator supplies data. All required properties of those data are checked in Lean.
3. [AuditFull](graph/AuditFull.lean) inspects the final theorem's axiom dependencies. It matches each of the 17 additional dependencies to the exact type of the corresponding evaluation. [AuditPlane](real/AuditPlane.lean) checks that the real-plane theorems have precisely the same additional dependencies. These audits check which assertions were used and their exact types. They do not independently evaluate them. Neither audit is imported into the proof.
4. The theorem `Negami.verified` supplies the numerical assertion to both implications. See the [theorem and axiom audit](runs/assembly.log) for the final declarations. A full replay must reach the final success line. A successful `--logic` run alone is insufficient.

The proof contains no admitted lemmas or manually declared axioms. Its 17 generated evaluation axioms make the argument computer-assisted. [Two C++ programs](../README.md) separately check the inequalities in the paper using the same integer table.
