# Reading the proof

The proof has two inputs of very different sizes. A hypothetical cover may have any finite number of vertices. One fixed table supplies all numerical bounds. [Reduction.lean](graph/Reduction.lean) joins the arguments in a few lines.

## How a drawing gives a rotation

[PlaneGraph](real/PlaneGraph.lean) fixes the drawing convention. [Multipartite](real/Multipartite.lean) identifies the target with Mathlib's complete multipartite graph. The extra vertex is adjacent to all six labels. Two ordinary labels are adjacent exactly when they belong to different pairs among 01, 23 and 45.

The following steps prove the geometric implication directly.

1. [Realization](real/Realization.lean) places each vertex at its coordinate vector and joins adjacent vectors by segments. The support of an interior point of a segment consists of exactly its two endpoints. This converts a continuous injection of the graph into parametrized edges in the plane.
2. For every vertex, take a small closed disk disjoint from the other disks and every nonincident edge. Trim each edge from its last meeting with the first sphere to its next meeting with the second sphere. Join the ends radially to their centers. The [neighborhood argument](topology/README.md) constructs regions containing polygonal paths, with different regions meeting only at common endpoints.
3. [TravelCut](subdivision/TravelCut.lean) cuts a chain at its last contact with its first segment. Unless the region already contains the direct segment, the chain can be chosen to have one straight first piece and a shorter remainder that meets that piece only at the cut. [SplitRegions](real/SplitRegions.lean) turns the cut into a new vertex. [Straighten](subdivision/Straighten.lean) proves termination by decreasing the sum of the remaining segment bounds. This gives a straight drawing of a finite subdivision.
4. A [shear](real/Straight.lean) makes the horizontal coordinates of all vertices distinct. [Height](real/Height.lean) computes the height of each active segment along a vertical section. If two segments reverse strict vertical order, affine interpolation gives an intersection. [SectionSweep](slicing/SectionSweep.lean) shows that at each vertex a consecutive interval of the active edges can be replaced by its outgoing edges.
5. [SweepPositive](frontier/SweepPositive.lean) turns the sweep into a rotation of positive total Euler characteristic whenever the graph has an edge. [Suppression](subdivision/Suppression.lean) removes the inserted degree-two vertices. [SplitDarts](subdivision/SplitDarts.lean) retains the darts at the old vertices. [SplitVertex](subdivision/SplitVertex.lean) proves that the rotation at the new vertex is forced. [SplitRotation](subdivision/SplitRotation.lean) counts the change on deleting it. Each removal preserves the number of face circuits and decreases the numbers of edges and vertices by one. Thus a drawing of the cover would give a rotation of the original graph with more vertices and face circuits together than edges.

[ContinuousPlane](real/ContinuousPlane.lean) assembles the geometric steps. [GraphCover](graph/GraphCover.lean) turns the neighborhood bijections into permutations of the required lists of labels.

## How a rotation gives a weighted plane map

The [deletion proof](cover/README.md) uses permutations of darts. It counts the change in Euler characteristic when removing the apex stars, maximizes the number of unmarked triangles by changing the matching, and extracts a peripheral component with at most one exceptional face. On every bounded face its marks split into noncrossing stars with one mark of each label.

The [compression proof](map/README.md) constructs the map of degrees three and four. It identifies the words read at its corners, matches its links, transfers Euler's equality and classifies every rotation. Occurrences stay distinct even if a face meets one vertex several times.

[AllDisks](catalog/AllDisks.lean) covers the resulting disks with the fixed catalog. [Growth](catalog/Growth.lean) shows why checking six consecutive long lengths and their extensions by one period suffices. [Assemble](catalog/Assemble.lean) joins the choices around the rotations and [Realize](catalog/Realize.lean) transfers the words and marks. This part chooses no numerical colors.

## The numerical contradiction

Each directed link determines a list of colors at its initial port. The next list on the rotation selects the color in this one. These local rules determine every color at once. [Tables](weights/Tables.lean) proves the choices belong to the intended lists. The checks are collected in [NoModel](graph/NoModel.lean).

| Bound | Where it is proved |
| --- | --- |
| The two directed side weights of a link sum to at most its two port weights. | [LocalChecks](data/LocalChecks.lean) |
| A node of degree d spends at most (d − 2)D on its corners and ports. | [Nodes](weights/Nodes.lean) and [NodeBound](data/NodeBound.lean) |
| A bounded face receives at least 2D on its corners and sides. | [WeightFaces](weights/WeightFaces.lean) and [AllFaces](words/AllFaces.lean) |
| The exterior receives at least zero. | [WeightFaces](weights/WeightFaces.lean) |

Here D is 1,610,612,736. The [incidence identities](weights/Incidence.lean) compare the sum at all faces with the sum at all nodes. With f faces, [Euler](weights/Euler.lean) would then give 2D(f − 1) ≤ 2D(f − 2).

## Why the computation terminates

A face below 2D has at most 35 corners because the minimum corner price is 89,478,486 and side weights are nonnegative. A corner may still have arbitrarily many marks. [Intervals](words/Intervals.lean) extracts two disjoint cyclic intervals when at least two stars occur. Each interval contains exactly the six marks of one star. The two intervals may have other marks between them. [Periods](words/Periods.lean) and [Strips](words/Strips.lean) show that shortening periodic pieces preserves the prefix and suffix choices needed for those intervals. If a pair of labels meets every available triple, adding such a triple can never decrease three times the pair's combined count minus the total count. This gives the [necessary comparison](words/HitPairs.lean) for all further repetitions.

For a face without marks, [OrdinaryFaces](words/OrdinaryFaces.lean) uses the four-label window. For one group it tests all six labels. For two or more it uses the two chosen intervals and the comparison. The transformation of labels around the walk must return to the identity. The [search proof](search/SearchDirect.lean) and [array implementation](fast/README.md) preserve every potential violation through distance pruning, bisection and the final traversal.

The [proof from the combined assertion](graph/Reduction.lean) is separated from [the numerical evaluations](graph/NoPlanarCover.lean). This lets readers check the proof in a small build before undertaking the longest part of the computation.
