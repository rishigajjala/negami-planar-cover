# Independent replay of the planar-cover certificate

This verifier was written from the mathematical description, [table format](../../VERIFICATION.md) and the [compressed integer data](../../proof/charges.xz). It uses no other implementation or precomputed catalog. The default run follows the ordering in the verification guide. The alternative ordering used in the first reconstruction is available separately.

## Run

From this directory, on a little-endian machine with 32-bit C++ `int`, Python 3 with the standard `lzma` module, and a C++20 compiler, run

```sh
python3 -B reproduce.py
```

The driver checks the SHA-256 digest and the uncompressed length, builds the program, and runs the entire verification on one thread. It uses a temporary directory that is automatically removed. Set `CXX` to select the compiler executable. To retain the binary and decompressed data, set `REPRO_SCRATCH` to a dedicated directory. The program writes `reproduce` and `table.bin` there, replacing any existing files of those names.

A successful run exits with status zero and prints `All local bounds and all six face modes verified.` at the end. A failed check or an unsuccessful compilation or run gives a nonzero exit status. The recorded runs are [the paper order](paper-order.log) and [ascending endpoint order](independent-order.log). Elapsed times depend on hardware.

Run the alternative order with

```sh
python3 -B reproduce.py --independent-order
```

It performs the same mathematical checks, sorting endpoints by state, token, and mask. In the layered graph it omits copies with no incident arc. Such a copy cannot be an endpoint of a path containing two closing steps. These choices change intermediate search counts.

## What is checked

* [disks.inc](disks.inc) builds the triangular patches from lists of incident triangles, walks the two directions around each rim, and decorates the ports. Canonicalization keeps the group elements achieving the least label at each successive position. The code tests the variants through a second added full period, the commuting successor operation, marked words, and frame products.
* [money.inc](money.inc) generates the directed link records and decodes the arrays. It checks cancellation and all 23,747,955 token quadruples by evaluating both sides directly. For a disk of degree four it fixes two opposite port states and maximizes each two-corner path separately for every pair of exterior tokens. Those tokens determine the two remaining payments between the paths. The maximum over the two tables is therefore exact. A disk of degree three uses a single corner for the second path. The program counts the assignments represented by every comparison and checks the count against the product of state-set sizes at each disk and parameter. It also verifies the potential inequality for every individual angle choice and link arc.
* [faces.inc](faces.inc) constructs the mask relations and computes the forward and reverse bounds on the product graph. It explicitly retains each surviving step with its own frame change and price.
* [closure.inc](closure.inc) checks matching endpoints. Each adjacency row keeps a prefix of the currently retained steps. Restoring row ends after a recursive call recovers the full parent graph, since a child rearranges only the retained prefix. At a single pair the search follows frame changes on every path. Modes 0 through 4 retain a least prefix cost per masked vertex and frame. Mode 5 keeps every prefix and counts labels in a common frame. The code stores the six counts in ten-bit fields. At most 35 angles can be paid below the threshold, and the program checks that each contributes at most 20 marks. A separate bit for each ordered pair records whether some repeatable triple contains the first label and omits the second.
* [reproduce.cpp](reproduce.cpp) assembles these checks. All certificate arithmetic is integral.

## Face modes

| Mode | Class |
| ---: | --- |
| 0 | Empty, no bare edge |
| 1 | Empty, at least one bare edge |
| 2 | One apex, maximum one mark per corner |
| 3 | One apex, maximum two marks per corner |
| 4 | One apex, maximum three marks per corner |
| 5 | At least two apexes |

The mathematical targets are zero underpaid identity-frame returns for modes 0 through 4, and zero returns passing both label-count tests for mode 5. In the latter mode 34,566,456 returns have identity frame. Of these, 3,024,502 have equal axis sums, all of which fail the ordered-pair test.

In mode 5 the 438,420 unlayered vertices give 1,315,260 copies in the paper order. The three layers have 354,309, 438,420, and 164,648 copies incident with a retained arc. Of the 164,648 possible goals, 84,111 have no arc incident with the corresponding layer-zero start. Removing the isolated copies thus gives 957,377 vertices and 80,537 endpoint pairs, with the same 24,421,598 arcs. The alternative ordering sends 20,705, 15,567, and 22,611 pairs to the frame search in modes 3, 4, and 5 respectively. The counts of identity-frame returns and of returns passing the axis test agree in both runs.
