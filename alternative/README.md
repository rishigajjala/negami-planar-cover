# Alternative verifier for the color certificate

Run the following command from this directory with Python 3.9 or later, its standard `lzma` module and a C++20 compiler. The `CXX` environment variable can name the compiler executable.

```sh
python3 -B verify.py
```

The [driver](verify.py) decompresses [the table](../colors/charges.xz), checks its uncompressed length and SHA-256 digest, compiles [the verifier](verify.cpp) and runs it on one thread. Its temporary directory is removed on exit. The verifier decodes little-endian data explicitly. It uses no numerical optimizer, precomputed catalog or other checker.

A successful run has exit status zero and ends with `All link, node and face inequalities verified.` The [recorded output](verify.log) is for comparison only. The verifier checks the finite inequalities. The mathematical argument that the disk and face rules include every required occurrence is separate.

## Results

All 1,086,557 directed link and color choices give equality. Among the 5,825,661 degree-three assignments, 31,173 attain their budget. Among the 2,343,210,493 degree-four assignments, 100,742 attain it. None exceeds the budget.

The first five face modes give zero underpaid identity returns. In mode 5 the search tests 1,515,007 such returns after pruning. Every one fails at least one necessary count inequality. Several returns can describe the same geometric face.

## Input

The uncompressed data have 19,725,688 bytes. The two 32-bit header words are `0x434f4c31` and `D = 1,610,612,736`. They are followed, without padding, by these arrays.

| Entries | Type | Meaning |
| ---: | --- | --- |
| 1,245 | unsigned 16 | Block counts by rooted type |
| 841,392 | unsigned 16 | Local block at the first end of each directed link |
| 25,069 | unsigned 16 | Color counts by block |
| 926,880 | unsigned 16 | Local color at the first of two consecutive blocks |
| 35,230 | signed 32 | Allowances by color |
| 2,912,340 | signed 32 | Corner weights |
| 1,086,557 | signed 32 | Link payments |

Order all arrays lexicographically from zero. A corner weight uses the rooted type, its block, the successor block, the color in the successor block and the strip parameter in that order. The last index runs from zero through five for a variable bank and is zero elsewhere. A link payment uses the directed link followed by the local colors of the first and second ends.

## Implementation

This implementation adapts the disk construction and six face tests from the independent replay of the earlier certificate. The color tables, local inequalities and extension test were implemented from their mathematical specifications. Only the table is shared with the primary color verifier.

* [disks.inc](disks.inc) builds a patch from triangle incidences, walks the rim in both directions and enumerates decorations and roots. It normalizes labels by lexicographic minimization over the 48 signed axis permutations. It checks the successor and frame products and compares the long-strip variants through two extra periods.
* [payments.inc](payments.inc) orders the compatible directed links, locates each reverse, checks the block indices and selectors, and reads all amounts as nonnegative signed 32-bit integers. It tests both payments together on each directed link and color pair, transposing the indices on the reverse link. It also checks that every corner weight is at least `ceil(2D/36)`.
* For every successor orbit, the node check enumerates all block assignments to the full degree, with separate indices even for repeated rooted types. The selector at position `h` uses blocks `h` and `h+1`. The cost of this corner uses that selector and the selector at `h+1`, plus the latter color's allowance. The same strip parameter applies to both banks. The check compares the sum with `(degree-2)D` in signed 64-bit arithmetic.
* A color has a copy before a corner and a copy after one. Each corner payment gives one arc from the selected color to a possible next color. Each link payment gives an arc from the second class to the first. [faces.inc](faces.inc) adds the masks in the table below. It moves a mask into the next local frame by the inverse of the step permutation. [closure.inc](closure.inc) separately multiplies the frame changes in forward order and requires identity on return.

## Face tests

| Mode | Boundaries covered | Mask condition |
| ---: | --- | --- |
| 0 | Unmarked without a bare edge | Four distinct labels followed by at least one more letter, using only corners between split tips |
| 1 | Unmarked with a bare edge | Start after a bare edge and see at least four distinct labels |
| 2–4 | One apex | Start at a corner attaining the maximum of one, two or three marks respectively and see all six labels without repetition |
| 5 | Two or more apexes | Complete two disjoint intervals of six distinct marks and test the count inequalities |

For the last mode a mask records the labels of a partially read interval. A corner can finish an interval on a prefix of marks and start another on a disjoint suffix. The three layers count completed intervals. The walk starts just after a completion and ends at the same masked vertex in layer two. For the other modes the start and goal use the same pre-color with empty and full masks respectively.

Let `C = 2D`. Distances ignore frame closure and are capped at `C`. Retain a step only if the sum of its forward bound, price and backward bound is below `C`. For mode 5, a segment runs from just after one completion to just after the next. For a segment from `s` to `t`, its complement costs at least the minimum for any segment ending at `s`, and at least the minimum for any segment starting at `t`. Half of each lower bound, rounded down, can thus be added at the two ends before the initial screening.

The search keeps vertices incident with retained steps. It orders endpoint pairs by vertex and mask, bisects them, and recomputes bounds in each part. A child only rearranges its parent's surviving prefix of each adjacency row. Restoring the row lengths restores the parent graph. At a single pair, depth-first search keeps a least prefix price for the same masked vertex and frame. In mode 5 equality also requires the layer, all six counts and the set of pairs that hit every available triple. A previously reached state with no greater cost admits every continuation of the new prefix. The fixed-size cache compares all fields, including the goal. A hash collision can only cause extra work. The log counts visits during this search, including repeated visits, and identity returns after pruning.

## Unbounded strips

The retained list for an expandable bank includes one extra period. The first and last three marks suffice for selecting the two intervals, so further repetitions leave the mask rules unchanged. In the starting frame let `c[i]` be the retained counts and `N` their sum. A pair of distinct labels that meets every repeatable triple must satisfy

```text
3 (c[i] + c[j]) <= N.
```

Indeed, each added triple increases the left side by at least three and the right side by exactly three. Equality holds in any final word with six equal counts. The search intersects the sets of hitting pairs along the walk and tests the inequality for every surviving pair. With no expandable bank all fifteen pairs survive. Finding even one underpaid identity return that passes these tests would make the verifier fail.

All payments are nonnegative. Partial distance sums are formed only below the cap or in 64-bit arithmetic. A path costing less than `C` has at most 35 corners. At most 20 retained marks per corner are allowed by an explicit check, so ten bits per count suffice. The bound concerns the retained word only. The number of further periods is unrestricted.
