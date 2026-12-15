# Checking the integer certificate

The proof uses three inequalities. For each of the two colors on a link there is an allowance. The two sides of the link receive at most the sum of those allowances. At a node of degree $d$ the corner weights and allowances sum to at most $(d-2)D$. On every bounded face the corner and link side weights sum to at least $C=2D$. Here $D=1\,610\,612\,736$.

The [commands in the README](README.md) check the numerical part of the proof. This guide gives enough information to read the same table in another program. The manuscript explains why the geometric conditions include every actual face. We describe the three face tests of the [primary program](colors/main.cpp). The [second program](alternative/README.md) uses six tests with different choices of starting positions and different pruning.

## 1. Reconstructing the records

Use labels $0,1,2,3,4,5$ in opposite pairs $01,23,45$. An axis consists of two opposite labels. List the 48 permutations preserving the three axes as a system in lexicographic order of their images of $0,1,\ldots,5$. The first is the identity. In the product $gh$ apply $h$ first. All identifiers and indices start at zero.

A port record is a tuple of type, site label, bit and ordered list of peripheral ray labels. Its gap is a list of pairs (label, mark), with a mark encoded by one. Each disk is a list of pairs (port, gap) in counterclockwise order, starting at its root. Use the following kinds.

| Kind | Disk | Rooted types |
| ---: | --- | ---: |
| −2 | Four triangles around an unmarked quadrangle | 81 |
| −1 | Claw | 27 |
| 0 | Retained site | 30 |
| 1 | Single triangle | 27 |
| 2 | Strip of length two | 72 |
| 3 through 7 | Strip of the indicated length | 144 per length |
| 8 and 9 | Long strip with the indicated base length | 144 per parity |

At a retained site fix label zero and enumerate the permutations of $2,3,4,5$. The first ray follows the marked sector. Use four individual ports of type `b` or combine one consecutive pair on different axes into a `t` port, preserving its order. Do not combine the last and first. Each gap is one occurrence of label zero, marked only in the last gap.

The other disks have tips and possibly shoulders. A tip has rays to the next and preceding boundary occurrences, in that order. Its type is `l` with bit zero or `d` with either bit. A shoulder has type `s` with either bit. It inserts its third ray between the two boundary rays. Interior letters of a gap are marked.

* For kind −2 use tips $4,5,4,5$ followed respectively by intervening sites $2,1,3,0$. For kind −1 use tips $5,1,3$ with intervening sites $2,4,0$.
* For a strip of length $m$ label positions $0$ through $m+1$ by $024135$ repeated. Follow the even positions in increasing order and the odd positions in decreasing order. For $m=1$ all positions are tips. Otherwise $0,m+1$ are tips and $1,m$ are shoulders. The middle ray at a shoulder goes to the remaining position at index distance one or two. Record all positions from 2 to $m-1$ in their respective gaps.
* For a long strip write $m=b+2r+6t$ with $b=8$ or 9 and $0\le r<3$. Use $z=r$ for $t=0$ and $z=r+3$ otherwise. A bank is a corner with a nonempty gap in a long strip. For indices $z\ge 3$ use the same change of coordinates as at $r$, copy the last three marks once and allow further copies.

Include all roots and both orientations. Reflect by reversing the sequence of ports, each gap and each ray list, assigning a port the reversed gap previously before it, and complementing the bits at `s` and `d`. At a retained site the enumeration already includes the two orientations.

Normalize by scanning the site, then the rays, then the gap at each port. Assign 0 and 1 to the first new label and its opposite, respectively, then 2 and 3 to the next new axis and 4 and 5 to the last. Sort the distinct pairs (kind, normalized base disk) lexicographically, including all the fields in the given order. Use ordinary alphabetical order for port letters and ordinary lexicographic comparison for the component lists. Rotating through one port and renormalizing gives the successor $i^+$. The inverse of the permutation used in this renormalization gives the change of coordinates from the next port back to the current port.

For a corner record the gap, prefixing the starting site if it has type `s`, with the complement of its bit. Append the ending site if its type is `s` or `d`, with its bit. The mark list is the subsequence of marked letters. The full word is used only in the absence of marks.

[The catalog generator](colors/catalog.py) writes the number of rows, followed by one line per row. Each line contains the kind, degree, successor, first port with a length before its rays, and the number of variants. For each variant it gives the index of the change of coordinates, the word length and the letters, adding six to a marked letter. Store three variants $r=0,1,2$ for a bank, one elsewhere. The generator compares the actual longer representatives with these formulas for every $z$.

Enumerate the directed links $(i,j,g)$ in lexicographic order. Apply $g$ to the first port of $j$ and test compatibility with the first port of $i$.

* For two ports each of type `b` or `s` the bare ray at each end must lead to the label at the other. The bare neighbor at a shoulder is the missing fourth peripheral neighbor.
* For `t` and `l` in either order require the same site and the same ordered rays.
* For two `d` ports require the same site, complementary bits and ray pairs partitioning the four peripheral neighbors.

No other pairing is used. The reverse of $L=(i,j,g)$ is $\bar L=(j,i,g^{-1})$. [The model](colors/model.hpp) checks the existence of every reverse.

## 2. Binary format

The [archive](colors/charges.xz) has 10,439,576 bytes. After ordinary XZ decompression there are 19,725,688 bytes, little-endian, without padding. A list of colors in the manuscript is called a block in the code. The block and color numbers within a type and a block are local unless explicitly called global. Concatenating in the specified order gives global numbers.

| Entries | Width | Contents in order |
| ---: | :--- | --- |
| 2 | signed 32 | `0x434f4c31`, then $D$ |
| 1,245 | unsigned 16 | Number of blocks of each type $i$ |
| 841,392 | unsigned 16 | Block $u(L)$ at the first end of each directed link, local to its type |
| 25,069 | unsigned 16 | Number of colors in each block, by type and local block |
| 926,880 | unsigned 16 | Selector $s(u,v)$ local to $u$, by $(i,u,v)$ with $v$ at $i^+$ |
| 35,230 | signed 32 | Allowance $b(y)$ by global color |
| 2,912,340 | signed 32 | Corner weight $\alpha_z(s(u,v),y)$ by $(i,u,v,y,z)$, with $y$ local to $v$ |
| 1,086,557 | signed 32 | Link payment $\lambda_L(y,w)$ by $(L,y,w)$, using the two blocks at $L$ and $\bar L$ |

Each product order is lexicographic, with the last index varying fastest. The corner index $z$ runs from 0 to 5 on a bank and is zero elsewhere. All amounts are nonnegative. There are no trailing bytes.

The [driver](colors/verify.py) checks the following SHA-256 digests.

```text
8b2b022647a80e82ef2845c192e6968164a64b33911bede53febcf7f19a349aa  catalog.txt
6229dceaee623a01264bbe604ce9ac05bee187ceecb802c10047b0bf802c794d  charges.xz
8d3bf4d91d878fb3a90a2e4ba4f587edc480a75c3dd740c87690ee4b1963217b  charges.bin
```

The native executable assumes this generated catalog. Use the driver for a complete verification. The digests identify the inputs. The inequalities have to be checked separately.

## 3. Links and nodes

[The weight reader](colors/walks.hpp) checks all table dimensions, checks $36\alpha\ge C$ and verifies, with the two indices transposed on the reverse,
$$
  \lambda_L(y,w)+\lambda_{\bar L}(w,y)\le b(y)+b(w).
$$
Every one of the 1,086,557 directed comparisons is tight.

For a node choose a first type in each successor orbit and take as many steps as the degree, even if the orbit is shorter. The common choice of $z$ applies at both banks. From a possible starting color $x$, each pair of consecutive blocks $u,v$ permits the angle $s(u,v)\to y$ for every $y$ in $v$. Its node cost is $\alpha_z(s(u,v),y)+b(y)$. At each step retain for every color the greatest reachable sum. A closed walk of exactly the specified length determines its block assignment and obeys all selectors. Conversely every assignment determines such a walk.

The maximum excess over $(d-2)D$ is zero. There are 346 orbits and 736 choices of orbit and parameter. The [alternative computation](alternative/payments.inc) directly enumerates 5,825,661 degree-three assignments and 2,343,210,493 degree-four assignments. The numbers attaining equality are 31,173 and 100,742 respectively.

## 4. Face walks

For every color $x$ use a vertex before the angle and a vertex after it, numbered $x$ and $35\,230+x$. Include an angle from the first class to the second for every allowed choice above, paying only the angle weight. Include a crossing from the second class to the first for every link payment. Keep the variants and parallel arcs. The resulting graph $W$ has 70,460 vertices and 3,998,897 arcs. A closed walk can repeat vertices or edges. A walk of weight strictly below $C$ has at most 35 angles since the least angle costs 89,478,486.

[The face program](colors/faces.hpp) supplements each vertex with a subset of the six labels. Read letters in the current coordinates and then apply the inverse step permutation to the new subset. The accumulated product uses forward permutations, multiplying on the right. Its initial and required final value is the identity.

* **Zero apexes.** Use unmarked corners only. Accumulate the union of the labels, replacing a set of size at least four by the full set. With the set already full, an eligible step can close and clear it. Such a step is a bare crossing or a corner between two `d` ports. Require one close. When there is a bare crossing, take one last. Otherwise a real face has only these `d,d` corners, four consecutive distinct labels and at least a fifth letter.
* **One apex.** Read every mark without repetition. A corner closes when the sixth distinct mark occurs at the end of its mark list. This clears the set. Require one close.
* **At least two apexes.** While the set is empty, any mark can be skipped. Otherwise read without repetition until the sixth distinct mark clears the set. Continue reading that same corner. Require two closes. The two selected groups exist by the noncrossing argument in the manuscript. Each corner has at most three different marks, so one corner cannot complete two groups.

Cut immediately after the final closing step. The subset at the cut can be nonempty in the last case. Use the same subset and the same vertex at both ends of the path. With $h$ closes use layers $0,\ldots,h$, increasing the layer on a close. Layer $h$ has no outgoing steps.

In the last case, in the initial coordinates, count **all** the fixed marks, including the skipped ones. If the counts are $c_i$ and their sum is $N$, require
$$
  3(c_i+c_j)\le N
$$
for every pair of different labels meeting each triple available for repetition. There are fifteen pairs to consider. If a repeatable triple misses a pair, remove its test. Adding a triple that meets a pair increases its left side by at least three and its right side by three. After a balanced extension the sides would be equal. Hence any failed test excludes every extension.

## 5. Pruning and results

For a group of endpoint pairs compute capped distances $f$ from any start and $b$ to any goal, ignoring the final permutation and count conditions. The cap is $C$. Keep a step $u\to v$ of weight $w$ only when $f(u)+w+b(v)<C$. Repeated relaxation computes these bounds. The first pass works one layer at a time and queues all changed subsets at a vertex together. Any complete walk below the bound supplies a prefix and suffix proving this strict inequality.

**One close.** Give each step the rank $a|V(W)|-v$ if $a>0$, and zero otherwise, where $v$ is its target in $W$. In the unmarked case $a$ is one on a bare crossing and zero elsewhere. In the one-apex case $a$ counts the arriving step's marks. Every actual face may put a step of maximum rank last. With no bare crossing and no marks all ranks are zero. The program verifies that rank depends only on the target. It processes endpoint pairs by decreasing rank and deletes steps above the maximum rank of the group.

**Two closes.** Before choosing which segment to read first, either closing step can be last. Both rotations of a true face satisfy the initial distance test. Thus each step must pass in both possible source layers. Each segment ends with a close, and one of them costs less than $D$. Put such a segment first. In layer zero also require the lower bound up to and including the first close to be less than $D$. This additional test uses the distance to the next close, allowing every possible endpoint of that close. The second source layer has no half-budget restriction.

**Bisection.** Remove pairs whose start cannot reach any goal, or whose goal cannot be reached from any start, for less than $C$. Split the ordered list in half and repeat with each half. Use the full set of surviving steps for each child. The partition routine only permutes the prefix given to a child. Its sibling thus receives exactly the same multiset. At this stage test layer copies separately. For a single remaining pair enumerate paths, rejecting a prefix costing $a$ at $v$ if $a+b(v)\ge C$.

**Reusing a prefix.** Discard a prefix only after matching the goal, full layered vertex (including subset), accumulated permutation, counts and set of missed pairs against a previously reached prefix of no greater cost. The cheaper prefix admits any continuation. Both are still in layer zero or both have already met the first-segment condition. A cache collision can evict a record, causing extra work. Matching the hash alone never permits a deletion.

| Apexes | Layered vertices | Steps | Initial pairs | Final pairs | Identity returns tested below $C$ |
| :--- | ---: | ---: | ---: | ---: | ---: |
| None | 128,544 | 1,526,275 | 3,201 | 2,003 | 0 |
| One | 2,001,654 | 16,010,311 | 19,543 | 10,742 | 0 |
| At least two | 833,172 | 10,316,319 | 14,463 | 7,899 | 6,649,620 |

All 6,649,620 returns reaching the count test fail it. These numbers are search statistics after pruning. The [other implementation](alternative/verify.log) uses a different subdivision, distance test and order, reaching the count test 1,515,007 times. All those returns fail too. Neither number counts distinct faces of covers.

## 6. Integer bounds

All path-weight comparisons use integer arithmetic. Durations in the log have no role in any test. With the checked dimensions, indices fit signed 32 bits.

* $C=3\,221\,225\,472$ fits unsigned 32 bits. Candidate sums use a signed 64-bit comparison, or an initial comparison with $C-w$ before computing the sum. An accepted price strictly below $C$ fits in one unsigned word. Even eight maximum nonnegative signed 32-bit weights sum to at most 17,179,869,176, below the magnitude $2^{58}$ used for the unreachable score.
* With zero apexes each raw arc has at most 65 transitions. With one apex it has at most 63. In the last case there are 63 proper initial subsets. From a nonempty subset the scan is forced up to a close or the end of the list. From empty, or after a close, only a suffix with zero through three final letters can survive. Hence at most four possible outcomes per initial subset. Allowing two source layers gives at most $2\cdot63\cdot4\cdot3\,998\,897=2\,015\,444\,088$ arcs before pruning. At most $3\cdot64\cdot70\,460=13\,528\,320$ indexed vertices are needed.
* A walk under consideration has at most 35 angles. The checker requires at most 20 fixed marks per angle. Each of the six counts is at most 700 and fits its ten bits without carry into another count. The fifteen bits for missed pairs and the six permutation bits occupy disjoint positions. Further periods are unbounded and do not enter the stored counts.
* Hash mixing deliberately wraps in unsigned 64-bit arithmetic. The cache records an impossible goal of $-1$ until filled. Every match compares the full key. The [sanitizer run](colors/runs/sanitized.log) reproduces the same mathematical results as the [ordinary run](colors/runs/replay.log).

## 7. Examples

Run `python3 -B colors/examples.py`. The [example program](colors/examples.py) decodes the data directly in Python, builds the compatible pairs and reconstructs the amounts below. See the [full output](colors/runs/examples.log).

### Link and node equalities

Directed links 0 and 12,150 are reverses. With global colors 42 and 636 the two payments sum to the two allowances,
$$
166\,102\,228+129\,780\,718=244\,276\,809+51\,606\,137=295\,882\,946.
$$

At type 81 the three local lists numbered 0, 6 and 7 give colors 1369, 1375 and 1376. The three corner costs including the arrival allowance are 539,878,979, 553,350,835 and 517,382,922. They sum to $D$.

### A return to the wrong frame

With successive directed links 61,560, 61,561, 61,561, 61,560 and 61,560, the program reconstructs an unmarked cyclic walk with label word $25340$ and total cost $3\,047\,415\,682<C$. Its final permutation has images $0,1,3,2,5,4$. A walk of a real face must preserve the entire frame. This example explains the need to check the permutation on return even if the color and subset conditions hold.

### Two intervals and a nonempty subset at the cut

Each row gives a corner and the crossing that follows. The frame is the accumulated permutation at the start of the corner. The marks are expressed in the initial frame.

| Directed link | Frame | Marks | Corner | Crossing | Sum |
| ---: | ---: | :--- | ---: | ---: | ---: |
| 562962 | 0 | 25 | 346141305 | 1404890 | 347546195 |
| 562990 | 21 | 40 | 582039968 | 0 | 582039968 |
| 614082 | 35 | 124 | 616056229 | 0 | 616056229 |
| 47322 | 13 | 1 | 508167191 | 1437223 | 509604414 |
| 48028 | 27 | 3 | 624985964 | 0 | 624985964 |
| 573114 | 40 | 503 | 435512319 | 105480383 | 540992702 |

The product of the changes is the identity. Starting at the second mark of the third row gives $241350$ and $325401$. Each group contains all six labels. A cut after the third corner already has the first two letters of the next group. The six sums total $3\,221\,225\,472=C$. This example is in the finite test graph. No realization by a planar cover is asserted.

## 8. Finding the table

For a fixed choice of local indices the inequalities are linear in the amounts. The search alternated fitting weights and adding violated inequalities. When identical local indices needed different payments, we refined them. The first version used auxiliary weights at the link ends and changes of weight that cancel on closed walks. Combining the local choices into colors and eliminating the auxiliary amounts gave the present table. The proof does not use a tolerance, a stored list of exceptions or any assertion of optimality. Either supplied verifier starts afresh from the integer table.
