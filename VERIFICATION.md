# Specification of the certificate

This guide gives the full indexing conventions and the mathematical tests implemented in this repository. The section and lemma numbers here follow the original specification used when the two verifiers were written. See [the commands and expected results](README.md) for a short reproduction guide.

The input is a plane multigraph with vertices called nodes and edges called links. Each incidence at a node is a port. The six peripheral labels form the opposite pairs $01,23,45$. A bounded face has $q$ groups of six marks, each group containing all labels exactly once. These groups are noncrossing. An unmarked face has four consecutive distinct labels. If it has no bare edge, its length is at least five and its corners are between split tips. The paper proves these facts and constructs the node disks. The check below ranges over all local possibilities, even those that need not occur in a cover.

## 4. Reading a face in local coordinates

Orient the sphere. Read the boundary of every node disk counterclockwise and use the face direction that follows these boundaries. Thus the incident face lies to the right. A walk on a face alternately reads a corner, from one port of a node to the next, and crosses a link. The two sides of a link cross it in opposite directions. Throughout, occurrences and ends are distinguished even at a loop, a bridge or a repeated node.

### 4.1. Port records and corner words

A port stores a type, a site label, a bit, and an ordered list of labels on peripheral rays. An unused bit is zero. At a patch occurrence $x$, let $A^+$ be the ray to the following boundary occurrence and $A^-$ the ray to the preceding one. The counterclockwise run from $A^+$ to $A^-$ is the triangle block. The following table specifies the records. A bit on a $d$ or $s$ port says whether the arriving side of the port is marked.

| Type | Place | Rays in the record |
| --- | --- | --- |
| $b$ | Bare edge at a retained site | The one neighbor |
| $t$ | Split triangle block at a retained site | The ordered pair of the block |
| $l$ | Tip joined to a retained site | $A^+,A^-$ |
| $d$ | Tip joined to a second tip | $A^+,A^-$ |
| $s$ | Shoulder | $A^+$, the middle ray, $A^-$ |

At a retained site the four original rays, starting immediately after the marked sector, give a permutation of its four peripheral neighbors. Either all are singletons or one consecutive pair on different axes is a triangle block. All these choices are allowed. At the other nodes the exposed boundary and the ray lists are given by the patches. Each tip may be of type $l$, or $d$ with either bit. Each shoulder may have either bit.

The compatibility rules for the two ends of a link are as follows, in the same ambient labels.

* A pair from $\{b,s\}$ represents a bare edge. At each end the bare neighbor must be the other site's label. At $s$ the bare neighbor is the missing fourth peripheral neighbor.
* At $t,l$ the site labels agree and the ordered ray pairs agree.
* At $d,d$ the site labels agree, the ray pairs partition the four peripheral neighbors and the two bits sum to one.

To read the original boundary word, a corner at a retained site emits its own label with the mark of that sector. At any other node it emits the interior occurrences of the exposed arc, all marked. Before these letters it includes the starting site if the starting port is $s$, with the complement of its bit. After these letters it includes the ending site if the ending port is $s$ or $d$, with its bit. A corner is allowed to emit the empty word.


**Lemma 5.** These rules represent every actual link. The cyclic concatenation of the corner words is exactly the original facial word, including all marks.

**Proof.** At a single triangular block the original order of its rays is $A^+,A^-$, which explains the ordered equality for $t,l$. The retained site accounts for its own sectors. At a split between two tips the rotation was $(A^+,A^-,B^+,B^-)$. The face arriving at $A^-$ uses the sector to $B^+$, and the other face uses the sector from $B^-$ to $A^+$. The mark is in exactly one of these two sectors. Each occurrence is emitted once on the arriving side, before crossing the split link. At a shoulder with spare ray $u$ the rotation is $(A^+,e,A^-,u)$, with $e$ the middle ray. The two sectors beside $u$ have complementary bits. A four-ray block has only its marked sector available. The four marked sites of a contracted square occur in their original order between its ports. This accounts for every occurrence and gives the compatibility rules. $\square$

### 4.2. Long strips

Use the name strip for a path of triangles. For $m\ge 2$ its exposed boundary visits the even indices in increasing order, then the odd indices in decreasing order, or the reverse. The long arcs following steps of two between ports are called the banks. The two remaining corners join neighboring indices at the ends.

Keep separate strip templates for $1\le m\le 7$. For $m\ge 8$ write uniquely
$$
 m=b+2r+6t,\qquad b\in\{8,9\},\quad r\in\{0,1,2\},\quad t\ge0 .
$$
Use template $b$ with parameter $z=r+3[\,t>0\,]$. Its two banks share the same $z$ at a node. At an end corner all parameters give the same data in local coordinates.

Each step of two advances through a three-periodic sequence, with one label on each axis in a period. On either bank the interior sites are marked, and a marked endpoint, if included, continues the sequence. Each bank already has at least three interior sites at $m=b$. Increasing $r$ by one adds one interior site on each bank. Adding six triangles preserves all port data and inserts three consecutive marked sites on each bank. On the subsequence of marks this has the effect of repeating its last three letters once. Thus for $z<3$ keep the marks at length $b+2r$, and for $z\ge3$ include one additional copy of their last triple and allow arbitrarily many further copies. This statement concerns the mark subsequence. The verification only uses the full word when there are no marks.

For clarity, in the displayed boundary order the two internal index sets are the even and odd parts of $\{2,\ldots,m-1\}$. Their lengths explain the threshold eight. Adding six keeps the parity of the right end and adds one full period to each part. Let $L_i$ be the label of $v_i$. Increasing $m$ by two relabels the entire right end by $L_i\mapsto L_{i+2}$ and fixes the left end. This permutation preserves opposite pairs because it commutes with $L_i\mapsto L_{i+3}$. Thus, up to relabeling, a corner confined to either end is unchanged. Increasing $m$ by six restores both ends in the original coordinates. The same argument works in the reversed reading.

### 4.3. Rooting and frames

Let $\Gamma$ be the group of 48 permutations of the labels that preserve the three opposite pairs as a system. A rooted disk starts at a specified port and lists ports and intervening gaps in positive order. A gap stores the emitted interior letters before including any starting or ending site. For a retained site its gap is the one-letter word prescribed above.

Normalize the list by assigning $0$ to the first encountered label, $1$ to its opposite, then $2,3$ on the next new axis and $4,5$ on the last. Within a record read site label, rays in order, then gap. Every list uses all three axes, so normalization specifies a unique relabeling. Take all roots, including both orientations of the patch templates. On reflection reverse the lists of rays and complement the $d,s$ bits. The retained-site rotations already comprise both orientations.

A rooted type $i$ consists of the template kind and the normalized base list. Its successor $i^+$ is obtained by rotating through one port and normalizing again. For a long family the parameter chooses the actual list in this rooting, keeping the port flags fixed. The catalog checks that equal base types give identical normalized variants, and that taking a successor commutes with taking the variant. It also checks that the first port record is unchanged. For the latter fact observe that a tip or shoulder already uses all axes in its site and rays. Further periods do not change either end record, by Section 4.2.

For an actual incidence $a$, let $P_a\in\Gamma$ take its normalized labels to ambient labels. For a corner from $a$ to the next port $b$ the change of frame is
$$
 E_{i,z}=P_a^{-1}P_b .
$$
This takes the next port's coordinates to the current coordinates. It is the inverse of the relabeling used to normalize the rotated list. In particular it may depend on the phase $r$ of a bank. For a link from $b$ to $c$ use $g=P_b^{-1}P_c$. A directed link record is a triple $(j,k,g)$ of rooted types at the two ends and a permutation making the first port of $j$ compatible with the relabeled first port of $k$. Its reverse is $(k,j,g^{-1})$.

**Lemma 6.** Around any face, read a corner's letters before multiplying the current frame on the right by $E_{i,z}$, and then multiply it on the right by the link permutation $g$. The resulting letters are in one common frame and the product of all changes is the identity.

**Proof.** Starting at incidence $a$ in frame $P_a$ gives successively $P_b$ and $P_c$. All intermediate frames cancel, also at repeated visits to the same disk. Starting in the identity frame changes all letters by one common relabeling. The five-corner example in Appendix A.5 illustrates why full frame closure is necessary. $\square$

## 5. Node and face sums

The supplemental integer table is part of the proof. We describe its data independently of how they were found. The common unit in the supplied certificate is
$$
 D=1\,610\,612\,736 .
$$
All costs and comparisons below use integer numerators.

### 5.1. States and payments

Give each rooted type $i$ a finite set $S_i$ of port states. Each directed link record $L=(i,j,g)$ specifies a state $\sigma(L)\in S_i$ at its first end. The state at the other end is $\sigma(\bar L)$, where $\bar L$ denotes the reverse record. Thus the two corners beside a port use the same state there. Each $L$ also has a fee $\beta(L)$ with
$$
 \beta(L)+\beta(\bar L)=0.
$$

An angle is a triple $h=(i,u,v)$ with $u\in S_i$ and $v\in S_{i^+}$. It describes the corner starting at type $i$, including a state on each bounding port. Give $h$ two integer indices, or tokens, $I(h)$ at its start and $O(h)$ at its end. Its cost is $\theta(h,z)$. Only a bank of a long template has six possible entries. All other angles have a single cost. Neither token depends on $z$.

Two integer tables $F,G$ are used at links. At the first end of a link, let $a$ be the outgoing token of the preceding corner and $c$ the incoming token of the following corner. At the second end call the corresponding tokens $d,b$. The two face sides then pair $a$ with $b$ and $d$ with $c$. The two ends pair $a$ with $c$ and $d$ with $b$. The required inequality is
$$
 F(a,b)+F(d,c)\ \le\ G(a,c)+G(d,b). \tag{1}
$$

Thus a side can draw on both ends and the two sides can receive unequal amounts.

A node $v$ with cyclically consecutive angles $h_1,\ldots,h_d$ spends
$$
 B(v)=\sum_{j=1}^d \bigl(\theta(h_j,z)+G(O(h_j),I(h_{j+1}))\bigr).
$$
At a long strip choose its actual common $z$. On a face $U$ let $h_j$ be its successive angles and $L_j$ the link following $h_j$. The face receives
$$
 A(U)=\sum_j \bigl(\theta(h_j,z_j)+\beta(L_j)+F(O(h_j),I(h_{j+1}))\bigr).
$$
Both sums use cyclic subscripts. The same physical corner occurs once in each kind of sum. In a face test we allow independent choices of $z_j$ at different bank occurrences. Any actual choice for all the nodes induces allowed choices for every face, including a face meeting both banks of a single strip.

**Lemma 7.** If (1) holds on all links then $\sum_U A(U)\le\sum_v B(v)$.

**Proof.** Sum (1) over links. Add the angle costs to both sides. The fees cancel on the two sides of each link. A loop has two ends, and both sides of a bridge are counted even when they belong to one face. $\square$

### 5.2. The finite verification lemma

**Lemma 8 (integer certificate).** For the catalog of Section 4, the table in [charges.xz](proof/charges.xz) has the following properties.

1. The fees cancel under reversal and (1) holds for every compatible link with any tokens obtainable from the two incident states.
2. On every allowed node of degree $d$, for every assignment of its port states and one common strip parameter, $B(v)\le (d-2)D$.
3. Every closed face walk has $A(U)\ge 0$. If its frame product is the identity and it satisfies the conditions of a surviving bounded face from Sections 2 and 3, then $A(U)\ge 2D$.

We prove the lemma by a finite integer computation. All code needed to check the data is supplied with the table. Appendix A gives the precise format and invocation. We describe the checks in sufficient detail to implement them independently.

### 5.3. The local checks

The generator [catalog.py](proof/catalog.py) gives $1\,245$ rooted types. For every pair of types and each of the 48 permutations, [model.hpp](proof/model.hpp) tests the three compatibility rules and constructs all $841\,392$ directed link records, checking the reverse records and cancellation of the fees. The table specifies $98\,316$ states in total, giving $7\,512\,848$ angles, of which $1\,180\,258$ are variable bank angles.

For each state collect the possible tokens just before and just after its port by running through the full angle product. At the two states of a link we may choose independently from these four lists. Identical pairs of lists give identical tests. For fixed $a,d$ the largest excess of the left of (1) over its right is
$$
 \max_b\{F(a,b)-G(d,b)\}+\max_c\{F(d,c)-G(a,c)\}.
$$
Over $35\,683$ ordered pairs of list types this covers $23\,747\,955$ quadruples. The maximum excess is zero.

At a node, follow the successor operation around one disk. Enumerate the entire product of the three or four state sets, trying each common $z$ for a long strip. It suffices to start once in each orbit of rooted types under successor, since the sum is cyclic. Even if the orbit is shorter than the degree, the product uses the full degree with independent states on all occurrences. There are 346 such orbits. The $40\,382\,557\,016$ assignments all satisfy the bound in part 2.

The two local checks are in [local.hpp](proof/local.hpp). The option `--brute` performs all the node sums. The shorter run can omit a set of four-port sums when bounding each as yet unevaluated $G(a,c)$ by the maximum in row $a$ already proves the inequality. The direct run is sufficient for the proof.

## 6. A weighted graph for face walks

### 6.1. Tokens and potentials

Construct a bipartite directed graph $W$. Its first class consists of pairs $(u,I(h))$ immediately before an angle starting in state $u$. Its second class consists of pairs $(v,O(h))$ immediately after an angle ending in state $v$. The state includes its rooted type. For every angle add the corresponding arc from the first class to the second, of cost $\theta(h,z)$ and frame change $E_{i,z}$. For every directed link $L$ from state $v$ to state $u$ and every pair of available token copies add the arc
$$
 (v,a)\longrightarrow (u,b), \qquad
 \text{cost }\beta(L)+F(a,b),\qquad \text{frame change }g .
$$
It goes from the second class to the first. A face supplies a closed walk in $W$ of cost $A(U)$ and identity frame product. We need only this implication. Revisiting an arc is permitted.

Set $C=2D$ and $\gamma=\lceil C/36\rceil=89\,478\,486$. For each arc let $\ell(e)$ be its least cost over the available choices. The check in [walks.hpp](proof/walks.hpp) finds an integer function $p$ on the vertices of $W$ and verifies for every arc $e:x\to y$ that
$$
 \ell(e)+p(x)-p(y)\ \ge\
 \begin{cases}
  \gamma & \text{on an angle},\\
  0 & \text{on a link}.
 \end{cases} \tag{2}
$$
For this purpose initialize all potentials to zero and relax the upper bounds on $p(y)$ obtained from (2). A final pass checks (2) directly. There are $138\,633$ vertices of each class and $9\,058\,688$ arcs, storing the alternative angle costs together.

Add $p(x)-p(y)$ to each actual arc cost. These reduced costs telescope on a closed walk. Every face therefore receives at least zero, as needed for the exterior. A violation for a bounded face has cost strictly below $C$, hence at most 35 angles. This limits the length in $M$. The original boundary of such a face can still be arbitrarily long.

### 6.2. The mask convention

Consider paths in $W$ with an additional subset of the six labels, stored as a mask. A corner reads its letters in the current frame and updates the mask, then transports it by the inverse of $E_{i,z}$ to the next local coordinates. A link simply transports the mask by $g^{-1}$. To check full frame closure, the product of the frame changes is also tracked in the final search. The mask alone need not determine the frame.

In the tests below, a pair of prescribed endpoints has the same underlying vertex of $W$. An actual underpaid face supplies a path between the two endpoints of some pair, of reduced cost below $C$ and identity frame product. For the most general test there are two further necessary conditions on label counts. We explain the tests before giving the common finite search.

### 6.3. Faces with zero or one apex

For $q=0,1$ no marked letter repeats. On each corner the marks have period three when the list is long enough, and any three consecutive marks in it are on different axes. These facts are also checked on the catalog. A bank with positive $z$ has more than three marks and repeats a label. Thus the parameter zero suffices on these faces. An end corner of a long strip always uses its single entry.

Use the empty mask at the start and the full mask at the goal, at the same vertex of $W$ just before an angle. The following rules specify the allowed starts and mask updates. Transfers in all cases use Section 6.2.

* **Empty with a bare edge.** Use only corners without marks. Start immediately after a bare edge, so the starting port has type $b$ or $s$. Accumulate the set of emitted labels. As soon as it has size at least four, replace it by the full set and keep it full. Section 3.3 proves that the full set is reached.
* **Empty with no bare edge.** Keep only unmarked corners between two $d$ ports. Each emits one letter, as verified in the catalog. Begin at the first of four consecutive distinct labels. Accumulate these four with no repetition, then set the mask to full at the next letter and keep it full. Section 3.3 ensures this fifth letter exists.
* **One apex.** Accumulate only the marked labels and disallow repetition. For efficiency separate the tests by the maximum $h\in\{1,2,3\}$ of the number of marks in any one corner. Use only corners with at most $h$ marks, starting at one with $h$. The six marks cover the full set.

These rules impose no original perimeter cutoff. They include every face in the indicated classes by Lemmas 5 and 6.

## 7. Faces with at least two apexes

Only the marked subsequence matters in this section. It is circular. A group of six in its partition is an interval if its marks are consecutive in this subsequence, including across the cut used to write it down.

**Lemma 9.** A noncrossing partition into at least two groups has two disjoint groups that are intervals.

**Proof.** Fix a group. Each other group lies entirely in one gap between consecutive members of the fixed group. In each nonempty gap, read linearly, choose a group with shortest span from its first to its last member. Any intervening member of another group would force that whole group into a shorter gap by noncrossing. Thus the chosen group is an interval. If two gaps are nonempty, use one in each. If only one gap is nonempty, the fixed group itself is an interval around the other side. $\square$

### 7.1. Selecting two intervals

Select two such groups. For this step it suffices to know that the two intervals are disjoint and each has six distinct labels. Every corner contains at most three distinct marked labels. Each selected interval meets a corner in at most three consecutive marks. Indeed, if it met one corner in two separated parts around the cut of the circle, its complement, which contains the other selected interval, would lie in that one corner. This is impossible. The two selected intervals finish in distinct corners. Otherwise one complete interval would fit between the two finishes in a single corner.

Between the selected intervals the mask is empty. While reading a selected interval it is the proper subset of its letters already read. Finishing an interval is called a close. A step on a corner can include one close at most. The following rules are applied before the frame transport.

For a fixed choice of $z$, let $s$ be the corner's list of marks including one extra triple when $z\ge 3$. Put $l=|s|$ and $k=\min(l,3)$. Use $P_j$ for the set of the first $j$ letters and $S_j$ for that of the last $j$, for $0\le j\le k$. Write $\Lambda=\{0,\ldots,5\}$.

* From the empty mask one may pass to $S_j$ for any $0\le j\le k$, either skipping the corner or starting an interval in its suffix.
* A nonempty mask $U$ can continue without closing if $l\le3$, $U\cap P_l=\varnothing$ and $U\cup P_l\ne\Lambda$. Its new mask is $U\cup P_l$.
* From $\Lambda\setminus P_j$ with $1\le j\le k$, one may close and pass to $S_h$ for any $0\le h\le k$ with $j+h\le l$. This finishes on a prefix and optionally starts the other interval on a disjoint suffix.

All links and all nonclosing corner steps are called ordinary. The same rules work for unboundedly many further periods at $z\ge3$. Then $l\ge6$, so any permitted prefix and suffix fit disjointly. Neither the first three nor the last three letters change with the number of further periods. A selected interval cannot continue through that entire list without a close.

As an example of the word rule, take two corners with mark lists $(024)^q$ and $(135)^q$ for $q\ge2$ in a common frame. Match triple $j$ in the first list with triple $q+1-j$ in the second. The groups are noncrossing. The two extreme groups are intervals across the two joins. In each corner, one interval closes on the first triple and the other starts on the last triple. Both joins carry nonempty masks. This illustrates the rule without requiring the example to be a walk in $W$.

Use three layers indexed by $0,1,2$. Each ordinary step stays in its layer and a closing step goes up one. There are no outgoing steps at layer two. For each masked vertex $s$ occurring just after a close, prescribe the endpoint pair $(s,0),(s,2)$. An actual walk may start immediately after either close, carrying the actual partial mask there. After one circuit it ends with the same mask and frame just after the second close. Thus one of the prescribed paths represents the entire face.

### 7.2. Testing arbitrary extensions by two inequalities

On a path returning to its initial label frame read the fixed lists of Section 7.1 in common coordinates. Let $c_i$ count occurrences of label $i$ in these lists. Record the last triple at every bank with $z\ge3$ as a set $T$. Each such bank may still add any number $n_T\ge0$ of copies of that triple, treating repeated sets as separate occurrences. Since a true face uses each label $q$ times, it must satisfy
$$
 c_i+\sum_{T\ni i}n_T=q \qquad (i\in\Lambda). \tag{3}
$$
Every triple contains one letter on each axis. We get two necessary tests.

1. The axis sums $c_0+c_1$, $c_2+c_3$, $c_4+c_5$ are equal.
2. For every ordered pair with $c_i<c_j$, some available triple contains $i$ and omits $j$.

For the second test, if every triple containing $i$ also contains $j$, adding copies cannot close the deficit of $i$ relative to $j$. This simple obstruction avoids any search over the numbers of extra periods. We allow independent additional periods even when two banks belong to the same strip. Equation (3) must still hold for the actual choices.

## 8. Verification of the face inequalities

The checks in [masks.hpp](proof/masks.hpp) and [search.hpp](proof/search.hpp) use exactly the six modes of Sections 6 and 7, with the three choices of maximum in the one-apex case counted separately. We give the pruning argument since the number of walks before pruning would be very large.

### 8.1. Distances and the initial graph

The product of $W$ with a label mask has at most $64|V(W)|$ vertices before introducing layers. Its steps use the reduced prices from (2), with the actual $z$ chosen on each angle. We temporarily ignore the requirement on the frame product. Every distance calculation uses nonnegative integer lengths, capping at $C$ and using $C$ also for unreachable vertices.

For a set of possible sources with initial charges, start with those charges and $C$ elsewhere. For each arc $u\to v$ of length $w$, decrease the entry at $v$ to the entry at $u$ plus $w$ if this improves it. Iterate to stability. This can be done by scanning the exits of each changed vertex in a queue. Reverse arcs give the analogous distances to targets. Entries strictly decrease when changed. At termination, chaining the arc inequalities proves that the computed entry is no larger than the cost of any corresponding path including its initial charge. This lower bound is the property needed below.

In the modes for zero or one apex let $f$ be distances from any start and $b$ distances to any goal in the mode. Use all ordinary steps. Retain an arc $u\to v$ of cost $w$ only if
$$
 f(u)+w+b(v)< C. \tag{4}
$$
A path of cost below $C$ survives in full. Retain endpoint pairs having both endpoints in the retained graph.

For the last mode, first work without layers. A **segment** begins just after a close, uses zero or more ordinary steps, and ends with the next close. Call the possible vertices just after a close boundaries. Let $I(s)$ be the minimum cost of any segment ending at boundary $s$, and $J(s)$ that of any segment starting at $s$. Compute $I$ by forward distances from all boundaries on ordinary steps, followed by one closing step. Compute $J$ by one reverse closing step from any boundary, followed by reverse ordinary distances.

Suppose one segment runs from $s$ to $t$. Its complementary segment, from $t$ to $s$, costs at least $I(s)$ and at least $J(t)$. It therefore costs at least
$$
 \lfloor I(s)/2\rfloor+\lfloor J(t)/2\rfloor . \tag{5}
$$
Compute $f$ by forward ordinary distances from all boundaries $s$ with initial charge $\lfloor I(s)/2\rfloor$. Compute $b$ by starting at all boundaries $t$ with charge $\lfloor J(t)/2\rfloor$, taking one reverse closing step and then reverse ordinary distances. Apply (4) to ordinary steps. On a closing step $u\to t$ use $\lfloor J(t)/2\rfloor$ in place of $b(t)$. By (5), every step of either segment of an underpaid walk survives. Copy the retained steps to the layers of Section 7.1 and form the corresponding endpoint pairs. For the reported vertex count keep all three layer copies of every endpoint of any retained step, including isolated copies. Count a pair for every distinct target of a retained closing step, even if its layer-zero copy has no exit.

### 8.2. Matching the endpoints

Given a set of endpoint pairs and a graph of surviving arcs, compute forward and reverse distances from all starts and to all goals in the set with zero initial charges. This time use the graph as given, including its layers when present. Retain arcs satisfying (4) and drop a pair $(s,t)$ if $b(s)\ge C$ or $f(t)\ge C$. These tests preserve a path of cost below $C$ between the two endpoints of any one pair. If two or more pairs remain, bisect the list and repeat in each half with the surviving arcs. Both halves receive the full surviving arc list.

When only one pair remains, traverse paths from its start, beginning in the identity frame. At each step multiply the current frame on the right by the arc's frame change. If the cost to the new vertex $v$ plus the reverse bound $b(v)$ is at least $C$, discard this continuation. The bound is safe even if computed with other goals present. Repeated vertices are allowed. The depth is finite since the walk alternates between angle and link arcs and every angle costs at least $\gamma$.

For zero or one apex, retain the least cost seen at each masked vertex and frame for this fixed pair. If a prefix of no greater cost has already reached this same state, it admits every continuation of the current prefix. If the earlier prefix is still on the active path, deleting the intervening subwalk preserves the masked vertex and frame and decreases the cost. An identity-frame arrival at the prescribed goal below $C$ would fail the check.

For two or more apexes there is no such merging of prefixes. At each identity-frame return below $C$ apply both tests of Section 7.2 to the entire path. Passing both would fail the check. We never stop at an arbitrary perimeter, limit the fold, or bound the numbers $n_T$.

### 8.3. Results

The following counts are from the direct verifier. A root pair is counted after the initial graph is formed. A leaf is a single remaining pair sent to the final frame search. The last line tests both values of the extension indicator. Section 7.2 accounts for every additional period.

| Mode | Vertices | Arcs | Root pairs | Leaves |
| --- | ---: | ---: | ---: | ---: |
| Empty, no bare edge | 964 | 3,953 | 31 | 31 |
| Empty, bare edge | 124,307 | 1,664,828 | 10,161 | 10,107 |
| One apex, maximum 1 | 959,371 | 8,251,466 | 34,723 | 19,345 |
| One apex, maximum 2 | 1,204,709 | 10,744,958 | 24,217 | 20,713 |
| One apex, maximum 3 | 548,713 | 5,439,942 | 16,165 | 15,568 |
| At least two apexes | 1,315,260 | 24,421,598 | 164,648 | 22,612 |

For reproducibility the list order used in the counts is as follows. Number the vertices before angles in order of their first appearance when scanning angles in the order of Appendix A.2. In the first five modes list the eligible starting vertices in that order. In the last mode take each distinct boundary after a surviving close on its first appearance when scanning closing steps in lexicographic order of angle index, $z$, prefix length and suffix length. Pruning preserves list order. Split a list of length $n$ after its first $\lfloor n/2\rfloor$ entries. Other orders can change the amount of pruning and hence the number of leaves.

In the first five modes there was no underpaid identity-frame return to the prescribed goal. In the last mode there were $34\,566\,456$ such returns. Of these $3\,024\,502$ had equal axis sums. Every one of the latter failed the ordered pair test. The counts allow multiple descriptions of the same boundary.

By Sections 6 and 7 an actual bounded face receiving less than $C$ would survive all the checks in its mode. The computations exclude this. Together with (2) and Section 5.3, this proves Lemma 8. $\square$

## Appendix A. Reproducing the finite computation

### A.1. Invocation

Use Python 3.9 or later with the standard library, and a C++20 compiler on a little-endian machine with 32-bit `int`. From the repository root run

```sh
python3 -B proof/verify.py --brute
```

The [driver](proof/verify.py) regenerates the disk catalog, checks the SHA-256 digests, decompresses the price data into a temporary directory, compiles [main.cpp](proof/main.cpp) and runs the checks. A nonzero exit status means verification did not complete successfully. The expected last line begins `All inequalities verified.` The [run log](proof/runs/first-standalone.log) gives counts for comparison. The numerical optimizer that found the data is unnecessary.

The compressed table has SHA-256

```text
0c38b97db2bc624dc3371583c1413059510086623c3b8b79edc3e64ea5531f2b
```

The uncompressed size is 93,009,062 bytes. The remaining input to the check comes from the disk rules in Sections 3 and 4.

### A.2. Catalog order

Indices start at zero. Order the 48 permutations lexicographically by their lists of images of $0,1,\ldots,5$. A port is the tuple (type, label, bit, ray list) with type given by the lower-case letter in Section 4.1. A gap is a list of (label, mark) pairs, with a mark encoded by one. A disk is a list of (port, gap) pairs. The keys sorted lexicographically for the type order are (kind, normalized rooted disk). The kinds are $-2$ for a contracted square, $-1$ for a claw, $0$ for a retained site and $1,\ldots,9$ for strip templates.

The claw can be drawn with central triangle $024$. Its outer tips in order are $5,1,3$, followed respectively by the intervening sites $2,4,0$. For the square use outer tips $4,5,4,5$ and intervening sites $2,1,3,0$. In each case a tip has rays toward the following and preceding intervening sites in that order. For a strip use the boundary order of Section 4.2 with labels from Lemma 4. At a shoulder the middle ray is the unique remaining neighbor among the sites at index distance one or two. For a single triangle use the three tip ports. These lists and their reflections, with the allowed decorations and roots, give the patch types. For retained sites fix label zero and try all permutations in Section 4.1. No assumption of reflection symmetry of the numerical data is used.

List the compatible directed link records lexicographically by $(i,j,g)$ using the group indices. Order angles lexicographically by $(i,u,v)$, with state numbers local to the type. List variable angles in that induced order.

### A.3. Integer table

Every integer is little-endian. Write `i32` for signed 32 bits and `u16` for unsigned 16 bits. The table contains the following arrays in the order shown, each stored contiguously.

| Item | Type | Entries |
| --- | --- | ---: |
| Magic `0x50434331`, $D$, token count | `i32` | 3 |
| Number of states of each type | `u16` | 1,245 |
| Initial state of each directed link | `u16` | 841,392 |
| Fee of each directed link | `i32` | 841,392 |
| Outgoing token $O$ of each angle | `u16` | 7,512,848 |
| Incoming token $I$ of each angle | `u16` | 7,512,848 |
| Cost $\theta(h,0)$ of each angle | `i32` | 7,512,848 |
| One cost array for each $z=1,\ldots,5$ | `i32` | $5\times 1\,180\,258$ |

The last five arrays give the full values of $\theta(h,z)$ on variable angles. After these arrays come $F$ and then $G$, in the same format. For each table first read 49,897 starting column indices as `u16`, then 49,897 row sizes as `u16`, then all row entries as `i32` in row order. The indices in a row form a consecutive range beginning at the given column. The verifier rejects an attempt to read an undeclared entry.

### A.4. Arithmetic

Fees, angle costs and individual matrix entries are signed 32-bit integers promoted to signed 64-bit integers before addition. A node sum has at most eight terms. An arc cost before (2) is a sum of at most two input values. The potential calculation makes at most 64 passes, with angle arcs followed by link arcs. Since each of these two blocks maps one vertex class to the other, each pass can append at most one arc of each kind to a path realizing a potential. Thus the magnitude of each potential is below $2^{40}$. Reduced costs, distance tests with the cap $C$, the half charges and the comparisons fit in signed 64 bits. The mask product before layering has $64(138\,633+138\,633)=17\,745\,024$ vertices. The graph sizes in Section 8.3 and all array indices fit in signed 32 bits. Counts of visits and assignments use 64 bits. Floating point is used for elapsed times only.

Here are three local checks of the indexing. At directed link zero the tokens $(a,b,c,d)=(3,1,277,275)$ give equality in (1),
$$
 3\,374\,627+9\,999\,929=7\,357\,915+6\,016\,641.
$$
Rooted type 81 with states $(1,26,29)$ has angles $137273,138851,139012$. Each angle together with its following end contributes one term in
$$
 554\,115\,870+477\,895\,464+578\,601\,402=D.
$$
At rooted type zero all four states can be zero. The resulting four copies of angle zero each contribute $D/2$ including their following end. These configurations are in the local products tested in Section 5.3.

### A.5. Checking that the label frame matters

Here is a small diagnostic for implementations. In $W$ take the following five successive angles and links, with zero-based indices. All five angles start at rooted type 147. The exit permutation is number 20. The last column includes the angle, the fee and the face-side payment to the next angle, before reweighting.

| Angle | Link | Link permutation | Emitted label | Cost |
| ---: | ---: | ---: | ---: | ---: |
| 561470 | 61560 | 3 | 2 | 555,154,048 |
| 561471 | 61561 | 7 | 5 | 667,612,673 |
| 561538 | 61561 | 7 | 3 | 784,312,909 |
| 561537 | 61560 | 3 | 4 | 484,109,230 |
| 561470 | 61560 | 3 | 0 | 555,154,048 |

The walk closes in $W$ and passes the mask test for an empty face without a bare edge. It costs $3\,046\,342\,908<2D$. But its frame product has image list $(0,1,3,2,5,4)$. It fixes the starting port label $0$ while exchanging the two members on each of the other axes. By Lemma 6 no actual face can have these data. This provides a test that would fail if a program required only the starting state and its site label to agree on return.

### A.6. Equality at the face bound

The following six-corner walk in $W$ has cost exactly $2D$. All entries use $z=0$. The frame index is taken just before reading the corner. The marks are shown in the common frame. The cost is the sum of the three terms in $A(U)$ at this step.

| Angle | Link | Frame | Marks | Cost |
| ---: | ---: | ---: | ---: | ---: |
| 5121471 | 562962 | 0 | 25 | 598,102,303 |
| 5120552 | 562990 | 21 | 40 | 471,142,084 |
| 5301332 | 614082 | 35 | 124 | 621,922,772 |
| 473494 | 47322 | 13 | 1 | 595,878,649 |
| 463132 | 48028 | 27 | 3 | 397,690,163 |
| 4867549 | 573114 | 40 | 503 | 536,489,501 |

For instance, the first row contributes $696\,739\,295-106\,934\,070+8\,297\,078$. The frame returns to the identity. Starting at the second mark of the third corner, the two groups read $241350$ and $325401$. Each is an interval of six different labels. The third and sixth corners each finish one interval and start the next. In particular, the two closes are followed by nonempty masks.

This example concerns a walk in the test graph. No assertion that it occurs in a cover is needed. The script [check_equalities.py](referee/check_equalities.py) reconstructs the six angles from the link numbers and checks the entries. It also gives equality examples for a link, for both node degrees and for four of the other face tests.


### A.7. Finding the entries

For fixed states, tokens and word choices, the node, link and face tests are linear inequalities in the entries of the table. We searched for entries by alternating numerical fitting with the addition of violated inequalities. When a set of constraints called for different payments at indistinguishable corners, we refined the state or token assignment and repeated the search. Separating the first extension of a long bank from subsequent repetitions was useful in this step. The resulting entries were adjusted on an integer grid. The entire verification starts again from the resulting integers. It uses no tolerance, learned list of face walks or optimality claim about the fit.
