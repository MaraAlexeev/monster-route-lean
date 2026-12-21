# The missing octahedron

[The question](NextStep.md) · [Why the braids alone fall short](OneBit.md) · [Verification script](edge_patch.py) · [The eight-letter calculation](#why-eight-letters-appear)

Here is a small place where the geometry decides **when two names have to mean the same vertex**.

Split eight letters into two sets of four. The sixteen ways to exchange one letter on each side form a four-by-four board. Take two cells in different rows and columns. The two cells already share neighbors. In the graph we want to build, those neighbors have to form three disjoint octahedra. The first attempt gives only two. Every available place for a common neighbor has already been filled.

The remedy is to use one vertex on all four sides of a square. Six such identifications give the missing octahedron. We can check that they preserve every previously completed neighborhood. Repeating the test at the new vertex leads to a four-dimensional cube.

![A four-by-four board with opposite cells V and J. One label on four edges of a square supplies a missing neighbor. Six identifications complete a third octahedron.](MissingSix.svg)

**Scope.** This is a proposed computer-assisted partial construction. It starts with twelve letters and uses no Monster representation. It gives a simple graph with the required common-neighbor graph at **every edge of a prescribed core**, including all 24,127,488 edges between the tables. It also passes the board test just outside that core. It leaves the rest of the graph unfinished. In particular it does not prove the [seven-step comparison](OneCorner.md) or distinguish the eighteen switches globally.

## The local rule

Write $L(u,v)$ for the graph induced on the common neighbors of two adjacent vertices. We are trying to build a graph where every edge has $L(u,v)$ equal to the [table graph](BinaryTables.md#the-tables) $\Gamma$. This is a sufficient form of the [geometric target](EdgesAsDots.md#what-would-suffice). Here are the facts about $\Gamma$ we use.

* A mark is a pair or a cut of twelve letters. Identify complements. Addition means symmetric difference. The switch $t_m$ adds $m$ to each mark meeting $m$ oddly.
* Start with the table $O$ of all 66 pairs. Its images under switches are the 104,448 tables. The 462 neighbors of $U$ are $t_m U$ for the marks $m$ outside $U$. Write $s_{UV}$ for the unique such switch along an edge $UV$. It exchanges the two ends and fixes all 36 common neighbors. At $O$ this follows by taking $V=t_X O$. Each neighboring cut of $X$ differs from it by a pair. If $Y$ is such a cut then $t_Xt_Y O=t_Yt_{X+Y}O=t_YO$, since $X+Y$ is a pair.
* Two tables are adjacent exactly when they have 30 marks in common. The [two-step calculation](AroundAnEdge.md#what-two-triangles-share) gives the possibilities for nonadjacent tables with a common neighbor. If they share 18 marks their common neighbors form three disjoint octahedra. If they share 12 marks their common neighbors are three isolated vertices. Otherwise there are none.

Products acting on tables are composed from right to left. We use the [table enumeration](binary_tables.cpp) for the counts and the 30-mark test. Switches act on the whole graph by symmetries. At $O$ every permutation of the letters is available.

## What to build first

Draw an edge $ab$. Give it one copy of $\Gamma$ as its common neighbors. Call these tables the **old vertices**. Together with $a,b$ they form the core. At each core edge we must provide another copy of $\Gamma$ as its link. Call that copy a chart. The same new vertex may occur in many charts.

The **support** of a new vertex is the set of old vertices it touches. We give it a coordinate in each chart where it occurs. Three checks will matter.

1. Each place of each chart gets exactly one vertex.
2. Each new vertex occurs at exactly the core edges whose ends it touches. Its adjacencies to core vertices inside each such chart are correct.
3. If two new vertices have adjacent coordinates in one chart, they do in every chart they share.

Then join the new vertices whenever any chart requires the edge. The third check also protects every prescribed nonedge. A conflict would have a positive side somewhere.

## The two sides

For a chart at $aU$, put $b$ at coordinate $U$. Put every old neighbor of $U$ at its own coordinate. Give each remaining table $T$ a record $(U,T)$. Whenever $W$ is adjacent to both $U$ and $T$, identify

$$
(U,T)\sim(W,s_{UW}T).
$$

A class is one new vertex on the $a$ side. Join it to $a$ and exactly the old vertices where it has a record. Do the same independently for $b$. Write $A_U$ or $B_U$ for a side vertex's coordinate at $U$.

**How to check an entire class.** Take the switches available at the first record. They generate its class as an orbit. Indeed at a record carried by $g$, the available switches are the original ones conjugated by $g$. Applying $gsg^{-1}$ there gives the image under $gs$. This proves the orbit description in both directions. It also lets us check incidences at one record and transfer them throughout the orbit.

Send $U$ to $O$. If there is a move, $T$ is at distance two. Up to relabeling it is $t_X t_Y O$ with $X=123456$ and $Y=123478$ or $123789$. In each orbit the script checks that every supported old vertex receives a unique coordinate, and that the neighbors of $O$ in the support are exactly the permitted moves.

| Ordinary pairs left in $T$ | Records at $O$ | Available moves | Size of support |
| --- | ---: | ---: | ---: |
| 18 | 5,775 | 18 | 128 |
| 12 | 30,800 | 3 | 6 |
| 6 or 0 | 67,410 | 0 | 1 |

For an **ordered** old edge $UV$, use the following coordinates in its chart.

| Vertex | Coordinate |
| --- | --- |
| $a,b$ | $U,V$, respectively |
| Old common neighbor of $U,V$ | Itself |
| Vertex on the $a$ side supported at both ends | $A_V$ |
| Vertex on the $b$ side supported at both ends | $B_U$ |

Why the opposite subscript? In the chart at $aU$ the entries touching $V$ are the neighbors of coordinate $V$. Applying $s_{UV}$ moves these into the neighborhood of $U$, fixes the 36 common neighbors and sends $A_U$ to $A_V$. The other side already has the correct coordinates. Reversing $UV$ applies $s_{UV}$ throughout. These two closed neighborhoods occupy $2\cdot463-38=888$ places.

## The places left over

There are 103,560 coordinates $T$ left at $UV$, distinct from and adjacent to neither endpoint. Their new vertices touch neither anchor. Start with records $(U,V,T)$.

* Reverse the edge by $(U,V,T)\sim(V,U,s_{UV}T)$. Use this rule even when there is no other move.
* If $W$ is adjacent to all three tables $U,V,T$, replace $U$ by $W$ and apply $s_{UW}$ to $T$. The other end stays fixed. Allow the same move at either end.

Call these common neighbors $W$ the visible cells. The 36 candidates form a six-by-six grid. At $O,V=t_XO$, write $D_Z=t_ZO$ for such a cell. Its two switches to the ends have marks $Z$ and $X+Z$. Thus the orbit argument works here too.

| Visible cells | Places per chart | Old vertices in the support | Old edges in the support |
| ---: | ---: | ---: | ---: |
| 0, before the repair | 92,160 | 2 | 1 |
| 1 | 10,800 | 3 | 3 |
| 6 | 600 | 35 | 280 |

To reproduce the count, list all neighbors of the 36 cells, discarding the 888 occupied places. The multiplicity is the number of cells seeing each place. In all 600 six-cell cases the pattern is unique. Choose two parallel lines and distribute the six perpendicular lines between them, three to each. There are $2\binom62\binom63=600$ such patterns.

For the support check it suffices to fix one visible cell $D_Z$, with $X=123456$ and $Z=123457$. Every neighbor of that cell has the form $t_Z t_R O$ for a cut $R$. Permute the letters within the four classes of membership in $X,Z$. The counts from each class in $R$, up to taking its complement, leave five representatives after removing occupied positions. For each orbit the script checks the following.

* Every directed edge gets one coordinate, and every edge induced on the support occurs in both directions.
* The old vertices in the support adjacent to both starting ends are precisely the visible cells.

For no visible cell, reversal by itself gives the two orientations. For one cell the support is a triangle. The largest case admits a short explanation.

## Why eight letters appear

Take the six cells where a letter in $456$ is replaced by $7$ or a letter in $123$ by $8$. The other patterns are relabelings. Put

$$
D=90ab,\qquad P=1238,\qquad Q=4567.
$$

Write $D+i+j$ in cell $(i,j)$ of a four-by-four board with rows $P$ and columns $Q$. The cut $X=123456$ is the cell $(8,7)$ by complementation. The six visible cells are the rest of its row and column.

On the eight letters of $P\cup Q$, represent a swap $ij$ by the ordinary pair within a side and by $D+i+j$ across sides. These 28 marks have exactly the overlap parities of ordinary pairs. Also the marks of $ij$ and $jk$ sum to that of $ik$. The seven consecutive swaps therefore satisfy the adjacent-transposition presentation of $S_8$, and conjugation acts on all 28 marks by the usual permutations. The available switches generate this group. The six differences from $X$ give the swaps from $8$ and $7$ within their own sides, and $X$ itself gives a crossing swap.

The stabilizer of $O$ preserves the split, because the twelve internal marks are exactly the ones in $O$. Conversely, within-side swaps fix $O$. To exchange sides match the letters with four disjoint pairs $p_i$. Then

$$
\prod_i t_{D+p_i}=\prod_i t_{p_i}.
$$

The four marks on either side are pairwise perpendicular. On expanding, the extra terms cancel since $\sum_i p_i=D$ modulo complements. Thus exchanging sides fixes $O$ as well.

The orbit therefore consists of the $\binom84/2=35$ unordered splits into fours. All sixteen single exchanges give neighbors. Every other split needs two disjoint exchanges. Their marks overlap in four letters and yield a nonneighbor. This proves that the support is exactly the folded Johnson graph on eight letters, with $35\cdot16/2=280$ edges.

## Two octahedra instead of three

Temporarily keep every entry with no visible cells private to its edge. Let $w$ be the new vertex just described. In the proposed link $L(O,w)$ the sixteen old neighbors form the board. Take $V$ at $(8,7)$ and $J$ at $(1,4)$, corresponding to the cuts $123456$ and $235678$. These cells are nonadjacent.

To find their common neighbors, read the 462 neighbors of the coordinate of $w$ in the chart at $OV$. Retain the ones also occurring at $OJ$. The result is two old vertices, two from each side and six from the 35-point supports. They induce **two octahedra**. A nonadjacent pair with that many common neighbors in $\Gamma$ must have **three**.

We cannot simply add six vertices. Each must be next to $w$ in both charts, and all 462 positions around $w$ in each are already occupied. Even allowing separate components would not help. The existing paths put $V,J$ in the same component of $L(O,w)$. The obstruction concerns table components. The weaker condition on triangles alone does not prescribe these counts.

## A square supplies the missing six

Look at a private entry $T$ at $UV$. Let $m$ be the mark of $s_{UV}$. Apply this rule when $m\in T$ and $U,T$ share six marks.

**Draw the letters in the coordinates of $T$.** In those coordinates the six marks are a perfect matching, by the [table distribution](BinaryTables.md#the-tables). The mark $m$ is a pair outside this matching. It joins two matched pairs $p,q$. Join their two unused ends as well. This gives the mark

$$
n=m+p+q.
$$

The two pairs $m,n$ are disjoint in these coordinates. Their switches commute and both fix $T$. In the coordinates of $U$ they are cuts differing by two exchanges. Indeed $p,q$ are disjoint ordinary pairs there, and each crosses $m$. Thus the four old vertices

$$
U,\quad V=t_mU,\quad K=t_n t_m U,\quad J=t_n U
$$

form an induced square. **Use the same entry $T$ on all four edges.** Both switches fix $T$, so switching the starting corner transports its matching and recovers exactly this square. All four vertices share six marks with $T$. There is no visible cell at any of the four edges. This identification therefore creates no extra old neighbor inside a chart.

There are $62370\cdot60/462=8100$ such entries per old edge. At $U$ each of the 62,370 possible tables has 60 marks outside $U$, and those possibilities distribute equally by symmetry over the 462 edges. The repair merges entries four at a time.

## Checking that the charts agree

It remains to check adjacency between new vertices. The following finite check includes the square repair.

1. At a spoke $aO$ use the two nontrivial side representatives above. Test all 462 neighbors of each, comparing coordinates at every shared spoke. A singleton needs no comparison. The side $b$ is identical.
2. At an ordered old edge $OV$ use the same two side representatives, now with $X$ fixed, and their images under $t_X$ for the other side. These suffice because the permutations preserving the halves of $X$ are transitive on the second cuts of a given folded distance. Add the five representatives for entries touching neither anchor.
3. For each of these nine, test all 462 neighbors and compare at **every shared directed edge**, including disconnected overlaps. Any square paired with a listed type is tested from that type. Two squares use constant coordinates, so their comparison never changes. A remaining private entry occurs only at one undirected edge. Reversal is a common automorphism.

There is one comparison between kinds of charts to check too. If two vertices share a spoke and an old edge chart, they lie on the same side. Their coordinates there agree up to applying the same switch to both, by the opposite-subscript rule. Together these arguments cover every positive comparison, which is enough to protect the nonedges as well.

The [script](edge_patch.py) gives 2,019 spoke comparisons and 25,242 directed table-edge comparisons. These are the counts after the square rule, before the four-dimensional cube. The graph is specified by these rules. The script does not allocate trillions of vertices.

| Quantity | Count |
| --- | ---: |
| Old vertices and the two anchors | 104,450 |
| New vertices on each side | 7,581,718,480 |
| New vertices touching neither anchor | 2,163,925,463,040 |
| Total vertices after the repair | 2,179,089,004,450 |
| Core edges with their entire links checked | 24,336,385 |

For each side multiply the entries per spoke by 104,448 and divide each contribution by its support size. For the other new vertices multiply the number of old edges by $84060+8100/4+10800/3+600/280$.

## Why these six identifications work

At the 35-point vertex $w$, denote its coordinate at $OU$ by $T_U$, for a cell $U$ of the board. In a prospective table link at $O,w$, start the star of $V$ at the table $T_V$ with its chart labels. Such a normalization is possible because switches move any table to any other, and letter permutations give all symmetries of its cut neighborhood by the [grid argument](TenSquares.md#carrying-the-labels).

For adjacent board cells $U,H$ the change from one star to the next, acting on coordinates from right to left, is

$$
s_{UH}\, s_{T_U H}.
$$

Indeed the first switch to act exchanges the two centers and fixes their 36 common neighbors. The second sends $T_U$ to $T_H$ and $H$ to $U$. It carries the common labels to the ones prescribed at $OH$ by the record rule. For a side using the unchanged subscript, the label is already adjacent to both $U,H$ and the second switch fixes it. The 36 common labels and the opposite center determine the rest of the new star uniquely.

The script follows these maps around the board. It checks path independence on all 528 marks, then compares the predicted overlaps with the actual shared entries. From one cell, all six adjacent cells give 36 and all nine diagonal cells now give 18. For a diagonal the extra six have **identical coordinates** in the two charts. They are exactly the new square identifications. Symmetry of the split gives the same test from every cell. This checks overlaps of stars, leaving comparisons between points in different stars and the completion of the link open.

## A second obstruction

Move the test to one of the new square vertices $s$. In $L(O,s)$ examine its two old neighbors $V,J$. This time there are **14** common neighbors, ten square vertices and four from 35-point supports. They form two octahedra and two isolated vertices. The same saturation argument rules out a completion that keeps all these names distinct.

Place $V$ at the coordinate of $s$ in the $OV$ chart. In $\Gamma$ there is exactly one nonneighbor of this center adjacent to all fourteen entries. The script finds it by testing the 462 neighbors of any one of the fourteen. This determines the four missing positions. Two share 18 marks with $O$ and six with $V$. Two have the reverse counts.

**Exactly four ways of matching these positions survive the local star test.** Put each center at the ordinary table by switches. To match the two lists of fourteen cuts, write a column for each letter giving its fourteen membership bits. Complementing a cut flips one row in every column. Once the image of one column is known, the row flips are determined. Match equal columns in every possible way. There are four distinct induced matches on the missing positions.

## Four commuting switches

There is a uniform way to choose a match. Work at $O,V=t_XO$. Partition the twelve letters into three fours $A,B,C$, with $X$ taking two letters from each. There is a unique table $P$ whose ordinary pairs are precisely the pairs within the parts. Existence follows by relabeling an 18-pair example. Uniqueness follows since there are 5,775 such tables and just as many partitions.

Draw a four-dimensional cube, with one direction for each of

$$
X,\quad X+A,\quad X+B,\quad X+C.
$$

Any two of these cuts have even overlap, so the switches commute. For each subset of the directions, let $g$ be the product of its switches. Put the old vertex $gO$ at that corner and **write $gP$ beside it**. The sixteen vertices induce a cube, as checked on one representative. Make two new vertices on that support.

* On each directed edge the first takes the label at the **start**.
* The second takes the label at the **end**.

Reversing an edge changes the label by the switch along that edge. At the original edge the coordinates $P,t_XP$ have intersection counts $(18,6)$ and $(6,18)$ with the two ends. They were private. A visible cell would be a common neighbor of two tables sharing only six marks. The four directions fix the three blocks as binary vectors since every overlap with a block is even. Thus the endpoint with overlap 18 recovers the partition in its own coordinates, and adding its blocks to the edge mark recovers the same four directions. There is no ambiguity on restarting.

Permutations within the halves of $X$ are transitive on the partitions. Splitting each half into three named pairs and forgetting the names gives

$$
\frac{1}{3!}\left(\frac{6!}{2^3}\right)^2=1350
$$

choices. Each gives two coordinates, now shared over 32 edges. The script checks all positive comparisons for each orientation against all types, including other cubes. These give 664 directed comparisons per orientation. The four missing places at the square vertex acquire one of the four allowed matches. The revised construction has **2,115,980,543,650 vertices** and the same 24,336,385 certified links.

## Where the argument stops

For a new vertex $s$ supported at an old vertex $U$, take two nonadjacent old neighbors of $U$ in that support. Count their common neighbors in $L(U,s)$. Every such pair in the revised patch now passes the test. The script finds either three isolated points or three octahedra. It uses the earlier representatives plus the two cube orientations and a square representative. Relabeling the two halves of $X$ gives an orbit of size 8,100 for that square representative, exhausting the type.

**Counts alone do not identify a link.** [Four swaps](FourSwaps.md) now give the unique relative labeling of the four stars at a cube corner. [Two copies](TwoCopies.md) complete 33 more links around any one cube, and [six pairs](SixPairs.md) give a further identification that repairs the overlap across its diagonals. [The 128 neighborhoods](Spokes.md) give the first larger support. [Four ends](FourEnds.md) shows why subsequent changes of name preserve all the original core links.

Run `python3 -B edge_patch.py` with ordinary Python 3 and assertions enabled. For the board example use $V=t_{123456}O$, $J=t_{235678}O$ and $T_V=t_{123457}t_{123678}O$. The first switch to act on $O$ is the one on the right. These are finite calculations subject to human review.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
