# Four ends rule out a conflict

[How to read a table](EdgePatch.md#the-local-rule) · [The naming rule](ThreeRecords.md) · [Next drawing](ReverseTurn.md) · [Checks](edge-checks.txt)

**Result for review.** Start with two dots $a,b$ joined by an edge. Put the 104,448 tables of the twelve-letter graph $\Gamma$ around this edge. These tables and the two dots form the core. At **every** edge of the core, the graph on its common neighbors should again be $\Gamma$. The revised names work simultaneously on both sides and at all **24,127,488 edges between tables**. This is a computer-assisted partial construction.

Here is the idea. Joining names could make a line drawn on one page contradict a blank space on another. If one name belongs to a vertex touching neither $a$ nor $b$, the two pages would have to come from two edges with four separate ends. **Even one line between the ends of different edges would prevent the conflict.** The only shapes large enough to cause trouble are a cube and a board. A short count excludes both. For two names on opposite sides there is a direct test using twelve letters.

![Two edges require four separate ends. Even one cross connection prevents a conflict.](FourEnds.svg)

## What changed

A chart at an edge is a drawing of its common neighbors, including the edges between them. A spoke is the chart at $aU$ or $bU$ for a table $U$. The **support** of a new vertex is the set of tables it touches. We use the [original charts with the cube repair](EdgePatch.md), the [six-pair rule](SixPairs.md) and the [two new rules](ThreeRecords.md). The anchors use distinct names.

* A side vertex touches just one anchor. Each occurrence belongs to an old record. Join three 128-place records into one, or five six-place records into one, as specified by the new rules. The sets joined this way are disjoint and there is **no table edge** from one to another. Each pair of tables from different sets shares either 12 or 18 marks. The six-pair rule joins isolated places only.
* A middle vertex touches neither anchor. Its support stays the same. It is a single edge, a triangle, a square, a four-dimensional cube or the board of 35 tables.

Thus a side name cannot occupy two places in a chart or gain a new table edge in its support. Comparisons within one side in a table-edge chart repeat in a spoke. These [spoke comparisons](ThreeRecords.md#one-rule-across-all-the-spokes) are already checked. Comparisons with core vertices stay as before. Only two cases remain.

## Across the two sides

At a shared edge $OV$ use the letters of $O$ and write $V=t_m O$. Here $O$ consists of the 66 pairs, $m$ is an unordered six-six cut and $t_m$ adds $m$ modulo complements to every mark meeting it oddly. Read the two side labels $X,Y$ at **the same end** $O$, one in each spoke.

**Draw a line exactly in the following cases.**

1. The labels give the same four triples.
2. They give the same three fours.
3. They share one four and the remaining fours on each side cut those on the other side into pairs.

For example, $1234\,|\,5678\,|\,90ab$ and $1256\,|\,3478\,|\,90ab$ pass the third test. Here $0,a,b$ denote letters 10, 11 and 12.

**Derivation.** A cut $m$ is available to $X$ when $t_mO$ neighbors $X$. Both labels admit $m$. The [opposite subscript rule](EdgePatch.md#the-two-sides) gives chart coordinates $t_mX,Y$. Write $t_m X=t_nO$. We need precisely that $Y$ also admits $n$.

For three fours an available cut is a pair from one block together with a whole second block. The [two-switch identity](FourSwaps.md#why-the-four-swaps-are-forced) gives the return cut $n$ by replacing the pair with its complement in the first block. This accounts for all eighteen cuts. For four triples, take two of the three unions of two triples, modulo complements. They meet in three letters. In $t_m t_n O$ exactly the pairs internal to the four regions survive. A pair crossing regions changes by one of $m,n,m+n$ into a cut. The identities

$$
t_m t_n=t_n t_{m+n}=t_{m+n} t_m
$$

give all three returns. Reversing order gives the second label, with a different return at $m$. The [table counts](BinaryTables.md#the-tables) exhaust the possibilities. Cuts from a division into fours cannot meet in three letters. If they split the same block, orient them to include the same whole block. If they split different blocks, they meet evenly. Thus triples can match only triples, and $m,n$ recover the four triples.

In the fours case write $m=p+Q$ and $n=(P\setminus p)+Q$, with the letters grouped as $P,Q,R$ of size four and $p$ a pair in $P$. If the cuts split the same block of the other partition, the four regions recover the partition. Otherwise its unsplit block lies in one region and must equal $Q$ or $R$. Its two remaining blocks each join one pair of $P$ to two letters of the other four. Conversely, given a shared block $R$ and even crossings, a common available cut cannot split $R$. It would then take two letters from each other block in the second partition. If it splits $P$, its chosen pair has to be one of the crossing pairs. Otherwise the other blocks see one and three letters. Exchanging that pair for its complement therefore works.

**Why the answer persists.** The two labels of the same four triples have the same old support. At each step their available moves agree, and the same switch transports them. The [gift rule](ThreeRecords.md#one-rule-across-all-the-spokes) depends only on the triples and gives the same enlarged support. At any common center the three available cuts recover the triples by grouping letters that are never separated.

For three fours write the blocks as binary vectors modulo complements. They are the three nonzero elements of a plane. The eighteen moves meet every block evenly, and the two block exchanges permute the three vectors. Thus the same plane describes the label anywhere in its enlarged support. A change of table coordinates applies the same invertible map to both planes and preserves intersection parity. The test says the planes coincide, or share one nonzero vector with all cross pairings even. On eight remaining letters two different divisions into fours meeting evenly must cross in pairs. Hence any positive answer persists in every chart the two names share.

## The four ends

A disagreement between a side name and a middle vertex would give two table edges in the middle support. Pick one chart requiring a line and another forbidding it. Their side occurrences must lie in different old records, since each old record already passed the chart checks. So the edges have disjoint ends, with no cross edge, and each cross pair shares 12 or 18 marks. This immediately excludes a single edge, a triangle and a square.

We need one small count. Given a partition table $Y$ for three fours and a cut $z$, list the sizes of its intersections with the blocks up to order and complementation. Count the marks of $Y$ in $t_z O$.

| Profile | 024 | 033 | 123 | 222 |
|---|---:|---:|---:|---:|
| Ordinary pairs | 14 | 12 | 8 | 6 |
| Cuts | 16 | 6 | 4 | 0 |
| Total | **30** | **18** | **12** | **6** |

Count the internal pairs on each side of $z$. The cuts in $Y$ have profile 033 or its complement 114, by applying the [block involution](FourSwaps.md#the-rule-in-formulas) to pairs across blocks. Count the single exchanges in $z$ producing such a profile. For instance at 123 we can move the singleton to the two-block in two ways or move one of the pair to the three-block in two ways.

**Cube.** Its four commuting switches have marks $X,X+A,X+B,X+A+B$ with $X$ of profile 222. Their product is the block involution $d$. Indeed expanding the four increments on a mark $z$ leaves just $|z\cap A|B+|z\cap B|A$ modulo two. Thus two corners three steps apart share as many marks as $O,d t_XO$, namely six by the last column, since $dO=Y$. Any corner touching neither end of a disjoint edge is three steps from one end. The two distances differ by one and lie between two and four. Six is forbidden.

**Board.** Normalize the positive edge to $O,V=t_XO$ as in the [eight-letter board](EdgePatch.md#why-eight-letters-appear). Use

$$
X=123456,\quad D=90ab,\quad P=1238,\quad Q=4567.
$$

The middle label here is $Y=D\,|\,1237\,|\,4568$. The two cuts $123457,123678$ in the board example give exactly this partition. Reversing the edge fixes $Y$, since $X$ belongs to $Y$. Each possible end of the other edge must be a nonneighbor of $O$. On the board it takes two disjoint exchanges across $P,Q$. Their two-switch formula gives the partition $D\,|\,I\,|\,J$, where $I$ consists of the four exchanged letters and $J$ of the four left. Each takes two letters from each of $P,Q$. All these tables have 18 marks in common with $O$.

Read the side coordinate $T$ at $O$, reversing the order of the two ends if needed so that $T$ is also the coordinate compared with $Y$. Thus $T$ neighbors $Y$, and $X$ is available to $T$.

* **Four triples.** Two lie inside $X$ and two outside. The [gift rule](ThreeRecords.md#one-rule-across-all-the-spokes) must keep one outside triple and break up the other to produce $D$. At most one triple fits inside $D$. The remaining gifts are 7 and 8. One comes from $P$, one from $Q$. Each inside triple needs a specific one to make a two-two split, if it can do so at all. This leaves **at most one** candidate. An edge needs two.
* **Three fours.** The cut $X$ fills one block of $T$, splits another and misses the third. The [triangle rule](ThreeRecords.md#move-a-letter-around-the-triangle) moves one letter from each block. Producing $D$ outside $X$ requires three letters from the missed block and one from the split block. But adjacent partition tables differ by a single ordinary swap. To see this apply $d$ for $Y$ to the adjacent pair $Y,T$, obtaining $O,t_z O$. Now $|Y\cap t_z O|=18$, so the profile is 033. Hence $d(z)$ is an ordinary pair crossing blocks and $T=t_{d(z)}Y$. This swap must produce $D$ from the missed block, leaving the full block intact in $Y$. Yet $X$ has profile 033 in $Y$. There is **no candidate**.

This rules out every possible disagreement. Give two vertices an edge whenever some chart requires one. Every prescribed nonedge survives too. The total number of core charts is $1+2\cdot104448+104448\cdot462/2=24{,}336{,}385$.

## Finite checks and limits

[Across the two sides](across_sides.py) checks both types of first label against all 425 possible labels at the other anchor. [The board count](four_ends.py) checks the profile table, the 100 triple partitions and the six possible positive three-four labels. Both scripts start with twelve letters.

[A separate check](all_edges.py) tests intersections directly. Fix the edge, relabel within or exchange the halves of its cut, and take representatives of each side type, the board and both cube orientations. The script checks coverage of the orbits and compares with all 425 side choices. It verifies **11,085** comparisons across anchors and **12,336** directed comparisons with boards and cubes in both roles, including nonedges. They preserve even the number of shared marks. These are counts after symmetry reduction. The original edge construction and the earlier naming rules enter as inputs.

See [the transcript](edge-checks.txt) and [replay instructions](ReverseTurn.md#replay). The result preserves the core. A separate [opposite-turn argument](ReverseTurn.md) extends it at one chosen side vertex. Neither establishes the global existence of the required graph.

## One cube can be kept

This is a separate extension. Keep the [33 additional links around any one cube](TwoCopies.md) using the earlier names on its second copy. Apply the new side rules on the original core. A side record meeting a cube edge cannot acquire another cube corner from any of the other supports joined to it. The corner would have to share 12 or 18 marks with both ends, which the cube argument above excludes.

No board entry neighbors a pole. In the chart of a cube edge, the pole labels are $P,t_XP$, with profile 222 for $X$ in $P$. The board labels are the 600 partitions with profile 033, fixed by $t_X$. To count them choose the side containing the missed four, that four and the three letters on the other side to join the first remaining letter. This gives $2\binom64\binom63=600$, a single orbit containing the board example. Swapping two letters in $P$ can only produce profile 222 or 123. Thus no board neighbors $P$ or its image. [Independent check](no_board.py).

Any first-copy side vertex adjacent to a pole already occurs on a cube edge. Its corner and pole incidences are therefore unchanged, and two such names cannot merge. At any directed cube edge the start pole label shares just six marks with the end, so no neighbor of that label can neighbor the end. Hence its side neighbors all belong to the same anchor, and likewise for the other pole with the other anchor. No side vertex occurs in the central link of the two poles. In a pole-and-corner chart comparisons within one side repeat in the corner's spoke.

A new conflict with a middle vertex would require that its support contain the corner and an edge from another support joined to the side name. Both ends would have to share 12 or 18 marks with the corner. Edges, triangles, squares and cubes exclude this, and boards miss the poles. Entries private to the second copy impose no first-copy comparison. Thus these 33 links can be retained together. We make no claim about several cubes or about adding these links simultaneously with the [opposite-turn extension](ReverseTurn.md).

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
