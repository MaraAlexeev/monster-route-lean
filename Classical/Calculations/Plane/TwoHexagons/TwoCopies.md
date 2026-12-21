# One cube, two copies, 33 more links

[The original construction](EdgePatch.md) · [Why four swaps are forced](FourSwaps.md) · [The next obstruction](SixPairs.md) · [Calculation](sixteen.py) · [Output](sixteen-checks.txt)

Draw a cube with four directions. It has sixteen corners. Join two new points $S,E$ to each other and to every corner. This gives **33 edges**. The question is whether they can all have the same prescribed geometry around them, given the decisions already made on the edges of the cube.

**Proposed result, with finite checks.** Take any one of the [four-dimensional cubes](EdgePatch.md#four-commuting-switches) of the original construction. We can complete all 33 links simultaneously while preserving the 24,336,385 original core links. A link is the graph induced on the common neighbors of an edge. Here each required link is a copy of the same [104,448-vertex table graph](BinaryTables.md#the-tables) $\Gamma$. The graph may gain edges between existing vertices when no certified link specified their adjacency. No original vertices need to merge for this result.

The construction uses two copies of the original drawing. The main point is how to place one on top of the other. Changing direction takes just **four swaps**.

![Twelve letters in three blocks. Two cuts differ in the first block. Exchange the letters inside the four pairs in the other two blocks.](FourSwaps.svg)

## The labels

The [original core](EdgePatch.md#what-to-build-first) consists of the edge $ab$ and all its common neighbors, one for each table. Call these tables the old vertices. Every edge of the core has a chart, a copy of $\Gamma$ already filled with labeled vertices. We use *fresh* for vertices outside that core, even when they already have names in the original construction.

Take three blocks $A,B,C$ of four letters each. Split each into two pairs. One pair from each block makes a cut. Its complement gives the same cut, leaving four possible directions. Let $O$ be the table of all pairs. Write $t_x$ for the switch of a cut $x$. The sixteen corners are $gO$ for the sixteen products $g$ of distinct direction switches. These switches commute. At a directed edge

$$
U=gO,\qquad W=g t_x O
$$

the two fresh vertices $S,E$ already have coordinates $gP,g t_xP$. Here $P$ is the partition table with the eighteen internal pairs of the three blocks. Each vertex occurs on precisely the 32 cube edges, in either orientation.

Take a second copy of the original construction. Call its anchors $a',b'$. Identify them with $S,E$ and identify the sixteen old cube corners with their namesakes. Retain just the **33 desired links** of this copy, their endpoints, the 33 edges themselves and the edges joining each endpoint to each vertex in its link. Discard everything else from this copy, including any other edges between retained points.

## Four swaps

Choose a reference direction $r$. When comparing it to another direction $x$, choose the two halves to differ in one block. Exchange the letters within all four pairs in the two unchanged blocks. Call this permutation $h_{rx}$, with $h_{rr}=1$. Let $d$ be the involution exchanging $O$ and $P$ given by

$$
d(z)=z+b(z,A)B+b(z,B)A,
$$

where $b$ is the parity of intersection and addition is symmetric difference modulo complements. Apply it to the marks in a table. On a cube edge of direction $x$ put

$$
F_x=d h_{rx}.
$$

Both factors preserve the four directions, so $F_x$ commutes with every cube switch. It sends the coordinates of $S,E$ to $U,W$, the coordinates of $a',b'$ in the second chart. Reversing the edge changes both charts by $t_x$ and gives the same identification.

Why is this a natural choice? Changing directions twice cancels the swaps made twice. In symbols $h_{yz}h_{xy}=h_{xz}$. Changing the reference therefore relabels the entire second copy by a single permutation fixing all sixteen corners. [Four stars from four swaps](FourSwaps.md) proves the stronger statement. Given the original shared entries, labeling one star forces the relative labeling of the other three. That is a statement about these stars only.

## Which vertices to identify

On a directed cube edge take every coordinate $T$ adjacent to at least one of the two pole coordinates. Identify its vertex with the vertex having coordinate $F_x T$ in the second chart. This uses

$$
462+462-36=888
$$

places, including the two poles because they are adjacent. Make no other identifications. The second cube-edge charts specify names here. We do **not** retain their entire edge sets.

There are two possible mistakes. A vertex might acquire two names by different paths. Or the same name might occur at a corner in one drawing but be missing at that corner in the other. The following finite test excludes both.

1. Start at $O,V=t_r O$. In the first copy read [every record](EdgePatch.md#the-places-left-over) of each of the 888 places, including the square and cube identifications. Record its full set of supported cube corners and its label on **every** directed cube edge between those corners. Every supported corner is on such an edge. None of the 888 places is an old core vertex.
2. In the second copy the image is an anchor, an old table adjacent to both ends, or [a vertex on one side](EdgePatch.md#the-two-sides). An anchor touches all corners. An old table touches the corners adjacent to it in $\Gamma$. For a side vertex read the full orbit of its one-sided record. Restrict to the same corners.
3. Compare the two sets of corners. On every directed edge in them, check that its own $F_x$ carries one label to the other. This includes disconnected pieces of support. Permuting the two pairs in one block gives the other three starting directions. Translating by $g$ gives all sixteen starting corners, since $F_x$ commutes with $g$.

Every comparison passes. Each chart map is bijective on its 888 places. The equality of **whole** records therefore gives a bijection of the represented vertices. A repeated vertex on one side occurs at exactly the same edge positions on the other. Count an occurrence with weight $1/k$ when its vertex occurs on $k$ directed edges. The $64\cdot888$ occurrences represent **26,394 distinct fresh vertices**, including $S,E$. Together with the sixteen corners these are the common vertices of the two constructions.

## Which edges to add

Take the union of the first graph and the retained part of the second. A link can fail in two ways. A new common neighbor can enter, or an edge can change inside the link.

**Membership.** The two graphs agree on incidences of shared vertices with the corners and poles. For the corners this was the support test. For the poles it follows from the chart isomorphisms. Every original neighbor of either pole is accounted for. Only the cube corners touch a pole in the core, and every other such neighbor must occur together with that pole in an original chart, necessarily on a cube edge. Thus an unshared original vertex cannot enter any of the 33 links.

Conversely every unshared vertex retained from the second graph touches at least one pole. If it touched two adjacent corners, it would have appeared on their edge among the 888 places. It has no other original core contacts. Thus it enters no original core link.

**Induced adjacency.** We must compare every pair of shared vertices in a target link whose adjacency was already prescribed by an original chart. The corners and poles have just been checked. Here is the rest of the calculation.

| Target link | Shared fresh positions in the comparison | Edges already present | Further edges needed |
| --- | ---: | ---: | ---: |
| $L(S,U)$ at one corner | 1,751 | 33,336 | 6,336 |
| $L(E,U)$ at one corner | 1,751 | 33,336 | 6,336 |
| $L(S,E)$ | 864 | 5,472 | 9,312 |

Each corner row omits its four old centers and includes the opposite pole. The central row omits the sixteen old corners. To reproduce the corner row at $O$, use $F_x t_x$ on the neighbors of the start pole and $F_x$ on those of the end pole. The extra $t_x$ is the [opposite subscript](EdgePatch.md#the-two-sides) on the start side. To reproduce the central row, take the 36 common neighbors on each directed edge and apply $F_x$ directly. Return each position to **all** its original charts, including the spokes at $a,b$ and charts outside the cube. Within each original chart compare every pair using the 30-mark test on both sets of coordinates. The script checks nonedges as well as edges.

**Why different corners cannot give conflicting orders.** The second copy already guarantees internal consistency. There is also a short check on the new edges. Call the four incident cube edges arms. Two positions needing a new edge cannot appear on a common arm, since that chart would already decide their adjacency. If each sees at least two arms, they see complementary pairs. Only thirteen positions see exactly a specified pair of arms. In each of the three possible pairings the $13^2$ cross comparisons give 6, 12 or 18 common marks, never 30. So one endpoint sees a single arm. The support test shows that it touches just the two ends of that arm among the corners. The other endpoint misses the far end. This edge can be requested at only one corner.

At each corner the two pole links ask for 192 of the same new edges. A further 6,240 central edges have endpoints with no common corner. Thus the number added **between shared vertices** is

$$
16(2\cdot6336-192)+6240=205920.
$$

This proves the stated partial construction subject to the earlier core calculation and the checks above. Run `python3 -B sixteen.py` in this directory. It also runs the original construction and the four-swap formulas. [Transcript](sixteen-checks.txt).

## Why stop here?

A complete link can still be joined incorrectly to another complete link. Across a square the first version above gives 54 vertices of degree twelve where only zero, three or eighteen are possible in a full solution. [Six pairs and five rounds](SixPairs.md) explains the failure, gives a uniform repair and shows where uniqueness fails. It is still open whether we can fit the constructions for **different** cubes together and obtain the required geometry everywhere. The [seven-step comparison](OneCorner.md) also remains open.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
