# Three squares determine a switch

[Start with five cubes](FiveSolids.md) · [The 40-point board](Forty.md) · [Six beads](SixBeads.md) · [Replay](cube_graph.py) · [Output](cube_graph.txt)

Erase the names from a drawing of five cubes. A point in the graph below records such a drawing, and an edge changes three of the cubes. **The graph itself determines the switch across every edge.** Interchange the ends of that edge. Whenever a second edge from one end completes a unique square with the first, exchange the other two corners of that square. Exactly one symmetry of the graph does this.

We can specify the symmetry by using just three well-chosen squares. The symmetry group of this graph is exactly the original binary group $L$. This result recovers the binary part of the Monster problem. It also tells us where the drawing runs out of symmetries. The extra switches $B,G$ need a larger setting.

## How to make the graph

In the [binary drawing](FiveSolids.md#from-cubes-to-letters), each of five slots holds a blank or one of three axes. The three axes make a triangle, meaning the three nonzero vectors of a binary plane. A mark has an odd number of nonblank slots. Its switch adds the mark if there are an odd number of different nonblank entries in common positions. All switches preserve the parity form.

Start at the five single-slot triangles $D$. Choose one axis in each of three triangles. Apply the switch at their sum $m$ to all five triangles, getting a neighboring drawing $t_mD$. Repeat in the triangles of the new drawing. Work with unordered triangles of unordered axes. In a changed triangle, the chosen axis stays. Each other axis is now a sum supported on all three slots. So the new drawing determines which three slots and axes changed.

This connected graph has 270 neighbors per point. The binary group acts on it. Indeed the individual axes stabilize $D$, permute the choices and together with the three-slot changes [generate $L$](FiveSolids.md#what-to-try-next). The stabilizer in $L$ can permute the five slots and independently permute the axes within each. The slot permutations follow from the four-root swaps in [the mirror calculation](FiveSolids.md#bringing-the-other-two-cubes-into-the-same-calculation), followed by axis permutations. We will need neither the graph size nor the order of $L$.

## A five-row count

At $D$ write two neighbors as words $m,n$ with three letters and two blanks. Write $k$ for the number of shared slots and $d$ for the number of disagreements on those slots. For distinct neighbors the number of common neighbors in the **whole** graph is

$$
\begin{cases}
18 & k=3,\\
2k-d & k=1,2.
\end{cases}
$$

For $k=3$ fix the unused two triangles. The [forty drawings](Forty.md) give the count 18. There are no more. Any extra common neighbor would omit at least one of the two fixed triangles and hence contain an active triangle from each drawing. In the binary six-space of the active slots two different decompositions share no triangle, and a triangle from one cannot be orthogonal to a triangle from the other. Indeed the perpendicular four-space of any triangle has just six marks, making the two remaining triangles uniquely. This also proves that the neighbors of $D$ using those three slots induce exactly the 27-word board.

For different supports, move the first neighbor to $D$ by applying $t_m$. The other becomes $R=t_mt_nD$. Use $0$ for a blank and label the three axes $1,2,3$, so $1+2=3$.

| $m$ | $n$ | All $c$ with $t_cD$ adjacent to $R$ |
|---|---|---|
| 11100 | 10011 | 11100, 10011 |
| 11100 | 20011 | 11100 |
| 11100 | 11010 | 11100, 11010, 10110, 01110 |
| 11100 | 21010 | 11100, 21010, 30110 |
| 11100 | 22010 | 11100, 22010 |

Here are instructions to verify the table by hand. The five rows exhaust the possible $(k,d)$ up to permuting slots and their axes. In each row $R$ retains only the $k-1$ triangles outside the union of the two supports. Thus the two neighbors are nonadjacent. A drawing $t_cD$ adjacent to $R$ must share two triangles with it. At least one must be a changed triangle. Read off every triangle of $R$ with one single axis and two weight-three marks. Its single axis and the entries **outside** that slot on either weight-three mark spell a unique candidate $c$. Discard repetitions. For instance in the last row the four active triangles have respectively zero, zero, one and one single axes, giving the two candidates.

Each candidate shares two triangles and a further axis with $R$, checked by the same addition rule. That suffices. In the six-space remaining after the two common triangles are removed, the triangle through the shared axis gives the three-slot change by the same reading rule. Its perpendicular then fixes the other two triangles. The [short script](cube_graph.py) also counts directly through all 36,315 unordered pairs of neighbors.

## Recovering the slots and axes

The ten connected components in the neighborhood are the ten boards. Two boards overlap in two active slots exactly when their maximum common-neighbor count is four. The complementary relation, one active slot in common, means the **unused pairs are disjoint**. This recovers the five slots. A family of four unused pairs intersecting pairwise must be the four pairs through a single slot. These five stars are intrinsic.

Now fix a slot $i$. Between boards sharing just $i$, the count two versus one detects equality of the symbol there. This partitions each board using $i$ into the three classes giving its three symbols. We still have to synchronize these classes. Between boards sharing two slots, the count four means agreement at both. Any prescribed symbol at $i$ can be tested this way, by matching the other shared symbol too. Thus all six boards using $i$ agree on the three classes, up to one global relabeling at $i$.

It follows that a symmetry fixing a vertex acts on its neighbors by slot and axis permutations. All such permutations are already supplied by $L$.

## Three squares suffice

A pair of neighbors has just two common neighbors if and only if $(k,d)$ is $(1,0)$ or $(2,2)$. In either case the two switches commute, so the other corner is $t_mt_nD$. The switch $t_m$ exchanges the ends of its edge and also exchanges the other two corners of every such square.

At an edge with $m=11100$, select these three other neighbors.

~~~text
11100     the edge
22010     first square
20201     second square
01022     third square
~~~

The five columns have five different patterns of blank positions, and each column shows at least two distinct nonblank symbols. Therefore a symmetry fixing the center and these four neighbors fixes every neighbor. If a symmetry fixes a point and all its neighbors, it also fixes the far corners of the three unique squares at any outgoing edge. At the next point we have exactly the same four-row test, transported by $t_m$. The fixation propagates through the connected graph. Thus the stabilizer acts faithfully on the neighbors. In particular every graph symmetry comes from $L$, and the indicated edge and three square exchanges specify $t_m$ uniquely.

**Two such squares cannot suffice.** Both unused slots would need two distinct symbols each. Thus both auxiliary rows would have to use both unused slots, giving type $(1,0)$. No active slot then shows its other two symbols. Interchanging those two fixes all the prescribed corners.

The original $L$ action is faithful as well. An element fixing the graph fixes $D$, acts there by a permutation of slots and axes, and therefore fixes those axes individually. They span the binary space. The graph is an explicit construction of this part of the symmetry group from three-slot changes. We have not classified all abstract graphs having only the stated local counts.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
