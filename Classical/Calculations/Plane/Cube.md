# The shortcut across a cube

*AI-generated classical proof proposal for independent review · 15 December 2026 · [Illustrated article](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#cube) · [Checks](point_lines.py)*

**The question.** Can two steps replace three? We prove that a shortcut between two specified corners of a cube forces the five switches to detect every moved position. The same argument gives exactly 81 positions. No size, field or product order for arbitrary pairs of positions is prescribed.

## Draw the cube

Start with the three vertices and three sides of a triangle in the projective plane of order three. Write their six switches in cyclic order $a,b,c,d,e,x$. A further point on the closing side has switch $z$. All seven are involutions. Adjacent pairs on the hexagon, and $x,z$, have product of order three (they **braid**). Other pairs commute. These seven switches are all we need.

Write $u^h=h^{-1}uh$. A **position** is an image of $z$ under conjugation by the six triangle switches. Draw the edge from $z$ to $z^x$, and draw every image of that edge under the triangle group. A **step** follows any of the drawn edges.

Run once along the five-switch path, writing $g=abcde$. Take three moves

$$
x,\qquad x^{g^2},\qquad x^{g^4}.
$$

They commute. Starting at $P=z$, use each at most once. The eight subsets give eight corners, and using all three reaches the opposite corner $Q$. Reversing the path only exchanges the second and third moves.

![The three steps along the cube from P to Q, and the proposed shortcut through R.](../../Papers/figures/cube-shortcut.svg)

**Theorem.** The following are equivalent.

1. $P$ and $Q$ have a common neighbor $R$.
2. Every pair of positions that braid has a common neighbor.
3. Every position other than $z$ braids with at least one of $a,b,c,d,e$.

The second formulation relates two notions of proximity. The product of two switches can have order three, and their positions can be close in the graph drawn using the triangle alone. The special pair already braids, so the second condition suggests exactly where to test for the shortcut.

## Six places

We recall the [path calculation](TriangleDimension.md#the-path-and-its-translations) and the [stabilizer calculation](OnePair.md#what-a-relation-can-do). The path acts by adjacent swaps of six counters. A transfer $\delta_{ij}=e_i-e_j$ adds one in place $i$ and subtracts one in place $j$. The closing switch is a transfer $\delta_{61}$ followed by the swap $(61)$. Its action at zero gives $\delta_{16}$. The path fixes zero. The orbit of the edge therefore consists exactly of pairs differing by one transfer. These are also the pairs sharing a [six-point line](OnePair.md#the-six-lines).

The positions form the sum-zero integer lattice modulo the subgroup $K$ of transfers fixing $z$. Let $m$ be the common order of the elementary transfers in the triangle group, allowing infinity. To see why the order on positions is the same, the image of $K$ in the triangle group is normalized by the path permutations, by all transfers since they commute, and by $z$ itself. So this image is normal in the seven-switch group. As it commutes with $z$, it commutes with every conjugate of $z$, including all seven generators by connectivity and braiding. It is central.

If $k\delta_{ij}$ fixes $z$, its image in the group therefore equals the image of $k\delta_{i\ell}$ for a spare index $\ell$. Subtract to get $k\delta_{\ell j}=0$ in the group. This gives the two facts needed below.

* A multiple of one transfer fixes zero exactly when that multiple vanishes modulo $m$.
* In any vector belonging to $K$, all six entries are equal modulo $m$. Indeed, swap two places and subtract to obtain a multiple of one transfer in $K$.

For infinite order, read congruences as equalities. We have $m>1$ since $x$ moves $z$.

The path product $g$ sends each counter to its predecessor cyclically. Thus the three moves use the disjoint ordered pairs $16,54,32$. They commute, and every cube edge is an image of our first edge. The far corner is

$$
v=\delta_{16}+\delta_{54}+\delta_{32}=(1,-1,1,-1,1,-1).
$$

To see that the corners are distinct, let $r,s,t$ be the three moves. Each braids with $z$ and $z^r=r^z$, so the three single moves give distinct positions. Moreover $z^r$ and $z^s$ commute, so $z$ commutes with $z^{rs}$. If $z^{rst}=z$, then $z^{rs}=z^t$, which braids with $z$. This is impossible. Cancellation now distinguishes all eight corners. In fact $P$ and $Q$ braid by the elementary [four-node star calculation](CloseTriples.md#three-leaves-force-the-transfer-order). This proves 2 implies 1.

## Why one shortcut suffices

A shortcut writes the same position as a sum $w$ of two transfers. Four unit changes leave at least two places untouched. Since $v-w\in K$, its common residue is $1$ or $-1$ at an untouched place. Reverse both signs if necessary so that the residue is $1$.

Consider the three places with $v_i=-1$. Between them they received at most four unit changes. At least one received at most one. At that place

$$
v_i-w_i\in\{-2,-1,0\},\qquad v_i-w_i\equiv 1\pmod m.
$$

Hence $m=2$ or $3$. At $m=2$, the common residue makes $w$ zero modulo two. This identifies the opposite corners, which we just ruled out. Thus **$m=3$**, and $v-w$ kills the constant direction. The positions are precisely

$$
\{u\in\mathbb F_3^6:\textstyle\sum_i u_i=0\}/\langle(1,1,1,1,1,1)\rangle.
$$

There are $3^4=81$ positions. Every nonzero position has two consecutive entries that differ. Conjugate their adjacent swap back to the starting position. It becomes a swap with a transfer of $1$ or $-1$ on that pair, hence a path conjugate of $x$. It braids with $z$. This proves 1 implies 3.

## Where the fourth power appears

Conversely, [the five-switch calculation](OnePair.md#the-converse-and-the-geometry) gives precisely this quotient from detection. In this geometry every pair of distinct points has a common neighbor. For points on a line take a third point on it. Otherwise each of the six lines through the first contains two neighbors of the second. This proves 3 implies 2. In particular the opposite corners have **twelve** common neighbors. Their difference has three entries of each of two values, whereas a single transfer uses all three values.

Here is one shortcut explicitly. Go first by $\delta_{26}$ and then by $\delta_{46}$. The difference between the two routes is

$$
v-(\delta_{26}+\delta_{46})=(1,-2,1,-2,1,1).
$$

That is exactly the displacement of $(axcbed)^4$ in [Soicher’s presentation](TriangleDimension.md#the-fourth-power-and-the-converse). The shortcut explains why the word fixes this position. To make it the identity in the full group requires [a further argument with the other outside switches](AcrossTriangles.md).

## Why the cube must come from the switches

The full ternary plane model has 243 positions and fails detection. It contains an induced cube with a shortcut. In sum-zero coordinates modulo three append two zeros to each of the following rows.

| Subset | First four coordinates |
| --- | --- |
| Empty | $(0,0,0,0)$ |
| A | $(0,0,1,-1)$ |
| B | $(1,-1,0,0)$ |
| C | $(0,1,-1,0)$ |
| AB | $(1,-1,1,-1)$ |
| BC | $(-1,-1,-1,0)$ |
| AC | $(0,1,1,1)$ |
| ABC | $(-1,-1,1,1)$ |

Two rows differ by a transfer exactly when their labels differ by one letter. The last row is $\delta_{31}+\delta_{42}$. But moves A and C use overlapping pairs of counters. They cannot be the prescribed commuting moves. This example rules out replacing the specific cube by an arbitrary cube in the graph.

**A safe variation.** One may use any three distinct commuting conjugates of $x$ by the path group. Their underlying transpositions commute. Three disjoint pairs are equivalent to our choice by relabeling. If two use the same pair, they must have opposite orientations and the product is a double transfer. Distinctness and commutation give $m=4$. The remaining pair is disjoint. In this case the far corner is a permutation of $(2,2,1,-1,0,0)$ modulo four. A common shift preserving the sum must be even. Either choice leaves the same multiset of residues, with least absolute values summing to six. Two transfers cannot reach it.

The [script](point_lines.py) verifies this counterexample and counts the shortcuts for all triples of distinct commuting path conjugates of $x$ in four models. These checks are separate from the proof. The plane incidence rules alone allow models with no shortcut across the specified cube. The [smallest drawing preserving straight continuations](Antipode.md) gives one geometric reason to require the shortcut. Whether the plane itself motivates that minimum remains open.
