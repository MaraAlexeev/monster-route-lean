# From eleven handles to thirty-eight cubic vertices

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research argument for review, December 15. This uses the geometric and sewing inputs of the [genus-19 proposal](../Notes/Genus19Proof.md), the [one-mark proposal](../Notes/OneMark.md) for the second statement only, and the [genus-eleven pencil](../Notes/Genus18.md). It needs no estimate at the middle separating divisor.

## What this would add

For holomorphic VOAs under the hypotheses of those notes, with central charge 24 and no weight one, the proposed consequences are

1. Every closed trivalent contraction of the weight-two multiplication and normalized invariant form agrees with the reference through **38 cubic vertices**, including after restriction to primaries.
2. Every one-ended primary diagram through **37 cubic vertices** gives the zero vector.

These extend the earlier ranges 36 and 35 by one possible size each. Neither assertion requires a positive real form. With positive real forms, equality of closed contractions through 38 also transfers tensor identities costing at most 19 vertices on each side by the squared norm argument of [OneEnd](../Notes/OneEnd.md). This result is much weaker than equality of the genus-twenty partition functions or vanishing of the full genus-nineteen one-point section.

## The useful cut

At genus twenty consider the difference of the normalized partition sections of $12\lambda$. At genus nineteen consider instead one theory's evaluation at a specified primary of weight two, a section of class $12\lambda+2\psi$. In either case the section has order at least two at **every** node. At nonseparating nodes use the previous genus and absence of weight one. At a separating node use the lower-genus equality of the two unmarked factors, or lower-genus primary vanishing on the marked side. The same sewing argument removes weight one. All orders are stack smoothing orders.

Consider a fixed group of $m$ edges cutting the dual graph into two connected subgraphs. After smoothing their internal edges suppose the first side is genus eleven. Assume $m+e\le10$, where $e$ is one if this side also contains the external mark and zero otherwise. Then the original section has **total order at least $24-2e$** in those $m$ edge variables.

Indeed a first nonzero homogeneous normal term, with the edges ordered and the second side fixed generally, supplies a nonzero section on the first side with class
$$
12\lambda+\sum_i a_i\psi_i+2e\psi_* -2\Delta_{\rm irr}.
$$
Here the star term is omitted when $e=0$. Each monomial contributes its own cotangent factors because each node equation transforms by a unit. The ordered graph residues give a constant contribution to the Hodge determinant. The nonseparating squares inside the first side remain by independence of parameters. On a genus-eleven K3 pencil through the general marks the degree is
$$
12\cdot12+\sum_i a_i+2e-2\cdot84=\sum_i a_i+2e-24.
$$
Nonnegativity proves the claim. Lower normal symbols vanish identically, hence also above the indicated graph after the further internal degenerations. Since $2m\le20-2e$, the coefficient with **every edge at weight two** must vanish. The same argument applies whenever one side of such a cut exists, even for curves with higher-valent vertices.

## Finding that cut

A connected trivalent graph with 38 vertices has genus 20. For 37 trivalent vertices and one free leg the internal graph has genus 19. Assume first that there are no bridges. A loop would force a bridge at its vertex. The internal graph has no articulation vertex because at most three incident edges must be distributed among at least two pieces, leaving a bridge. Parallel edges cause no problem.

Order the vertices so each proper prefix and complementary suffix is connected. To see this, order a cycle along a path obtained by omitting one cycle edge. Each remaining connected piece has at least two distinct neighbors among the ordered vertices by absence of an articulation. Take a path between two such neighbors with interior in the piece. Insert its internal vertices in path order between the earlier and later neighbor. Each internal position continues to have an earlier and a later neighbor. Repeat until done.

The first prefix has genus zero. Each later vertex except the last has one or two earlier neighbors counted with multiplicity, so the genus of the **induced** prefix increases by zero or one. The last vertex adds at most two. In either problem some proper prefix therefore has genus exactly eleven. For its complement of genus $h$,
$$
 g=11+h+m-1.
$$
This gives $m\le10$ in genus twenty, and $m\le9$ in genus nineteen with one mark, as required.

If there is a bridge, use its one-node cut instead. The smaller-genus side has genus $1\le h\le10$ in the closed case and $1\le h\le9$ in the marked case. Genus zero is excluded by trivalence and the total number of free legs. Even if the external mark is there, weight two on the cut would give at most four in marked weights on this side. This is impossible by the same pencil test. For genus one use plane cubics with degrees $(1,12)$ for Hodge and discriminant, and for two use bidegree $(2,3)$ on the quadric with $(2,20)$. Each admits two general marks among simple base points by independent evaluations on a smooth member and openness of the Lefschetz condition. For three through nine use the K3 pencil with at most two marks as in [OneMark §3](../Notes/OneMark.md). For ten only one mark is needed. Cut one more nonseparating handle at its first exponent $M\ge2$. The resulting genus-nine test with three marks has degree at most $120+2+2M-72M<0$ by the same argument as OneMark. Thus the bridge order exceeds two.

## Why this computes the contraction

See the [independent derivation](GraphCutReview.md) for the precise common frame hypothesis and a two-tree argument on the sphere. It gives a direct proof even if only the nonseparating double zero was assumed initially.

A section with double zeros at every node is divisible locally by the product of all smoothing squares. After removing this product, its value at a maximally nodal curve is intrinsic in the corresponding line. Mixed changes of coordinates and changes of local frame cannot supply a missing lowest coefficient.

Cut the graph to a spanning tree. At the cut edges take the simultaneous coefficient of the squares. On the sphere with distinct cut flags this is the paired sum of weight-two correlation functions, by the common sewing normalization of [HairFiniteGenus](../Notes/HairFiniteGenus.md) and [OneMark](../Notes/OneMark.md). We require compatibility with the geometric line on the ordered sphere. In the unmarked case the vacuum and weight-one terms cancel in the difference. In the marked case they vanish by the lower-genus input and $V_1=0$.

Let two sibling flags approach with separation $t$. In bubble coordinates the two differential squares contribute $t^4$. Order at least two means that the ordinary coefficient has at most a double pole. Its double-pole coefficient is the leading nodal value after removing $t^2$, holding one point fixed. The sphere amplitude then inserts $a_{(1)}b$ of weight two. Each extraction retains every unused order, so continue to the final three-point function. This gives the closed contraction or the contraction against the specified external primary. A regular frame change multiplies the terminal value by a nonzero scalar.

For primary edges subtract the normalized stress projection on each internal line. A stress insertion turns its vertex into a scalar multiple of the metric, leaving smaller diagrams and universal scalars, or zero against the external primary. Apply the lower-size results and use nondegeneracy on the primary space. Disconnected contractions multiply.

**Limit.** Double-pole extractions leave undetected terms with only simple poles. These contractions do not determine the full rational function. Next study a possible nonzero coefficient on a graph with higher-valent vertices and test the cut on resolutions of those vertices.
