# What multiplication can specify without an input

[Overview](../FirstDirection.md) · [Pointed curves](OneMark.md) · [Ordered ranks](../AxisMoments/one_end_ranks.py) · [Eight-index calculation](../AxisMoments/tree_eight.py)

**Proposed classical argument for review · 13 December 2026.** The first result applies invariant theory. The next two use finite comparisons with a reference. For a separate argument through 35 vertices in the vertex algebra setting see [one marked point](OneMark.md).

## 1. An exact test for the first symmetry

Let $P$ be the 196,883-dimensional space perpendicular to the energy vector in weight two, with a positive real inner product. Write $f(x,y,z)=(x*y,z)$ for its symmetric primary multiplication tensor. Let $G$ be the group of real orthogonal transformations preserving $f$.

Put a copy of $f$ at every trivalent vertex. Join two slots by summing over a common orthonormal basis. Loops, parallel edges and disconnected graphs are allowed. Closed diagrams produce numbers. A diagram with one free end produces a vector, without supplying a vector as input.

For example the smallest possible vector is $\sum_i e_i*e_i$. Its pairing with $x$ is the trace of multiplication by $x$, which is zero here. How far do such cancellations extend?

Let $S$ be the real linear span of **all** the one-ended outputs. Then

$$
S=P^G,\qquad
 G\ne\{I\}\quad\Longleftrightarrow\quad S\ne P .
$$

The inclusion $S\subseteq P^G$ follows from invariance of the ingredients. For equality use [Regts, Theorem 3](https://arxiv.org/pdf/1106.6197#page=5). In his real vertex model give a vertex weight equal to the corresponding entry of $f$ at valence three and zero at all other valences. Symmetry makes the order of colors immaterial. Its orthogonal stabilizer is exactly $G$. The degree-one part of the theorem identifies the image of fragments with one open end with the entire fixed space. Closed components contribute only scalar factors. The equivalence follows from faithfulness on $P$.

**Vanishing of every vector would be stronger than needed.** Even a single nonzero direction perpendicular to the entire span would suffice. And $S$ is closed under $*$ by attaching a new cubic to two outputs. The [dimension bound for proper subalgebras](../AxisMoments/ReversedDirections.md#a-dimension-estimate) under the primary traces gives a gap. Either the span has dimension at most 122,229, or it has dimension 196,883. The [two-vector result](TwoVectors.md) does not imply that its two generators can be obtained without inputs.

Passage from a table symmetry to a symmetry of the theory uses [reconstruction](Orbifold-next.md). None of these observations identifies the full group from one unspecified symmetry.

## 2. How to transfer a short identity

Let the reference be the known positive real Moonshine cubic. Suppose all closed diagrams of cost at most $2L$ have the same values for a candidate positive real cubic. Cost counts cubic vertices, including multiplicities. Permutations, metric pairings, identity wires and projections averaging a fixed set of permutations cost zero. Both spaces have the same dimension.

An identity between diagrams with the same ordered free indices and at most $L$ vertices in each term transfers. Take the squared length of the difference by joining like indices in two copies. All terms are closed and cost at most $2L$. Vanishing of that squared length implies the tensor identity in the candidate by positivity. This does not presume a common basis or a candidate group action.

For the reference, the following numbers are the dimensions of the Monster invariants in ordered tensor powers of $P$. They are character averages of $\chi_P^j$.

| Free indices $j$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Dimension | 1 | 0 | 1 | 1 | 6 | 26 | 196 |
| Sufficient cost of spanning diagrams | 0 | zero space | 0 | 1 | 2 | 5 | 6 |

Here are reproducible checks. Use $\sqrt3 f$ for integer contractions. The scale does not change spans. At four take the three pairings and the three trees. At five take the 25 forests consisting of ten edge-plus-tripod diagrams and fifteen connected trees, then one pentagon. The respective Gram determinants are 737,195 and 382,709 modulo 1,000,003. At six the [ordered six calculation](../AxisMoments/ordered_six.py) finds a nonsingular minor of size 196 among forests, hexagons and pentagons with a fork. See [the companion proof](../AxisMoments/Fourth.md#the-short-lists) for the trace reductions. In each case the character dimension gives the upper bound over characteristic zero. A nonzero modular minor gives the lower bound.

## 3. A result for arbitrarily large diagrams

Suppose closed agreement holds through **24** vertices. Build a diagram by combining two pieces at a time. At a step take their tensor product and make any specified contractions, including the intended internal edges. Suppose each finished piece has at most six unjoined indices, counting the final output if present. Begin with cubic vertices, wires, or pieces of cost at most six with this same boundary condition.

At each step keep just the coefficients of the piece in the reference spanning list for its remaining indices. Two lists cost at most twelve together. Their contraction is Monster-invariant in the reference, so it has an expansion in the next list. By §2 with $L=12$ that expansion holds in the candidate too. Inducting over the construction proves that all such one-ended outputs vanish, regardless of the total number of vertices. Crossed wires impose no extra cost.

This is a restriction. Subdivide one edge of the [McGee graph](https://mathworld.wolfram.com/McGeeGraph.html) and attach the output to the new vertex. Use the 24-cycle with chords of offsets $(-12,7,-7)$ repeated eight times, subdividing the edge from 0 to 1. Every set of 7 to 18 vertices has at least seven crossing edges, even ignoring the output. A smallest node of a binary assembly tree with at least seven vertices must have 7 to 12 vertices if all starting pieces have at most six. This contradicts the required cut size.

The [cut certificate](check_one_cut.py) enumerates subsets of a 14-vertex cover away from the new vertex. The other ten old vertices are independent. For each cover subset, sort the boundary increments of adding those ten vertices to minimize the boundary at each size. Complementation handles sets containing the new vertex. This is an obstruction to that assembly method only. The diagram itself is covered by the next argument.

## 4. All one-ended diagrams through 25 vertices

Now assume closed agreement through **36** vertices. This is the hypothesis supplied by the project's [proposed genus-19 comparison](Genus19Proof.md#what-this-says-about-multiplication) in its setting. The graph argument can also be read independently with this finite list of equalities as input.

Discard closed components. The number of vertices is odd by counting incident half-edges. Through 17 vertices vanishing transfers directly by §2, since the reference has no fixed vector. For 19, 21 and 23 vertices remove a connected piece at the output, of size $r=1,3,5$ respectively. Its boundary to the remaining 18 vertices is at most $3r-2(r-1)-1=r+1$, hence at most six. Replace the remaining tensor in the reference by its short expansion. The remainder can be disconnected. This identity transfers since both sides cost at most 18. Reattaching the root piece leaves cost at most eleven, which has already been settled.

At **25 vertices** grow the root piece in breadth-first order to exactly seven vertices. If there is an extra internal edge beyond a tree, the same estimate drops from eight to at most six. Otherwise the seven vertices form a complete binary tree of height three with eight free inputs and one output. The only part of the remaining 18-vertex tensor that contributes is its average under all swaps of the two branches at any of these seven vertices. This follows from symmetry of multiplication, with no associativity assumption.

Write $H$ for this group of order $2^7$. In the reference the averaged remainder belongs to

$$
\left(\operatorname{Sym}^2\big(\operatorname{Sym}^2(\operatorname{Sym}^2P)\big)\right)^{\mathbb M}.
$$

The computation below shows that this space is spanned by $H$-averaged diagrams of cost at most ten. The expansion therefore transfers by §2. Reattaching the seven vertices gives cost at most seventeen. **This proves the conditional vanishing through 25**, including the subdivided McGee graph.

## 5. The eight-index computation

The [calculation](../AxisMoments/tree_eight.py) uses the same data and normalization as [the earlier four-by-four proof](../AxisMoments/Fourth.md). Starting with the primary character, iterate $\chi(g)\mapsto(\chi(g)^2+\chi(g^2))/2$ three times. Averaging the result over the group gives dimension **424**. There is no claim that these 424 tensors suffice for an arbitrary eight-wire cut. The complete binary tree at the output is what permits this projection.

* Take the forests and single-cycle components with at least six cycle vertices from the earlier lists. Use every component combination with eight leaves in total. These 18 shapes cost at most eight. For each shape, take the $8!/128=315$ arrangements of its leaves on the tree and identify choices equivalent by automorphisms of the shape. This leaves 718 columns, whose Gram rank modulo 1,000,003 is 413. The modular rank alone gives a lower bound on the real rank.
* Add a graph consisting of two endpoints joined by three paths with two, three and three intermediate vertices. Each intermediate vertex has one external leaf. Use arrangements for which the first four leaves form initial segments of the three paths from one endpoint, up to swapping sides. The last four then form initial segments from the other endpoint. This gives 27 additional columns after identifications.
* The 745-column Gram matrix has rank **424** modulo the prime. Thus these diagrams span the required real reference space.

Here are details of how the two parts of the Gram calculation fit together. For the short-short and short-long entries enumerate matchings of the two sets of eight leaves up to the two diagram automorphism groups, with orbit multiplicity. For each matching accumulate the closed value for every tree arrangement on the right and its image on the left. If a column represents $s_i$ of the 315 arrangements, the entry is $128s_i s_j$ times the inner product of the **averaged** tensors. Indeed every pair of specific arrangements has 128 compatible matchings.

For two long columns a direct pairing would cost twenty. Instead cut each graph across the three paths into two five-vertex trees. Either match the two sides in parallel or interchange them. In each case independently match the four leaves of each half respecting their two pairs, summing over eight permutations per half. The two resulting sums are tensors with six free indices. Pair them using the inverse Gram matrix of the ordered six-index basis. All needed evaluations here have cost at most $5+5+6=16$. The two orientations exhaust the $2\cdot8^2=128$ group elements. Multiply their summed value by $s_i s_j$ to obtain the same normalization as before. All modular inverses used in these pairings exist by the minor check. This is why the calculation needs closed reference evaluations only through 18.

## Reproduction

Use Python 3.9 or later with assertions enabled. Obtain the [GAP Character Table Library 1.3.11](https://files.gap-system.org/pkg/ctbllib-1.3.11.tar.gz). From the directory containing its extracted data file named `ctomonst.tbl`, run the scripts below with paths adjusted to the checkout. The parser checks the data hash. No GAP executable is required.

~~~sh
python3 -B /path/to/checkout/Classical/AxisMoments/one_end_ranks.py
python3 -B /path/to/checkout/Classical/AxisMoments/tree_eight.py
python3 -B /path/to/checkout/Classical/Notes/check_one_cut.py
~~~

The graph comparison does not establish the hypothesis of agreement through 36. It also gives no decomposition theorem for arbitrary diagrams. A [finite representation-theoretic alternative](FusionPaths.md) makes that second difficulty explicit.
