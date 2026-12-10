# How much of the metric is forced by a meeting?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

A private check on [the distance argument](HairDistances.md) and [the description of the branches](HairAxisGeometry.md).

Keep the geometry of each family, the complete list of Leech frames on it, the identification of all 24 positions whenever three families meet, and even **every distance across a meeting triple**. Require exactly three branches there, no other intersections, and connectedness.

* Among compact metric spaces made of finitely many families, these conditions allow many gluings. Even on the actual gluing there are continuously many metrics. One may require diameter at most one.
* Among Euclidean sets, there are continuously many answers on the same infinite tree of families, even with affine span exactly 196883. Only finitely many families meet any one family.
* **Simultaneous finiteness and Euclidean realization are a stronger problem.** I do not have two finite Euclidean completions with all frames exhausted. Below are concrete cycle obstructions and an exact finite linear algebra test for a specified gluing. None of these examples supplies another stress algebra.

## What is fixed locally

Use the incidence graph with families on one side and meeting triples on the other. Each family bears the actual Leech projective space with its $`8292375`$ disjoint frames. Assign its frames bijectively to the incident nodes. At a triple match the 24 positions of the three assigned frames. Distinct families share at most one triple. Distance in family steps means half the incidence graph distance between family nodes.

Write $`p(u)=uu^t`$ for a unit representative. Use the matrix inner product $`\operatorname{tr}(AB)/2`$. Across a triple the pairing of two points is half the dot product of the two lists of squared coordinates. Within a family it is $`(u^tv)^2/2`$. Squared distance is one minus twice the pairing. Every orthonormal basis sums to the same $`I`$, of squared norm 12. After subtracting $`I/24`$ the linear model of a family is the 299-dimensional traceless symmetric space. A matched frame spans a common 23-dimensional centered diagonal space. The three off-diagonal complements have dimension 276 each and are mutually orthogonal. A triple therefore already forces centered rank 851.

All these linear statements follow from the prescribed Gram entries in any Euclidean realization. Even if no center is given, take the barycenter of an orthogonal frame. The within-family distances give the matrix model up to affine isometry, and connectedness propagates the same barycenter.

## A metric deformation on the very same finite gluing

Start with the actual Euclidean distance $`d`$ on a connected component. Permit a step between any two points in a common triple, at cost $`d`$. Let $`l`$ be the infimum of path costs. Then $`l\ge d`$ with equality throughout every triple. This is a compact metric space since each of the finitely many compact families still has exactly its original metric.

Choose ordinary points $`x,y`$ in nonmeeting families with $`d(x,y)<1`$. To see that such a choice is available, take a shortest two-step pair of families. The two frames they share with the intervening family are disjoint, and some cross entry is strictly positive. Perturb the corresponding frame points into ordinary points. For existence of a two-step pair in the actual component, see the triangle obstruction below. Alternatively the argument applies to any finite Euclidean example with such a pair.

In fact $`l(x,y)>d(x,y)`$. Let the closed union consist of the first family and its neighbors. Take the start $`z`$ of the first step ending outside this union. It belongs to one of finitely many compact triples reaching outside, none containing $`x`$, and lies in the union, which excludes $`y`$. Thus $`d(x,z)+d(z,y)`$ exceeds $`d(x,y)`$ uniformly by compactness and strict triangle inequality on a sphere for three distinct points.

Every convex mixture of $`d`$ and $`\min(1,l)`$ works. There are continuously many isometry classes. An isometry permutes the families, recovered as closures of the connected smooth branches after removing the topological singularities. Each punctured projective space is connected. On any family the finite set of frame points spans its affine hull, as explained below, so only finitely many such identifications are possible.

This argument changes distances, keeping every local triple untouched. Every strict mixture fails a useful Euclidean test. For any point $`x`$ and any orthogonal frame $`y_1,\ldots,y_{24}`$, even in a remote family, the common barycenter forces


```math
\sum_j d(x,y_j)^2=23 .
```


Thus **two different Euclidean completions must change distances in both directions**, even along any frame containing an affected partner. The deformation only increases distances.

## Arbitrary finite gluing far from short cycles

Here is a construction independent of the actual global configuration. On the universal incidence tree put the first family in the matrix model. At each new triple retain the diagonal of its incoming frame and use fresh orthogonal spaces for the two new complements. This embeds the tree in a real Hilbert space. The pairing along a path is half the product of the row of initial squared coordinates, the successive changes of frame by squared orthogonal matrix entries, and the column of final squared coordinates. This follows by orthogonal projection at each attachment.

At distance at least two family steps there is at least one change between disjoint frames. Its entries are at most $`9/16`$. Indeed two distinct norm-eight lines have absolute lattice inner product at most six by the minimum four. The change matrices are doubly stochastic. Thus all distances at such separation are at least $`\sqrt7/4>1/2`$. Adjacent families intersect exactly as prescribed.

Fix any positive integer $`R`$. Take a finite incidence graph of girth greater than $`4R+8`$ with the required degrees. Every short path has the tree prescription above, with arbitrary matchings. Allow as a step any pair of points carried by families at distance at most $`R`$, using the distance upstairs along the unique short path. Allow switching carriers for free at identified points. Take the infimum of path costs and cap it at one.

**Every prescribed step retains its exact length.** Otherwise a cheaper walk costs less than one. Lift it from the chosen starting carrier to the tree, including any necessary switches at the ends. Cut at the first step endpoint whose carrier is at least two family steps from the starting carrier, then start counting again there. Each completed piece costs at least $`\sqrt7/4`$ by the tree triangle inequality. At most one can finish. Its final carrier is at most $`R+1`$ steps from its start, and the leftover piece moves at most one more. The lifted endpoint must be the intended one, since two different paths of lengths at most $`R+2`$ and $`R`$ would violate the girth bound. Now the triangle inequality upstairs forbids the saving. The same bound gives separation for arbitrary distinct points, since only finitely many lifts within $`R+2`$ can be reached at cost less than one. Compactness follows as before.

For an explicit supply of graphs take one generator of order three per frame. Use the free product, whose family vertices are elements and whose triples are cosets of individual factors. In the ball of reduced word length $`N`$ retain each complete three-cycle of right multiplication by a generator and fix the remaining points for that generator. The permutations generate a finite group. No nonempty reduced word of length at most $`N`$ becomes trivial, since its path from the identity is retained. The coset incidence graph of this finite group is connected, has the required degrees and has no cycle of length at most $`2N`$. Varying $`N`$ gives unbounded sizes. Left translations preserve even the resulting metric if the same markings are repeated. Thus the example allows transitivity on families.

This construction can pass a Euclidean check on every prescribed bounded neighborhood by making $`R`$ large enough. Globally it fails that check. For sufficiently distant carriers **all** cross distances are one, by the same lifting bound. Two orthogonal frames with all cross distances one cannot have the same barycenter.

Even the **finite table on exceptional points** varies for a fixed gluing. Choose girth greater than 32 and compare $`R=1`$ and $`R=5`$. Pick two carriers five steps apart. Their frame points all have cross distance one in the first metric. In the second, the tree product between any two such frames is doubly stochastic, so some distances are smaller than one. Convex mixtures preserve every triple. Only finitely many relabelings are possible. The two original metrics are invariant under the same left translations, hence so is every mixture.

## Keeping Euclidean distance and the dimension

On the infinite incidence tree one can instead work directly in a fixed centered $`D`$-space, $`D=196883`$. Place the first family. Add the two new 276-spaces at each triple by a generic orthonormal 552-frame perpendicular to the incoming 299-space, with the common diagonal retained as above. No accidental intersections need occur. Here are details of genericity.

Condition on everything placed at a finite stage. For a new point with nonzero off-diagonal part, that part after rotation is uniform on a sphere of dimension $`D-300`$ in the perpendicular. Equality with any old point would prescribe its direction by projecting the old point there. The old projected directions and the new unrotated off-diagonal directions are each covered by countably many Lipschitz patches of dimension at most 23, by staying away from zero. A random rotation makes these two sets disjoint almost surely. On a pair of bounded patches use nets of mesh $`\epsilon`$ with $`O(\epsilon^{-46})`$ pairs and spherical cap probability $`O(\epsilon^{D-300})`$. The purely diagonal points are precisely the intended 24. The two new families are already controlled against one another by the triple formula. Breadth-first addition and countable avoidance suffice. Their spans grow by 552 at a time until saturation, with the last increment truncated, by generic linear independence.

Already at two steps one may vary a remote pairing continuously in an interval. Choose a point in the grandparent with nonzero projection perpendicular to the parent, and a point in the new family off the diagonal. Their pairing has a continuous distribution under this rotation. Both points can be chosen from exceptional frames. For the marked arrangement the countable set of exceptional distances can therefore vary through uncountably many possibilities. This proves nonuniqueness even with the markings held fixed. The assertion is about a countable arrangement of specified subsets. Compactness and local isolation from accumulating distant branches are not claimed in this finite-dimensional example. The orthogonal tree model above has uniform separation of distant branches.

## A strong obstruction around triangles

Suppose three families meet pairwise at three **different** frames $`X,Y,Z`$. Write $`P,Q,R`$ for the matrices of twice the pairings from $`X`$ to $`Y`$, $`Y`$ to $`Z`$, and $`Z`$ to $`X`$. Each is a squared change of orthonormal frame. Calculating the very same pairings across the third meeting forces

```math
P^t=QR,\qquad Q^t=RP,\qquad R^t=PQ.
```

For example, the first equation uses the two families containing $`Z`$ as the two sides of the cross formula. It applies already to abstract distances. Likewise on a four-cycle of distinct meetings the two products along the two routes between opposite frames must agree.

All three matrices contract Euclidean norm. Their Frobenius norms must coincide by the cyclic inequalities. Hence $`R^tR`$ is the identity on the image of $`P`$, by equality for $`RP`$. The equations themselves give equal ranks. It follows that $`R`$ has only zero and one as singular values, and cyclically the same holds for each matrix.

A doubly stochastic partial isometry is uniform on matched blocks. Indeed $`PP^t`$ and $`P^tP`$ are symmetric stochastic projections. Each averages on blocks, by taking connected components of its positive entries and the maximum principle. On the block-constant spaces $`P`$ is a positive isomorphism with positive inverse $`P^t`$. It therefore permutes the extreme rays, sends corresponding indicators to one another by preservation of constants, and matches equal sizes by isometry. The equations require the three matches to compose to the identity.

Every nonzero entry is now $`1/m=k^2/64`$ for the block size $`m`$ and integral Leech pairing $`k`$. Disjointness excludes one. With $`m\le24`$ this leaves **4 and 16 only**. In particular a single transition with absolute lattice pairing other than zero, two or four prohibits the triangle, independently of the proposed matching.

To see without a shell table that forbidden transitions occur, suppose every norm-eight pairing is even. The span modulo two of all those classes would be totally isotropic in the nondegenerate alternating 24-space $`\Lambda/2\Lambda`$. It could contain at most $`2^{12}`$ classes, against $`8292375`$. Thus somewhere two frames have an odd pairing. Take two different neighbors of one family across those two frames. They cannot meet. This supplies the two-step pair used above.

## Testing a given finite gluing for Euclidean rigidity

Take the direct sum of the centered 299-spaces and quotient by the linear differences of the matched diagonal vectors. Call the resulting space $`E`$. Any Euclidean realization factors through it. A candidate Gram form on $`E`$ must be positive semidefinite, restrict to the given form on each summand and make the off-diagonal spaces in each triple pairwise orthogonal. These are linear equalities and one matrix inequality. Conversely a square root of any such form realizes all the prescribed pairings. Check unintended coincidences separately on nonmeeting families, by minimizing squared distance on their compact product. The required affine dimension is the rank.

In particular $`\dim E`$ bounds the possible dimension. If a positive definite solution on $`E`$ separates the nonmeeting families, any nonzero symmetric perturbation vanishing on the prescribed blocks gives a genuine interval of solutions, by openness and finiteness. If a positive semidefinite linear combination of homogeneous zero constraints forces a kernel, quotient by that kernel first. Equivalently, once a solution of maximal feasible rank is known, its kernel is common to all feasible forms, by averaging. If any separating solution exists the average can also be made separating. On the quotient one then needs only a linear span test for uniqueness without a rank cap.

For the actual geometry there is a useful sufficient target, now met in the [gluing proof](HairGluing.md) and [rigidity calculation](HairMetricRigidity.md). Prove $`\dim E=196883`$ and prove the local symmetric squares and specified cross blocks span $`\operatorname{Sym}^2 E`$. The known realization is then the unique Gram completion in any dimension. Neither rank computation follows just from transitivity.

Finally, the exceptional frame points do span each centered family. One elementary verification uses the usual coordinate construction of the Leech lattice. It contains the vectors $`8e_i/\sqrt8`$ and $`4(\pm e_i\pm e_j\pm e_k\pm e_l)/\sqrt8`$ for distinct indices, directly by the even coordinate and sum conditions of the Golay construction. All have squared length eight. Their projectors supply the diagonal and, by summing with the product of two coordinate signs, each symmetric off-diagonal entry. Thus for the linear tests one can work entirely with finite marked data.

The distinction matters for [recovery of the group](HairDistances.md). Recovering the cubic from the complete metric is compatible with every obstruction and every freedom above. A derivation from the local rules alone would still have to select a gluing and control its global Gram form.


The [seven-family argument](HairClosedPlanes.md) rules out another possibility. A connected repetition of the original pattern that closes the indicated small cycles cannot give a different faithful Euclidean placement.
