# Why three coordinate systems can be exchanged

**Classical investigation · 12 December 2026 · AI-generated arguments for human review**

[The exchange in five steps](FrameSymmetries.md) · [What the other states reveal](FrameSpaces.md) · [The first coordinate](SquareZeroBound.md) · [Earlier plan](FirstCoordinate.md)

## The idea in a minute

Why should a mathematical theory have a symmetry that exchanges two very different descriptions of its states?

Suppose it admits three systems of coordinates sharing the same 24 axes. For each pair of axes, let $y$ and $z$ be the two corresponding entries in the second and third systems. To exchange them it suffices to keep $y+z$ and negate $y-z$.

Doing this for one pair is easy. The question is whether **one operation works on all 276 pairs and respects multiplication everywhere else**.

The proposed answer comes from the first coordinate system. A direction with 24 odd entries gives a sign rule. For each pair, the signs of the sum and difference are opposite because two integers differ by an odd number. The sign rule comes from an Ising vector, so the fusion laws make it a symmetry of the entire theory. Choosing the coordinate orientations gives a simultaneous exchange on all 276 pairs.

Two such exchanges produce a rotation of order three. A third exchange agrees with the first on the coordinates and acts differently elsewhere. The three together generate the **24 symmetries of a regular tetrahedron**. The three coordinate systems correspond to its three pairs of opposite edges.

**The missing step comes earlier.** The argument starts once a suitable coordinate exists. We still have no proof that the initial hypotheses force one. This is a conditional explanation of extra symmetry in Moonshine, far short of deriving the whole Monster from those initial hypotheses alone.

## A small example of why the rest of the theory matters

The binary Golay code specifies sets of positions at which signs may be changed. Consider these three allowed sets of eight positions in the numbering of the [script](square_zero.py).

| Set | Positions |
|---|---|
| $b$ | 1, **3**, 6, 9, 10, 11, 12, 13 |
| $c$ | 1, 2, **3**, 4, 6, 7, 9, 14 |
| $d$ | 2, **3**, 4, 5, 7, 8, 10, 15 |

Change the signs indicated by $b$ in the second and third systems. Change those indicated by $c$ in the first and third. These two operations commute on all three coordinate tables. Each operation extends to the full theory.

**No choices of the two extensions commute.** In a 64-dimensional space associated with $d$, reversing their order changes the answer by the factor

$$
(-1)^{|b\cap c\cap d|}=-1 .
$$

Each pair has even overlap. The only position common to all three is 3. The [full calculation](FrameSpaces.md#4-a-three-way-intersection-measures-the-failure-to-commute) derives this rule from multiplication and Ising signs. The same rule explains the sizes of three successive layers of symmetries. The [classical construction described by Seysen](https://arxiv.org/pdf/2002.10921) gives a useful comparison with the known Monster subgroups. We make no priority claim.

## Where the first coordinate might come from

Start with a strongly rational holomorphic vertex operator algebra of CFT type, central charge 24, vanishing weight one and a compact real form with positive invariant form. Take the commutative weight-two product $xy=x_1y$ and normalize the vacuum to norm one. The focus here is the origin of symmetries under these assumptions. The [formal route theorem](../../README.md) concerns a different question.

Look for two real unit states $a,b$ such that

$$
a^2=b^2=w,\qquad ab=0.
$$

These conditions say that $z=(a+ib)/\sqrt2$ has square zero. We propose a sharp universal bound

$$
\|w\|^2\le 4.
$$

The [proof](SquareZeroBound.md) expresses the defect $\|w\|^2(4-\|w\|^2)$ as a sum of three squared lengths with positive coefficients. Its last input has weight five. The bound needs positivity and the absence of weight-one states. Even the value 24 plays no part in it.

At equality a whole circle of charge-one stresses appears,

$$
e(t)=\tfrac12\big(w/2+a\cos t+b\sin t\big).
$$

The [earlier trace argument](OneToTwentyFour.md) then gives the other 23 directions. The [frame argument](SharedFrames.md) produces three coordinate families with matching axes. The [exchange proof](FrameSymmetries.md) explains why there are symmetries interchanging those families on all states. A separate route uses [Abe, Lam and Yamada's recognition theorem](https://arxiv.org/pdf/1705.09022#page=10) and [Höhn and Seysen's group theorem](https://arxiv.org/pdf/2508.01037#page=25) to identify Moonshine and the Monster once two orthogonal Ising vectors are supplied.

Conversely, the known matrix coordinates give equality by taking $a$ to be the difference of two diagonal projections and $b$ the corresponding off-diagonal matrix. The [optimal complex directions](OptimalQuadrics.md) form one smooth projective quadric per table. Two tables may share a real coordinate. They cannot share an optimal complex direction.

## What failed and what those failures tell us

| Attempt | Outcome |
|---|---|
| Count infinitesimal directions at a charge-one stress. | [A construction inside Moonshine](IsolatedCoordinates.md) gives 24 isolated examples with 23 infinitesimal directions each. The second-order equations obstruct all of them, even over the complex numbers. They are saddles. |
| Take any nonzero state of square zero. | [Two disjoint coordinate planes](FirstCoordinate.md#a-first-check-on-the-square-zero-approach) give values arbitrarily close to four from below. A proof needs control of the best value. |
| Use only the first two trace identities. | [Small perturbations](SquareZeroEquations.md#4-a-perturbation-test-for-the-first-two-traces) preserving those identities can remove every nonzero complex solution. These perturbed tables have no established VOA realization. |
| Detect a solution from an extra polynomial relation among the square equations. | [The first four trace identities](SquareZeroEquations.md#3-a-lower-bound-on-the-koszul-laplacian) exclude extra relations through total degree 17, even in Moonshine. Degree 18 is where this estimate stops. This is a limitation of that particular test. |
| Extend arbitrary signs that work on the three tables. | [A one-coordinate reflection](SharedFrames.md#7-why-the-rest-of-the-theory-matters) fails. The [code signs](FrameSymmetries.md#4-exactly-which-signs-extend) give the exact image when the 24 diagonal stresses are fixed individually. Even those signs cannot be lifted as a commuting group. |

## Where to press next

1. **Test the global maximum.** On the compact set of unit vectors with square zero, can a maximizer have positive defect in the weight-five identity? First analyze variations at a singular maximum using actual solution curves. The [local Hessian estimate](OptimalQuadrics.md#2-a-local-estimate-even-at-singular-points) is a check at equality, and assumes equality is already attained. A proof in this direction would also have to handle an empty feasible set.
2. **Use the isolated example as a second starting point.** Its obstruction has a specific product $x_{ij}^2=2(e_i+e_j)+4x_{ij}/\sqrt3$. This very term produces an Ising vector $(e_i+e_j+\sqrt3 x_{ij})/4$. Can one force disjoint pairs with this product from an isolated split, without assuming a whole frame? The example suggests looking at the products that prevent motion.
3. **Check whether the square-zero set exists by a different test.** The degree-17 obstruction applies to the unsaturated polynomial ideal. Try the singular locus of the projective cubic $(z,z^2)$, with the bilinear extension of the form. Its gradient is $3z^2$. Seek a global obstruction to smoothness using the higher VOA identities. Rephrasing the equations alone adds no information.

The most helpful independent checks are the mixed commutator and weight-five projection in [the bound](SquareZeroBound.md), the identification of the full coordinate energies of both twists in [the isolated example](IsolatedCoordinates.md#2-determining-the-two-twisted-sectors), and the passage from actions on a table to actions on the complementary spaces in [the kernel calculation](FrameSpaces.md#2-the-group-fixing-one-table-pointwise).

## Reproduction and status

The arguments have received independent AI checks of the main calculations, including the sharp bound, isolation, polynomial obstruction, exchange, kernel size and failure of commuting lifts. The final three-layer calculation is a further deduction. Human verification is outstanding. The scripts check finite arithmetic and examples. They do not prove the mode or representation-theoretic arguments. No Lean work was run in this investigation.

From the repository root, using standard Python 3.8 or later,

~~~sh
python3 -B Classical/AxisMoments/square_zero.py
python3 -B Classical/AxisMoments/one_to_twenty_four.py
python3 -B Classical/Notes/check_triality.py
~~~

[Licenses and reuse](../../LICENSING.md)
