# Why should the Monster exist?

**15 December 2026 · Research guide**

[Read on GitHub Pages](https://maraalexeev.github.io/monster-route-lean/research.html) · [Illustrated proof](https://maraalexeev.github.io/monster-route-lean/) · [Two states at weight two](https://maraalexeev.github.io/monster-route-lean/weight-two.html) · [Research index](README.md)

> **TLDR for experts**
>
> **[The route theorem](https://maraalexeev.github.io/monster-route-lean/#statements) · [Lean verification](https://maraalexeev.github.io/monster-route-lean/#verification)**
>
> Start with three copies of $V_{E_8}$ and take any sequence of [allowed cyclic orbifolds](https://maraalexeev.github.io/monster-route-lean/#rule). If the final symmetry group is finite, the endpoint is Moonshine and its group is the Monster.
>
> **[Twenty-four classical papers for review](https://maraalexeev.github.io/monster-route-lean/papers.html) · 15 December**
>
> **[Two moves from thirteen points](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html).** Can we [close a triangle without adding a coordinate](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-triangle)? Our proposed proof shows that this minimum forces characteristic three and Soicher’s relation. Then [two paths](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#two-frames) share 24 operations. With one more coordinate they can share just four. [Conway’s Y](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#plane-y) · [The spider](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#from-frames-to-spider) · [Matrix recovery](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Plane/LineRigidity.md) · [Calculator](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#try-plane) · [One-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html)
>
> **[Three sign changes and the order of the Monster](https://maraalexeev.github.io/monster-route-lean/crayon.html).** How does adding one symmetry help make the group simple? Starting with the established matrix action, two small certificates recover the orbit counts for the order. [Check the calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Finite/README.md)
>
> **[Thirteen points and fifteen primes](https://maraalexeev.github.io/monster-route-lean/thirteen.html).** A marked elliptic curve labels the projective plane used for two explicit generators. A separate arithmetic recipe reproduces the entire order. Why this marking detects all fifteen primes remains open.
>
> **[What can weight six distinguish?](https://maraalexeev.github.io/monster-route-lean/through-six.html)** The proposed comparison shows that every positive solution of the four ordered trace laws passes the reconstruction tests through weight eight. Uniqueness of the input geometry remains open.
>
> **[Why 196,883?](https://maraalexeev.github.io/monster-route-lean/capacity.html)** In a positive real vertex operator algebra of central charge 24 with no weight-one states, we propose a sharp bound of 196,883 primary states of weight two. Equality gives all four ordered trace laws. [Four Casimirs](https://maraalexeev.github.io/monster-route-lean/four-casimirs.html) derives holomorphicity directly at equality. The remaining question is Moonshine uniqueness in this positive class.
>
> **[The Monster as a projective symmetry group](https://maraalexeev.github.io/monster-route-lean/quadrics.html).** Map each weight-two direction to its square in a finite quotient. The proposed reconstruction recovers the original product from the embedded image. Moonshine gives the Monster. Must every equality case give the same image up to projective equivalence? [Checks and failed approaches](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Extremal/README.md)
>
> **[Testing one table](https://maraalexeev.github.io/monster-route-lean/recursion.html).** At equality a prescribed product has at most one positive extension. The [positivity test](https://maraalexeev.github.io/monster-route-lean/positivity.html) stops at weight six. The consistency tests continue at every weight. A [Jacobi calculation](https://maraalexeev.github.io/monster-route-lean/jacobi.html) restricts infinitesimal changes. If two systems of quadrics can be made to agree after omitting at most 650 dimensions on each side, [the theories are isomorphic](https://maraalexeev.github.io/monster-route-lean/separation.html). We have no proof that such an overlap must occur.
>
> **[A global maximum cannot have exactly three interior energies](https://maraalexeev.github.io/monster-route-lean/three-energies.html).** Under the four trace laws, three levels at a maximum would force the Potts spectrum. [Its products give a larger value](https://maraalexeev.github.io/monster-route-lean/potts.html), a perpendicular pair of axes and three independent commuting rotations of order three. The remaining case has four or more levels. These are classical proof proposals for review.
>
> **[Two energies and 496 axes](https://maraalexeev.github.io/monster-route-lean/two-energies.html).** Under four mixed trace laws, finding a split with just two shared energy levels is equivalent to finding an Ising axis. One case gives 31 frames of 16 axes. Must such a split exist?
>
> **[Genus twenty](https://maraalexeev.github.io/monster-route-lean/genus-20.html).** The proposed vanishing argument reduces the comparison to a ten-branch condition and covering pencils. The K3 surface argument needs expert review.
>
> **[Higher energy states](https://maraalexeev.github.io/monster-route-lean/primary-actions.html)** · **[A global bound on the cubic](https://maraalexeev.github.io/monster-route-lean/global-maximum.html)** · **[Twenty-four directions](https://maraalexeev.github.io/monster-route-lean/frames.html)**
>
> [Optimal paths](https://maraalexeev.github.io/monster-route-lean/antipodal.html) · [Commuting operators](https://maraalexeev.github.io/monster-route-lean/commuting.html) · [Singular squares](https://maraalexeev.github.io/monster-route-lean/singular-squares.html) · [Commutator bound](https://maraalexeev.github.io/monster-route-lean/commutator-bound.html) · [Tricritical to Ising](https://maraalexeev.github.io/monster-route-lean/tricritical.html)
>
> **Earlier results** · [120° rotation](https://maraalexeev.github.io/monster-route-lean/research.html#a-rotation-in-two-coordinates) · [Reconstruction](https://maraalexeev.github.io/monster-route-lean/one-direction.html) · [96,256 missing directions](https://maraalexeev.github.io/monster-route-lean/research.html#one-missing-direction) · [Carpi–Codogni](https://github.com/MaraAlexeev/monster-route-lean/blob/main/CarpiCodogni/README.md)

The Monster is the full symmetry group of the Moonshine vertex operator algebra. **How little do we have to assume before that group is forced?** The route theorem answers this for a specified family of constructions. The harder question is whether multiplication alone can force even the first nonidentity symmetry.

[Why weight two?](https://maraalexeev.github.io/monster-route-lean/weight-two.html) · [Limits of averaging](#what-the-averages-miss) · [The first sign](#can-multiplication-force-the-first-sign) · [Geometry](#what-a-surface-can-detect) · [Physics](#what-physics-can-select)

The formal theorem covers the specified paths. The later classical arguments are AI-generated drafts for human review. Arithmetic checks and counterexamples are linked alongside the proposals.

## Why weight two matters

In the Leech lattice, the shortest vectors have squared length four. Fix one such line. In the inversion orbifold there are two independent ways to put energy two on it. The oscillator contributes two units. The symmetric combination of opposite momenta has energy $4/2=2$. These two states give perpendicular Ising vectors, which [characterize Moonshine](https://arxiv.org/pdf/1705.09022#page=10).

Can one force this coincidence without assuming a lattice? Take a simple unitary strongly rational holomorphic vertex operator algebra $V$ of CFT type with $c=24$ and $V_1=0$. In the real weight-two algebra, with $xy=x_{(1)}y$, the question becomes

$$
e^2=2e,\quad (e,e)=\tfrac12,\quad \dim\,\ker(L_e-2I)\ge2,\qquad L_e x=ex.
$$

The first eigenvector is $e$ itself. The [two-state argument](https://maraalexeev.github.io/monster-route-lean/weight-two.html#Preliminaries) takes a second eigenvector, adds and subtracts it from $e$ with the right normalization, and gets two orthogonal unit vectors whose **average cubic value is four**. Four is an upper bound. Both must attain it.

There is an independent reason to focus on this space. Exchange two copies of $V$. The twisted vacuum has weight $24/16=3/2$. Its Ramond zero mode squares to $n-2$ at total energy $n$. Above two it pairs the antisymmetric part of the two copies with $V_{2n-3}$. At two it leaves all 196,884 weight-two states unpaired. [Try the four energies](https://maraalexeev.github.io/monster-route-lean/weight-two.html#exchange) or [check the operator calculation](https://maraalexeev.github.io/monster-route-lean/weight-two.html#Pairing).

**What is missing?** The exchange argument selects the space. It leaves open whether the required pair occurs inside it. A [weight-five identity](https://maraalexeev.github.io/monster-route-lean/weight-two.html#WeightFiveReferee) forces repeated energies under an extra condition, but the repetitions it gives are strictly inside the interval from zero to two. A [local inequality](https://maraalexeev.github.io/monster-route-lean/weight-two.html#Local) gives a sufficient condition, and a small algebra shows precisely why the inequality has to be strict.

**What does genus 14 settle?** Sew 14 handles and restrict each to weight two. Keep all 28 marked positions free. The resulting rational functions are [independent on the 71 standard examples](https://maraalexeev.github.io/monster-route-lean/weight-two.html#Anchor). Independence gives a lower bound. A [separate argument](https://maraalexeev.github.io/monster-route-lean/weight-two.html#Bridge) says that at genus 2,952,000 any counterexample to uniqueness would supply a 72nd independent function. An upper bound excluding it is still missing.

[Full chapter and reviews](https://maraalexeev.github.io/monster-route-lean/weight-two.html) · [Reproduce the calculations](WeightTwo/README.md) · [Earlier attempts and counterexamples](Tests/README.md)

## Can one direction force 24 coordinates?

On the unit sphere, take a vector $x$ and remove from its square the part parallel to $x$. The squared length left over is

$$
 A(x)=\|x^2-(x^2,x)x\|^2 .
$$

For a positive real table of dimension 196,884 with the specified unit and [four mixed trace laws](https://maraalexeev.github.io/monster-route-lean/reconstruction.html#Recovery-trace-rules-used), we propose that $A(x)\le8$. **A single value within $10^{-9}$ of 8 would force exact equality somewhere.** The argument uses an explicit gap above charge one half. It would produce two perpendicular peaks of the cubic without assuming a lattice.

Why 24? The pair gives a first diagonal coordinate and 23 directions of rotation. The remaining operators act on these directions by symmetric matrices. There are at most 276 independent entries. The sum of the squared singular values is 552 and each is at most two. Thus all 276 entries are required. Together with the first coordinate and its 23 neighbors this gives $1+23+276=300$, the dimension of the symmetric matrices of order 24.

The [reconstruction](https://maraalexeev.github.io/monster-route-lean/reconstruction.html) would then recover the 98,280 shortest Leech lines and the full multiplication. **Existence remains open.** The [antipodal argument](https://maraalexeev.github.io/monster-route-lean/antipodal.html) now gives a maximum strictly above 0.56.

[The one-direction test](https://maraalexeev.github.io/monster-route-lean/one-direction.html) · [From near to exact](https://maraalexeev.github.io/monster-route-lean/one-direction.html#FirstPair) · [Proofs and checks](OneDirection/README.md)

## A rotation in two coordinates

The Leech lattice construction by inversion splits the weight-two space into 98,580 inherited dimensions and 98,304 twisted dimensions. The sign $z$ fixes the first summand and negates the second. Any symmetry commuting with $z$ preserves this splitting. To exhibit a symmetry outside that centralizer, it suffices to move one vector across the splitting.

Use a fixed-point-free order-three lattice isometry to construct Moonshine a second way. In this description a lattice character lifts to an automorphism $x$. On an explicit pair $u,zu$ its eigenvalues are $\zeta,\bar\zeta$, where $\zeta=\exp(2\pi i/3)$. Set $s=u+zu$ and $t=i(u-zu)$. Then $zs=s$, $zt=-t$, and

$$
 xs=-\tfrac12s+\tfrac{\sqrt3}{2}t,\qquad
 xt=-\tfrac{\sqrt3}{2}s-\tfrac12t.
$$

![The three images of the inherited vector in the plane spanned by s and t. The sign fixes the horizontal axis and exchanges the two rotated vectors.](Notes/rotation-plane.svg)

Why can we compare the two constructions? Combine the lattice actions into one of order six. In an auxiliary circle theory a state of weight $5/6$ gains $1/6$ from the circle. The resulting weight-one currents give a reflection that exchanges the labels of the two intermediate extensions. The essential point is that this identifies their products. Matching the two dimensions or characters alone would leave the multiplication question untouched.

[Follow the two states](Notes/TwoDescriptions.md) · [The order-six comparison](CircleAndMonster.md) · [Classical triality](Notes/ThreePieces.md) · [Why dimension 24 matters](WhatCommutingReveals.md)

## A question that singles out Moonshine

Start with copies of the $E_8$ lattice theory. Allow the positive type-zero cyclic orbifolds specified in the paper. Stop when the full conformal automorphism group is finite. Even a trivial group would qualify.

**Three copies are necessary. Two steps suffice.** At those minima, the least orders are 30 and 2. More surprisingly, fixing just the three copies and allowing any number of detours still gives Moonshine at every successful endpoint. Its automorphism group is the Monster.

The proof looks at the last transition at which the weight-one space disappears. Subdividing a composite-order move into prime steps makes that transition accessible. Between two endpoints with no weight-one states, a residue identity forces a one-dimensional twisted ground space at precisely the weight needed for a reflection. That reflection identifies the two endpoints. Hence extra steps after the last loss of currents give no new endpoint.

The starting family matters. A theory with central charge 24 and no weight-one states need not come with a path from three copies of $E_8$. Removing this reachability assumption is a separate problem.

[Read the illustrated proof](https://maraalexeev.github.io/monster-route-lean/) · [Exact question](../Question.md) · [Lean declarations and axioms](../QuietChecks/monster-verification.txt) · [Replay status](../QuietChecks/Replay.md)

## Recovering a sign from part of the table

Suppose we know the metric and the products within the 98,580-dimensional subalgebra inherited from the Leech lattice. Erase every product involving the other 98,304 dimensions. **Must every completion preserve the sign that negates just those 98,304 directions?** Under the second trace identity, yes. One sum of squares decides it.

Take a real commutative algebra of dimension 196,884 with positive invariant inner product, $\omega x=2x$ and $\|\omega\|^2=12$. Let $A$ be a subalgebra of dimension 98,580 containing $\omega$, and put $M=A^\perp$. Write $X,Y,Z$ for the sums of $(uv,w)^2$ over ordered orthonormal basis triples in $AAA,AMM,MMM$ respectively. For $Y$ the first slot belongs to $A$. We count that placement once.

Closure of $A$ gives $(AA,M)=0$. The [second trace identity in Matsuo, Corollary 4.1](https://arxiv.org/pdf/math/0007169#page=16) gives $\operatorname{tr}(L_p^2)=4620$ for each unit $p\perp\omega$. This trace is the sum of squared entries of multiplication by $p$. The unit vector along $\omega$ contributes $196884/3$. Sum first over a basis of $A$, then over a basis of $M$.

$$
\begin{aligned}
X+Y &= 4620\cdot98579+196884/3,\\
2Y+Z &= 4620\cdot98304.
\end{aligned}
$$

Eliminating $Y$ gives $Z=2(X-228418368)$. In the known Moonshine construction the sign preserves multiplication, so $Z=0$. Any isometric copy of the same even subalgebra has exactly the same $X$. Hence its completion also has $Z=0$. Positivity forces every coefficient with three inputs in $M$ to vanish. Closure killed the coefficients with one input in $M$. These are exactly the coefficients that would change sign.

**Can we recover the products themselves?** The [proposed reconstruction](https://maraalexeev.github.io/monster-route-lean/reconstruction.html#Recovery) uses four mixed trace laws. For the even Leech algebra with a fixed identification, it gives exactly two extensions of that identification. They differ by the sign just constructed. The key is that the squared norm of a quadratic matrix relation uses only traces of length at most four.

**How little can we keep?** The argument can start with a six-dimensional algebra of symmetric matrices of order three, with product $DE+ED$ and pairing $\operatorname{tr}(DE)/2$. Its action on the perpendicular space includes exactly 21 copies of the ordinary three-dimensional action. Those copies supply the 63 entries connecting three coordinates to 21 new ones. Multiplying those entries gives the 231 independent entries of the missing symmetric block. In total we have $6+63+231=300$ dimensions of symmetric matrices of order 24.

The 300 matrices distinguish 98,280 lines. Their angles give the Leech configuration. Even the individual signs of the products can be recovered after fixing the basis conventions. Through each line there are 4,600 ordered pairs completing triangles. The trace requires a sum of $1{,}030{,}400$, and each summand is at most 224. Every term must reach the bound. Reversing one triangle while holding the complementary action fixed lowers the sum by 896 at each affected line.

**What remains open?** A [test using three vectors](https://maraalexeev.github.io/monster-route-lean/reconstruction.html#ThreeVectors) is equivalent to the initial six-dimensional copy. We do not yet know how to make the trace identities supply such a triple. The argument concerns positive real algebras. It is independent of the earlier Lean route and awaits human review.

[Full reconstruction](https://maraalexeev.github.io/monster-route-lean/reconstruction.html) · [Independent AI reviews and arithmetic checks](Reconstruction/README.md) · [Two-coordinate obstruction](Reconstruction/SeedReview.md#why-the-same-moment-argument-stops-at-two)

[The earlier weight-three count](AxisMoments/WeightThreeCount.md) · [The reference action](Notes/MixedRigidity.md#1-exactly-what-is-supplied) · [Changing a single line](Notes/ThirdTrace.md#5-why-the-second-traces-alone-fail)

## What the averages miss

A sum of squares loses the signs of the individual products. Our proposed counterexample is a real algebra of dimension 196,884. The cubic $(p^2,p)$ has a unique global maximum on unit vectors. The example has integer multiplicities and passes the block averages of the eleven equations in the [five-level test](Tests/SmallestBlock/README.md#input-and-notation). Only the identity preserves multiplication. The example fails the full trace identities on individual vectors. It gives no counterexample to Moonshine uniqueness.

Here is one way to measure the difference. At a maximum, rescale $p$ to $e$ with $e^2=2e$. In one candidate spectrum, multiplication by $e$ on $\{e,\omega\}^\perp$ has a zero block $E_0$ and five positive blocks $E_1,\ldots,E_5$ in increasing order of energy. Write $R_j(v)$ for multiplication by $v$ restricted and projected back to $E_j$.

* For $v\in E_1$, the matrix $R_5(v)$ is symmetric and traceless of size 222. The space of such matrices has dimension 24,752. Since $\dim E_1=106913$, at least **82,161** independent inputs give zero.
* The proposed trace calculation transfers that zero to a larger block. For each such $v$, the matrix $R_3(v)$ is perpendicular in the trace inner product to the identity, every $R_3(y)$ with $y\in E_0$, and every symmetrized product of two of those matrices.
* The individual equations give $\|R_3(v)\|_F^2>12.504\|v\|^2$ for nonzero $v\in E_1$. Thus the 82,161 directions remain independent as matrices of size 8,613. Restricting these matrices to any subspace of codimension 222 still leaves at least 64,585 independent restrictions.

**These missing directions are matrices.** They do not yet give a subspace of states preserved by multiplication. An upper bound below 82,161 for that orthogonal complement would exclude this spectrum alone. The [signed calculation and numerical checks](Tests/SmallestBlock/README.md) give the assumptions and a control where the dimension count alone is misleading.

## One missing direction

In the 196,883-dimensional primary space, let $v$ be a unit stationary point of the cubic. Thus $v*v$ is parallel to $v$, where $*$ denotes the primary product. Omit one eigenspace of multiplication by $v$. Take all products of two retained vectors, allowing the answers to lie anywhere.

Under positivity and the mixed trace laws, the proposed argument gives only two possibilities. The products span the whole primary space, or their span has codimension exactly **96,256**. In the second case the retained vectors form a subalgebra. Multiplying a retained vector by a discarded one gives a discarded vector, and multiplying two discarded vectors gives a retained one. These are precisely the rules that make reversing the omitted space a symmetry.

Can we force the second case for even one choice? That step remains open.

[The test](AllSizes.md) · [Proof and assumptions](Notes/OneMissing.md)

## How big must a sign change be?

Start afresh. In a strongly rational holomorphic vertex operator algebra of CFT type with central charge 24 and $V_1=0$, the character gives $\dim V_2=196884$. Remove the conformal vector $\omega$ and assume a positive real form. On the remaining 196,883 dimensions, let $x*y$ be the primary part of the weight-two product. The cubic $f(x,y,z)=(x*y,z)$ is symmetric.

The next calculations use the positive table and [specified mixed traces](Notes/SharpSign.md#1-statement). An orthogonal sign change splits the space as $D\oplus W$, fixing $D$ and negating $W$. It preserves the cubic exactly when the terms with one or three arguments from $W$ vanish. Equivalently,

$$
 D*D\subseteq D,\qquad D*W\subseteq W,\qquad W*W\subseteq D.
$$

**A proposed sharp bound.** Every nonidentity sign reverses at least 96,256 dimensions. At equality it is the sign of an Ising axis, an element $e$ of the full algebra satisfying $e^2=2e$ and $2(e,e)=1/2$. The next possible rank is at least 97,328.

![The Ising rank of 96,256 is isolated. Ranks 96,257 through 97,327 are excluded. The other candidates lie between 97,328 and 98,491.](Notes/sign-ranks.svg)

A useful statistic is the mean of $w_i*w_i$ over an orthonormal basis of $W$. This vector lies in $D$ and is independent of the basis. Comparing two spectral estimates forces a dichotomy. Either multiplication by the direction of that mean has zero variance on $W$, giving the Ising sign, or the mean has length less than $1/120$. When the mean vanishes, integrality leaves 97,740 and 98,304. The inversion construction above realizes 98,304. We have no example at 97,740.

[Rank proof](Notes/SignRank.md) · [The variance estimate](Notes/SignBias.md) · [Why equality gives a sign](Notes/SharpSign.md) · [Arithmetic and review guide](FirstGap.md)

## Can multiplication force the first sign?

There is a compact way to ask the question. Look for a complex symmetric matrix $Q$ satisfying, for all inputs,

$$
 Q(x*y)=Q\big((Qx)*y+x*(Qy)\big).
$$

Zero and half the identity always work. The proposed argument shows that **any additional solution gives a real orthogonal sign**. No rank or favored direction is specified. Indeed $I-2Q$ commutes with multiplication by vectors in the kernel of $Q$ and anticommutes with multiplication by vectors in its image. The trace identities force the square of this operator to be scalar. The only nonscalar solutions for $Q$ are projections.

There is also a vector test for the Ising case. Take any complex $v$. Form all differences $v*x-x$ and close their span under multiplication. The possible final dimensions are 196,883 and 100,627. In the smaller case $v=48e-\omega$ for a real Ising axis. The missing 96,256 dimensions are exactly the ones the sign reverses.

These two arguments describe what success would look like. **Can the trace identities force the matrix equation to have more than two solutions?** A positive answer would force all the one-ended diagram outputs below into a proper subspace.

[Quadratic equation and proof](Notes/ThirdSolution.md) · [Arbitrary complex inputs](Notes/ComplexSearch.md) · [One round at a stationary point](Notes/OneMissing.md)

## What two vectors determine

The multiplication laws give surprisingly strong control before one has found a symmetry. Two bounds on the dimensions of products at weights three and four constrain the same unknown trace in opposite directions. The proposed argument gives rigidity up to orthogonal changes of coordinates. Rigidity permits a trivial stabilizer.

A second calculation shows that **two generic vectors generate the primary algebra**. For $F_x y=x*y$, resolve $y$ into the eigenspaces of $F_x$. One component per eigenspace looks insufficient when eigenvalues repeat. But the fourth trace limits the multiplicity of each generic eigenspace to 99, while multiplication by one of its vectors has high rank. Products of the components then suffice. A second generating pair with the same multiplication and metric data would give an automorphism.

An arithmetic test explains the importance of the fourth trace. Over characteristic 19 there is a table of the right dimension satisfying the first three traces and admitting two generators over an extension, yet its geometric orthogonal stabilizer is trivial. It fails the fourth trace. In the other direction, under the integral hypotheses in the lifting argument, a genuine symmetry at a good prime can lift to characteristic zero.

[Why the dimensions matter](FirstSymmetry.md#why-dimension-matters) · [Two-generator argument](Notes/TwoVectors.md) · [Counting pairs](Notes/PairCount.md) · [Counterexample at 19](Notes/Asymmetric19.md) · [Lifting and tensor powers](TensorGeometry.md)

## A smaller cubic with 306,936 lines

There is a second way to get a large family of symmetries from one piece of structure. A candidate with a suitable charge-$4/5$ Virasoro vector leads to a complex cubic in 783 dimensions. The proposed reconstruction first builds commuting operators on the symmetric square. Positivity forces each joint eigenvector to be proportional to $r\otimes r$. This explains the count

$$
 \dim\operatorname{Sym}^2(\mathbb C^{783})
   =\frac{783\cdot784}{2}=306936.
$$

Each line supplies three choices of phase, leading to Ising signs in the original theory. The conditional argument also treats charge $6/7$. The unresolved part is the existence of the initial vector. A strict local maximum alone cannot distinguish the Ising charge from $4/5$.

One candidate at charge two illustrates why further constraints help. Its proposed spectrum passed 54 mixed equations and a test at the next grade. A rational certificate now requires the mean square in one of two eigenspaces to have norm above 1.70. A uniform bound gives less than 1.69. This excludes that spectrum even at a saddle.

[Reconstruction in 783 dimensions](https://maraalexeev.github.io/monster-route-lean/symmetry.html#why-there-are-306936-lines) · [From roots to signs](AxisMoments/PottsRotations.md) · [Two charges](AxisMoments/TwoCharges.md) · [Charge-two certificate](AxisMoments/ChargeTwo.md)

## How much structure survives erasing the labels?

**Keep only commutation.** Take a specified sign group in the Leech construction. Record for each pair of elements whether they commute, then discard their names and the multiplication table. The reconstruction uses two counts, 352 and 384, to identify pairs of coordinates. A coordinate can then be recovered as the collection of all pairs containing it. The proposed argument recovers the 24 positions and the binary Golay code.

**Keep only a return time.** In the known Moonshine theory, let one Leech oscillator direction evolve and watch weight two. In the normalization of the calculation the earliest common return is at time 16. At time 8, some transformations are symmetries. For the others the fixed space picks out three generators whose product is one. This gives a proposed way to read an existing presentation of the Monster from one energy level.

**Start with three commuting involutions.** Under the orbifold hypotheses in the linked note, one of the seven nonidentity elements would recover Leech. If all seven failed, a binary quadratic form on three coordinates would take the value one at every nonzero point. That function has degree three. The open step is finding the three involutions.

[Recover the Golay code](AxisMoments/RecoverCoordinates.md) · [Exchange three coordinate systems](AxisMoments/FirstCoordinateSearch.md) · [First return](Notes/HairFirstReturn.md) · [The binary argument](Notes/Three-involutions.md) · [Order-three analogue](Notes/DefectTest.md)

## What a surface can detect

Place a copy of the cubic at each trivalent vertex of a graph and contract along the edges with the metric. One free end gives a vector without choosing an input. The span of all such outputs equals the subspace fixed by every orthogonal symmetry. Thus a proper span detects **any** nonidentity symmetry, including ones of odd order. A sign change is one sufficient mechanism.

Sewing surfaces turns these graphs into coefficients of partition functions. This leads to three distinct claims.

* **No mark.** The proposed comparison through genus 19 concerns scalar partition functions. In genus 19 a single simultaneous degeneration treats seven previously separate tests.
* **One mark.** Inserting an arbitrary primary of weight two gives a stronger directional test. The proposed vanishing through genus 18 eliminates every one-ended diagram with at most 35 vertices in the stated vertex algebra setting.
* **All genera.** Along the hyperelliptic locus, many transverse derivatives vanish. We tried to turn this into complete vanishing by expressing one of eight powers of the difference of two stress tensors using fewer insertions. The new calculation excludes all eight identities, even in Moonshine. It leaves open whether all the one-ended outputs vanish by some other argument.

There is a related invariant-theory question of Carpi and Codogni. Do the states obtained by closing pairs of inputs generate *all* invariant states? The proposed proof uses the vacuum component to realize products of scalar evaluations by one longer sequence of fields. The claim concerns the invariant states of a given theory. It does not require a classification of the group.

[Diagram theorem](Notes/OneEnd.md) · [Genus 18](Notes/Genus18.md) · [Seven tests at genus 19](Notes/Genus19Proof.md) · [One marked point](Notes/OneMark.md) · [Why the eight identities fail](FirstGap.md#reading-the-geometric-obstruction) · [Carpi–Codogni argument](../CarpiCodogni/README.md)

## Why a long run of zeros can mislead

One explicit positive table in the full dimension has zero trace and the correct second mixed trace. Every one-ended diagram through **16,406 vertices** vanishes, but the table has no nontrivial orthogonal symmetry.

Its coordinates form a long cycle. On the integer line a periodic pattern of signs makes each allowed triple positive. For a short diagram the labels lift to the line, where internal signs cancel in pairs. Translating the pattern can change the sign on the free end, forcing zero. The pattern has period seven. The cycle has length 196,883, which is one modulo seven, so the sign pattern cannot extend around the cycle. A separate spectral argument excludes other symmetries. This control fails the fourth trace and makes no claim to come from a vertex algebra.

[The single cycle](Notes/ThirdSolution.md#3-what-goes-wrong-with-three-shortcuts) · [Construction and proof](Notes/CyclicPair.md) · [A different failure modulo five](Notes/FivePlanes.md)

## What physics can select

A short conditional explanation starts with a critical heterotic string in two spacetime dimensions. The bosonic side has $26-2=24$ units of internal central charge. Suppose a holomorphic internal theory has currents, and an involution removes them all. It must negate each current, so their brackets would be fixed. Hence the brackets vanish. Under the hypotheses of [the current calculation](PhysicalSelection.md), this forces the Leech theory. Its inversion orbifold is Moonshine. Why require that reversal?

In a specified family of free string models, vary a circle's radius over all positive values. Ask whether every protected single-string state with nonzero winding stays above one common positive energy. A state can become light at an endpoint or when momentum cancels winding at an intermediate radius.

![The order-two and order-three curves have a positive minimum. An order-six mode reaches zero at the self-dual radius.](Notes/winding.svg)

The proposed criterion selects the Leech theory at large radius and Moonshine at small radius. For a twist of order $n$ the sharp gap is $\sqrt{2/n}$ in the chosen units. Inversion gives the largest gap. The order-six crossing in the plot supplies precisely the current used in the comparison of the two constructions above. Each curve follows one specified winding-one mode.

This explains a possible optimization within a family of models. It leaves a physics question. Why should a fundamental theory favor this gap or this choice of winding direction? Duality exchanges the choices. A related thermal ranking can even reverse when the cost of a measurement changes. The proposed experiments would test ingredients of the model. They would not directly detect the Monster.

[Winding calculation](Notes/WindingGap.md) · [Physical assumptions](Notes/PhysicalControls.md) · [Thermal test](Notes/ThermalSign.md) · [What could be measured](TestingTheMonster.md) · [Other connections](ResearchConnections.md)

## Where a new argument would matter

For reconstruction, either find [three compatible vectors](Reconstruction/ThreeVectors.md) that generate the six-dimensional starting algebra or force [one sufficiently steep direction](OneDirection/FirstPair.md) of the cubic. For existence, a separate algebraic target is the third solution of the quadratic equation. The proposed linearization shows that every solution is simple. Thus it would suffice to show that the full affine coordinate ring has dimension greater than two. A calculation in low degrees can overcount, and homogenizing the displayed equations introduces extra zeros at infinity.

For a geometric approach, the first issue is how scalar agreement could force the vanishing of a specified primary insertion. The new comparison would give agreement of certain vacuum functions through 87 stress differences **if** the genus-19 argument holds. A primary at the output changes the problem.

For an independent review, I would start with the two spectral estimates behind the rank gap, the order of vanishing at the simultaneous degeneration in genus 19, or the derivation of commuting operators in the 783-dimensional cubic. Each can be checked separately.

[Linearization](Notes/ThirdSolution.md#5-the-solutions-have-no-infinitesimal-motion) · [Scalar comparison](Notes/Delay.md) · [Genus 20](Notes/Genus20Test.md) · [Current research handoff](../ResearchStatus.md) · [All mathematical notes](Notes/README.md)
