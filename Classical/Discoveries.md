# Why should the Monster exist?

**13 December 2026 · Research guide**

[Read on GitHub Pages](https://maraalexeev.github.io/monster-route-lean/research.html) · [Illustrated proof](https://maraalexeev.github.io/monster-route-lean/) · [Two states at weight two](https://maraalexeev.github.io/monster-route-lean/weight-two.html) · [Research index](README.md)

> **TLDR for experts**
>
> The [route theorem](https://maraalexeev.github.io/monster-route-lean/#statements) forces Moonshine at every finite-symmetry endpoint reachable from $V_{E_8}^{\otimes 3}$ by the specified cyclic orbifolds. The open question is whether $c=24$ and $V_1=0$ already force Moonshine among unitary strongly rational holomorphic VOAs. The [two-state test](https://maraalexeev.github.io/monster-route-lean/weight-two.html#Preliminaries) would suffice. The [genus-14 calculation](https://maraalexeev.github.io/monster-route-lean/weight-two.html#Anchor) separates the 71 standard examples and leaves completeness open.

The Monster is the full automorphism group of the Moonshine vertex operator algebra. In one construction of Moonshine, a symmetry mixes states inherited from a lattice with states added later. In a second construction, the same transformation just multiplies two vectors by cube roots of unity. The change of basis explains the 120° rotation. The second construction explains why the rotation preserves every product.

There are two questions here. **Where do the extra symmetries of Moonshine come from?** We can exhibit one explicitly. **What would force a theory to have such symmetries in the first place?** We can answer that for a specified family of constructions. For an arbitrary candidate, even the first nonidentity symmetry is an open step in this investigation.

[Why weight two?](https://maraalexeev.github.io/monster-route-lean/weight-two.html) · [The rotation](#a-rotation-in-two-coordinates) · [The rank gap](#how-big-must-a-sign-change-be) · [The open equation](#can-multiplication-force-the-first-sign) · [Geometry](#what-a-surface-can-detect) · [Physics](#what-physics-can-select)

The route theorem has a Lean verification for its precise formal statement. The later classical arguments are AI-generated proposals for human review. The links below lead to proofs, tests and counterexamples.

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

The most direct algebraic target is the third solution of the quadratic equation. The proposed linearization shows that every solution is simple. Thus it would suffice to show that the full affine coordinate ring has dimension greater than two. A calculation in low degrees can overcount, and homogenizing the displayed equations introduces extra zeros at infinity.

For a geometric approach, the first issue is how scalar agreement could force the vanishing of a specified primary insertion. The new comparison would give agreement of certain vacuum functions through 87 stress differences **if** the genus-19 argument holds. A primary at the output changes the problem.

For an independent review, I would start with the two spectral estimates behind the rank gap, the order of vanishing at the simultaneous degeneration in genus 19, or the derivation of commuting operators in the 783-dimensional cubic. Each can be checked separately.

[Linearization](Notes/ThirdSolution.md#5-the-solutions-have-no-infinitesimal-motion) · [Scalar comparison](Notes/Delay.md) · [Genus 20](Notes/Genus20Test.md) · [Current research handoff](../ResearchStatus.md) · [All mathematical notes](Notes/README.md)
