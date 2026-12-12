# How could two states reveal the Monster?

**Literature update and next research plan · 12 December 2026**

Classical, AI-generated work for review. No claim of uniqueness or priority.

**Results of this round.** The [geometric argument](EqualDivisions.md) now recovers matrix multiplication and gives a bound on the variations that detect a change in multiplication order. A [shorter test on two states](TwoVectorTest.md) avoids assuming a smooth family. The [boundary example and the one-bit obstruction](SplitTests.md) limit what these approaches can explain. The plan below records the starting questions.

[Two calculations in Moonshine](PairControls.md) · [A bound from weight three](WeightThreeCount.md) · [Exact checks](check_pairs.py)

**Try to find a family of ways to divide the energy equally.** In the known Moonshine theory one such family has 144 independent directions of motion. At a typical point, one state and a direction of motion suffice to reconstruct which states came from the Leech lattice. The unresolved question is why a theory specified without a lattice would have to contain such a family, or enough of its geometry.

The useful distinction is between **producing a candidate** and **testing it**. We have many tests for a sign. This plan starts with a way to produce one from much less data. A second example shows exactly how that recipe can go wrong.

## What the literature changes

**Vacuum correlations give an alternative measurement.** For a conformal subnet $\mathcal B\subset\mathcal A$ containing the stress tensor, let $I_{\mathcal A}(x)$ and $I_{\mathcal B}(x)$ be vacuum mutual information for two disjoint intervals of cross ratio $x$. Use natural logarithms. The quantity of interest is how much correlation disappears when we restrict the observables.

* [Feng Xu, *On singular limits of relative entropies*, equation (1) and Theorem 3.2](https://arxiv.org/pdf/2508.03271#page=9) gives the limit below, including the infinite-index case. The argument uses the expectation on just one interval.
* [Xu, *Mutual information and the global index for conformal nets*, December 2026, Theorem 1.1](https://arxiv.org/pdf/2612.01718#page=2) supplies finiteness for separated intervals and a partition-function bound. Its Theorem 1.2 concerns a net's own global index under complete rationality. We need the inclusion index of a subnet that might have infinite index.
* Together with the [index gap of Carpi, Kawahigashi and Longo](https://arxiv.org/pdf/1002.3710#page=5) and the [local disturbance argument](LocalDisturbance.md), the resulting test is

$$
\lim_{x\uparrow1}\bigl(I_{\mathcal A}(x)-I_{\mathcal B}(x)\bigr)
 =\log[\mathcal A:\mathcal B] <\log 3.
$$

For a proper subnet passing this test, the loss is exactly $\log 2$, one bit. Also losing a majority at one whole energy level selects the sign leading to Moonshine under the project's involution calculation. This changes the observable from a worst-case measurement on all input states to a vacuum quantity. It still requires control as the gap between the intervals goes to zero. A single separated configuration cannot prove it. The full theory's partition function gives an upper bound on its mutual information, with no matching lower bound for an unknown subnet.

**Two useful leads have limits.** [Roberto Volpato's September 2026 preprint](https://arxiv.org/pdf/2609.03043#page=1) constructs parafermion embeddings and defects from specified symmetries. This is useful after a symmetry has been found. The pertinent Moonshine result starts with a non-anomalous Fricke element. [Carpi and Codogni, §9](https://arxiv.org/pdf/2605.26972#page=47) link higher-genus partition functions to slope bounds. Equality of selected partition functions by itself supplies no pair of states. Neither gives the input we need here.

**A longer analytical route merits a separate check.** [Camassa, Longo, Tanimoto and Weiner, Theorem 4.10](https://arxiv.org/pdf/1101.2865#page=23) identify the thermal state of a completely rational net on the line. [Henriques and Tener's bounded maps for disjoint discs](https://arxiv.org/pdf/2608.24437#page=3) suggest how to control the passage from a hot circle to that line. The target is to prove that retaining more than a third of the high-temperature partition function forces index below three, without assuming rationality of the subnet. This would weaken the equality hypothesis in the [earlier half-density argument](../Notes/HairBeyondCurrents.md). The implication needs independent verification. None of the finite calculations below uses it.

## The first experiment

Let $V$ be strongly rational, holomorphic and of CFT type with central charge 24, $V_1=0$, and a compact real form with positive invariant inner product. On real weight two write $xy=x_{(1)}y$, $L_x y=xy$, and $P=\omega^\perp$. Normalize the vacuum to have norm one and write $x*y$ for the product projected to $P$.

Consider the real set

$$
Z=\{a\in P:\ \|a\|^2=12,\quad a*a=0\}.
$$

For $a\in Z$, $a^2=2\omega$ since $(a^2,\omega)=2\|a\|^2$ and $(\omega,\omega)=12$. The vectors $(\omega\pm a)/2$ are perpendicular Virasoro vectors of charge 12 with zero mutual product. This is the equal division in the opening paragraph.

1. **Find a real point and test its variations.** The linearized tangent space is $T_a=\{b\in P:(a,b)=0,\ ab=0\}$. A vector in this space might be obstructed at the next order. For a curve $a+tb+t^2c+\cdots$ the next tests are $2ac=-b^2$ and $2(a,c)=-\|b\|^2$. In particular $(b^2,z)=0$ for every $z\in\ker L_a$. Test these conditions before trying to build a manifold. A fully checkable special case is $b^2=2\omega$ with $ab=0$, which gives the entire circle $a\cos t+b\sin t$.
2. **Use the directions where multiplication commutes.** For $b\in T_a$, form $C=[L_a,L_b]$. Start with $\ker C$ and close it under multiplication in weight two. In the reference example this recovers the 98,580-dimensional even space for generic $b$. In an unknown table discard the candidate as soon as this closure exceeds 98,580. A smaller space need not rule out another choice of pair.
3. **Test the candidate using weight three.** If the closure reaches 98,580, remove the stress direction to get $W$. Check $\sum_i w_i*w_i=0$ in an orthonormal basis of $W$. With that condition, the independent primary outputs from pairs in $W$ number at most **10,647,276**. Attaining that bound forces the sign on the entire table. The [derivation](WeightThreeCount.md) gives the corresponding test for the full third grade of a subtheory and a tolerance conditional on the earlier stability estimate.
4. **Try to break the proposed selection rule.** The [two reference pairs](PairControls.md) both give complete circles of equal divisions and exactly 98,304 negative directions after exponentiation. Only one sign respects multiplication. Any argument based solely on these two features fails. Test proposed additional hypotheses on the mixed pair and on rotations of its entire circle.

## The decision point

The first proof to seek is a statement about the real zero set $Z$, independent of any classification of automorphisms. Can one force a point with a large space of unobstructed variations? In the known example 144 is the location of a smooth family, not a universal lower bound proved here.

**The first falsification test has a result.** The mixed circle has at least 146 linearized directions at one special point, but generically its local family has dimension 122. The successful circle has generic local dimension 144. So the size of a single kernel can favor the wrong example. The result is calculated in [the two controls](PairControls.md#why-the-generic-dimensions-differ).

**Multiplication distinguishes the two families.** In the mixed example one variation multiplies to zero with all the other 121 independent variations at a typical point. In the successful example there is no way to split the variations into two nonempty groups whose products across the split all vanish. The [linear test and proof](PairControls.md#how-multiplication-distinguishes-the-variations) use just the table. The 144 variations in this example have products spanning 155 dimensions. Adjoining the original state $a$ and the variations gives all $1+144+155=300$ dimensions of the symmetric matrix algebra.

**The next calculation.** At a point where every linearized variation is realized by a curve, the second-order condition in step 1 implies $T_a T_a\perp T_a$ by polarization. For every unit tangent $u$ it also gives a solvable equation $2ac=-u^2$. Use these constraints, positivity and the mixed fourth trace to bound the dimension of a family whose tangent space cannot split as above. Can one force a family of this kind, and if the dimension reaches 144, must the tangent products have the matrix form? Test any bound on both examples. If those data admit different product laws, the next constraint to test is the weight-three Gram matrix. A count of 155 products alone cannot establish the matrix form.

A successful argument must explain why the family exists, why some resulting product closure is proper, and why the sign preserves the remaining products. A statement that starts by assuming a sign, a Leech space, or an index-two subnet answers a later question. The [existing explanation of the extra symmetries](../Notes/ThreePieces.md) becomes relevant after that step.
