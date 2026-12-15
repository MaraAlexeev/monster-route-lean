# Two interior energies give a symmetry

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proof proposal, 15 December. All dimensions in this note are real. Assume the [positive metric algebra and four mixed trace laws](../OneDirection/README.md), with the repeated fifth identity supplied by [Foundations §1](../Reconstruction/Foundations.md). There is no assumed axis, vertex algebra, lattice or symmetry.

Write the total stress as a nontrivial split $\omega=e+f$ with $e^2=2e$, $f^2=2f$, $ef=0$. The two multiplication operators add to twice the identity. A simultaneous eigenvector has a pair of energies $(h,2-h)$, both nonnegative by Norton. Count only the different values **strictly between 0 and 2**. These measure how the two parts act on states affected by both.

**At least two interior energies are necessary. If there are exactly two, the multiplication has a nonidentity sign symmetry.** There are only two possibilities after naming the part of smaller charge first.

| Charges | Interior energies | Full dimensions in order from energy zero to energy two |
|---|---|---|
| $1/2,47/2$ | $1/16,1/2$ | $96256,\ 96256,\ 4371,\ 1$ |
| $8,16$ | $1/2,1$ | $2296,\ 126976,\ 67456,\ 156$ |

The first case gives a charge-half axis directly. In the second the states of energy two contain **496 distinct charge-half axes** including a perpendicular pair, by [the multiplication argument](EightAxes.md). A pair suffices for the [matrix coordinates](../OneDirection/PairRoute.md). This result makes the hypothesis about **how many energies occur**, without specifying which numbers or multiplicities to look for.

**Open.** We have no proof that every table admits such a split. This criterion concerns a single simultaneous pair of operators. Counting possible values separately in several different splits does not suffice.

## A quadratic on the shared energies

Put $c=2(e,e)\le12$, so $c\ge1/2$. Discard the two stress lines $\mathbb R e,\mathbb R f$. Let $L$ denote summation on the remaining spectrum with multiplicities. The first five trace laws give the moments as follows. Set $t=c/12$, $a=2-2t$, $n=c(24-c)/48$. By [Foundations §3](../Reconstruction/Foundations.md),
$$
 L(h^i)=\sum_{k=0}^i\binom ik t^{i-k}M_k-(a+t)^i,
$$
where
$$
 (M_k)_{0\le k\le5}=
 (196883,0,13858n/3,899an,644a^2n/3+2050n^2/9,175a^3 n/3+1075an^2/9).
$$
The subtraction removes the centered line in the primary space. Its shifted eigenvalue is $a+t$.

Weight every energy by $h(2-h)$. This removes both endpoints and assigns strictly positive weight to all interior states. For $D_i=L(h^{i+1}(2-h))$ the determinant
$$
 D_0D_2-D_1^2=\tfrac{31}2 c^2(24-c)^2(142-5c)(5c+22)>0
$$
requires at least two interior energies. The unique monic quadratic orthogonal to $1,h$ under these weights is
$$
                   Q_c(h)=h^2-\frac{c+4}8h+\frac{c^2+7c+4}{248}.
$$
Both statements follow by substitution. At exactly two interior energies $Q_c$ must vanish at both, since the quadratic with those roots satisfies the same orthogonality.

## Counting the endpoint spaces

Define
$$
 F(c)=\frac{(2c-1)(5c+22)(7c+68)}{2(c^2-55c+748)} .
$$
The following two **exact defects** follow from the same five traces. Here $B_i$ denotes the full energy-$i$ space and each sum runs over the interior with multiplicities.
$$
 \begin{aligned}
 1+F(c)-\dim B_2 &=\frac{\sum_{0<h<2} h Q_c(h)^2}{2Q_c(2)^2},\\
 1+F(24-c)-\dim B_0 &=\frac{\sum_{0<h<2} (2-h) Q_c(h)^2}{2Q_c(0)^2}.
 \end{aligned}
$$
Indeed evaluate $L(hQ_c^2)$ and separate the endpoint at two. Interchanging the parts gives the other formula since $Q_{24-c}(2-h)=Q_c(h)$. The two denominators are nonzero throughout the interval. Consequently **either endpoint attaining its bound forces the other to attain its bound**, and this happens exactly when there are two interior energies. For example, a charge-eight part has dimension at most 156 at energy two. Attaining that number suffices for the second case.

## Only two charges survive integrality

If there are two interior energies, $k=F(c)$ and $l=F(24-c)$ are nonnegative integers. On $[1/2,12]$ the numerator of $F$ increases and its positive denominator decreases. The endpoint values are zero and $17917/29<618$. Thus there are only 618 possible $k$.

Here is the complete finite test, using rational polynomial factorization. Write $F=N/D$. For each $k=0,\ldots,617$, factor the cubic $N(c)-kD(c)$ over the rationals. For each irreducible factor $P$ having a real root in the interval, reduce $N(24-c)$ and $D(24-c)$ modulo $P$. They must be proportional with an integer ratio $l$, since $P$ is the minimal polynomial of the candidate charge and the denominator does not vanish there. The [exact verification](endpoint_moments.py) gives just
$$
 (k,l,P)=(0,96255,c-1/2),\qquad (155,2295,c-8)
$$
using monic factors. This test covers irrational charges as well.

At $c=1/2$ the quadratic factors as $(h-1/16)(h-1/2)$, and at $c=8$ as $(h-1/2)(h-1)$. The total dimension and first moment now give the two middle multiplicities in the table. The script checks all moments at both survivors.

## Comparison with the three-value theorem

Counting three transverse energies in [ThreeValues](ThreeValues.md) discards only two specified lines, which may leave additional copies of both endpoints. Counting interior energies discards **all** copies of both endpoints. The charge-eight case has four transverse energies and two interior energies. Neither count starts with a numerical prescription for an axis.

A split is easy to obtain by making the primary cubic stationary. The new work constrains the least possible number of different **shared** energies. Existence of a split attaining that lower bound remains a separate question.

## Controls and further results

[Independent review](EndpointReview.md) gives a shorter elementary integrality test. In the reference table an octad of coordinates has the sharp space of dimension 156. A set of eight coordinates which is not an octad has only 92. This is why charge eight alone is insufficient. The [charge-eight proof](EightAxes.md) uses the equality and trace rules without assuming any coordinates. It recovers a perpendicular pair and the [binary sign geometry](EightGraphReview.md).
