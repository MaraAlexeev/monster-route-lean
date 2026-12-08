# Why the mirror has to reveal a new symmetry

## The idea

Suppose you build Moonshine again by taking a symmetry of Moonshine itself. The old and new constructions share a collection of pieces, the ones the symmetry leaves fixed. It is tempting to start by matching each shared piece to itself, then work out how to match the others.

**That cannot work.** Even if the two constructions give exactly the same theory, no identification can keep the shared pieces in their original places point by point.

Here is how the shared pieces give the game away. Bring two insertions together and record the result as a power series in their separation. The individual insertions can change under the symmetry, but we choose them so that their changes cancel. Everything we measure in the series is therefore fixed. The series records the fractional part of an exponent. We can recover its fractional part exactly, and it tells us which twist we are in. An ordinary piece always gives an integer. No relabelling that respects the original placement of all the fixed pieces can remove the difference.

This explains a feature of the [two-circle argument](Comparison.md). There we enlarge the theory, reflect it and come back to the shared pieces. The symmetry we are looking for on those pieces **must fail to extend** to the original theory. Conjugating by a familiar symmetry of the whole theory will never suffice.

## The result

Let $V$ be simple, $g^N=1$, and $U=V^g$. Write $T$ for a $g^i$-twisted module. Pick any vector $x$ and any linear functional $f$ with $f(x)\ne0$. For $w\in U$ and $l\in\mathbb Z$, record

$$
L(w,l)=f(w_l^T x).
$$

**Theorem.** These numbers determine $g^i$ among all powers of $g$. In particular, for two distinct powers, every intertwiner between subspaces stable under the fixed algebra is zero. This works without irreducibility of the twisted modules.

For the application take $i=1$. Suppose $J$ embeds $V$ into another theory $W$. If the same numbers can be read as ordinary matrix coefficients of $J(w)$ on $W$, then $g=1$.

## A formal series remembers a fraction

If $F(X)\ne0$ and both

$$
P=(1+X)^\alpha F,\qquad Q=(1+X)^\beta F
$$

are polynomials, then $\alpha-\beta=\deg P-\deg Q$. All powers here mean formal binomial series. Put $D=(1+X)d/dX$. The product rule gives

$$
(DP)Q-P(DQ)=(\alpha-\beta)PQ.
$$

Read the coefficient at degree $\deg P+\deg Q$. This proves the formula even when the top terms on the left cancel. There are no analytic continuation or convergence assumptions.

## Finding a nonzero series

Take a nonzero eigenvector $v$ of $g$ with eigenvalue $b$. As $u$ varies in the opposite eigenspace and $m$ varies over the integers, the products $u_m v$ span $U$. Indeed, allowing arbitrary $u$ gives all of $V$ by simplicity and the single-mode spanning identity. Averaging onto the fixed space retains precisely the opposite phase.

In particular the products span the vacuum. Since $L(\mathbf1,-1)=f(x)\ne0$, choose $u,m$ with $L(u_m v,-1)\ne0$. Take $p\ge m$ large enough that $u_jv=0$ for $j>p$. Put $t=m-p-1$ and form

$$
F(X)=\sum_{n\ge0}L(u_{p-n}v,t+n)X^n.
$$

The coefficient at $n=p-m$ is nonzero. Every input to $L$ belongs to $U$.

## Where the polynomial comes from

Write $\zeta=e^{-2\pi i/N}$ and let $g^i u=\zeta^a u$. In the mode convention used here, choose $k$ sufficiently large with $k+a\equiv0\bmod N$. For large $n$, twisted Jacobi gives

$$
\sum_{j=0}^{n}\binom{k/N}{j}
L(u_{p-n+j}v,t+n-j)=0.
$$

To see why, take the three Jacobi indices $p-n$, $k/N$ and $t+n-k/N$. In one order of the two insertions the modes of $u$ acting on $x$ are already too high, by the choice of $k$. In the other order the modes of $v$ acting on $x$ become too high as $n$ grows. The iterate is all that remains. Its terms past $n$ vanish by the choice of $p$.

The displayed sum is exactly the coefficient of $X^n$ in $(1+X)^{k/N}F$. Hence this product is a polynomial. The fractional part of $k/N$ recovers $\zeta^a=b^{-i}$. Repeating for every occupied eigenvalue $b$ determines the action of $g^i$ on a spanning set, proving the theorem.

For ordinary fields the same Jacobi argument has an integer exponent. If a placement of $U$ extends to $J$ on $V$, we can carry the entire calculation across $J$, including both insertions. The exponent comparison then forces the generator to act trivially. In an actual move the first twist is by $g$ itself, of order at least two. Projection onto the first sector provides the matching nonzero matrix coefficient, giving a contradiction.

## What Lean checks

[BranchDetection](VOAProof/BranchDetection.lean) proves recovery of the twisting power and vanishing of intertwiners between different powers. [Nonextension](VOAProof/Nonextension.lean) treats ordinary insertions, every actual cyclic move from a simple source, and the restriction of the reflection in the auxiliary construction. The proof explains why the new symmetry is needed. Constructing it in general remains part of the [route problem](README.md#what-still-needs-proof).
