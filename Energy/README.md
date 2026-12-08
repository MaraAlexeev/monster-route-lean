# A quartic rules out low ground energy

*An argument with a reproducible integer calculation. The end-to-end implication on this page has not yet been checked in Lean.*

A Leech move can hide a low energy level. Suppose its new states start at $29/30$, and every available jump costs at least $3/30$. They can step right over level one. Why should the absence of states at level one tell us where they started?

The answer comes from touching spheres. Take one direction of contact and rotate it by a lattice symmetry. In the right units the overlap of the two directions is an integer. It can never be 3. A little polynomial detects that missing value. Averaging this polynomial over all directions of contact lets us reject an otherwise plausible list of energy jumps.

**Proposition.** For any admissible Leech move whose target has no currents, the lowest weight $h$ of the generator twist satisfies $h>1$.

This supplies the strict energy inequality in the no-massless-states condition in [Carnahan, §2](https://arxiv.org/pdf/1707.02954). Identifying the extension in that paper with a move under our sector rule is a further step.

## The geometry

Write $X$ for the 196,560 shortest vectors, of squared length four. For any lattice isometry $b$ and any $x$ in $X$, put $t=(x,bx)$. Integrality and the minimum norm give

$$t\in\{-4,-2,-1,0,1,2,4\}.$$

Indeed, unless $bx=\pm x$, both $x+bx$ and $x-bx$ have squared length at least four. Consequently

$$P(t)=t(t-1)(t-2)(t-4)\geq 0.$$

This inequality holds for every signed power $b=\pm g^k$ of our lattice turn.

The mean of $P$ over $X$ depends only on four traces. To see why, set $A=2(b+b^{-1})$. With $u=x/2$ a unit vector we have $t=u^TAu$. The shell agrees with the sphere on all polynomials of degree at most eight here. This follows by polarization from the [even shell moments](../VOAProof/ShellMoments.lean) and antipodal symmetry.

Write $T_j=\operatorname{tr}(A^j)$ and $D_j=24\cdot26\cdots(24+2j-2)$. Define $M_j=D_j\,\mathbb E[t^j]$. Then

$$
\begin{aligned}
M_1&=T_1,\\
M_2&=T_1^2+2T_2,\\
M_3&=T_1^3+6T_1T_2+8T_3,\\
M_4&=T_1^4+12T_1^2T_2+12T_2^2+32T_1T_3+48T_4.
\end{aligned}
$$

For a quick derivation, multiply a uniform unit vector by an independent chi-distributed radius in 24 dimensions. The result is a standard Gaussian vector $Z$, and the $2j$-th radius moment is $D_j$. Diagonalizing the symmetric matrix $A$ and integrating each Gaussian coordinate gives

$$\mathbb E\exp(s Z^TAZ)=\det(I-2sA)^{-1/2}
=\exp\left(\sum_{j\geq1}\frac{2^{j-1}T_j}{j}s^j\right)$$

near zero. Read off the first four derivatives. In particular every signed power must pass the integer test

$$D_4\,\mathbb E[P(t)]=M_4-210M_3+11760M_2-174720M_1\geq0.$$

### What Lean checks here

The [Lean proof of the moments](../VOAProof/QuarticShell.lean) gives a second derivation without integration. Apply the differential operator $\sum A_{ij}\partial_i\partial_j$ repeatedly to the directional moment identities of the shell. On one side each pair of derivatives reads off a quadratic form. On the other side it either closes a matrix product into a trace or joins two shorter products. Four applications give the displayed fourth moment.

[The resulting inequality](../VOAProof/QuarticBound.lean) uses one vector from each antipodal pair and the matrix $(b+b^{-1})/2$ acting on vectors of length two. This accounts for the different numerical factors. In fact Lean proves the shell sum is a nonnegative integer. [Transport to the 24 angles](../VOAProof/AngleObstruction.lean) then gives the test for every signed power, together with the energy and missing-level constraints. [Lean also verifies the decomposition into primitive blocks](../VOAProof/WholeSpectrum.lean), including the exact common period. Here is the idea. The trace of every power is an integer. Use these integers as the coefficients of a polynomial, starting with the trace of the identity. At the inverse of an eigenvalue its value is the order times the multiplicity, by summing geometric series. A rational polynomial taking a rational value at one primitive root takes that same value at every primitive root of the same order. We can therefore remove a complete block and repeat.

## The finite argument

By [the lattice action and period results](../VOAProof/LeechLifts.lean), the turn induces a fixed-point-free integral isometry $g$ of the same order $n$. Its characteristic polynomial is a product of cyclotomic polynomials $\Phi_d$, with $d>1$. The degrees $\varphi(d)$ add to 24, and the least common multiple of the block orders is $n$. No block is missed by searching through $2\cdot24^2$. Indeed $\varphi(p^a)^2/p^a=p^{a-2}(p-1)^2$ is at least one except at $p^a=2$, where it is one half.

For each primitive root in each block write its angle in turns as $r/n$, with $0<r<n$. The [twisted spectrum](../VOAProof/ExactSpectrum.lean) starts at

$$h=\frac{1}{4n^2}\sum_r r(n-r)$$

with multiplicity of angles included. Its support consists of $h$ plus all nonnegative sums of the jumps $r/n$. The cyclic rule requires $nh$ integral and retains the entire integral part of the generator twist. Thus a jump sum of $1-h$, including the empty sum, would give a current.

For comparison with the frame shape convention, a complete block of all $d$th roots contributes $(d-1/d)/24$ to $h$, by summing $j(d-j)/(4d^2)$ for $0\leq j<d$. Thus if $\det(xI-g)=\prod_d(x^d-1)^{a_d}$, then $h-1=-\sum_d a_d/(24d)$ since $\sum_d da_d=24$.

[The short calculation](check.py) enumerates the multisets of blocks in nondecreasing order. For traces it subtracts the sums for proper divisors from the sum over all $d$th roots. The latter sum of $k$th powers is $d$ if $d$ divides $k$, and zero otherwise. Only integer operations are used.

| First applicable test | Spectra |
|---|---:|
| $nh$ fails integrality | 35,331 |
| $h>1$ already | 698 |
| Weight one occurs | 66 |
| A signed power has negative mean | 109 |
| **Total** | **36,204** |

The last row of cases is impossible by the geometry. All spectra compatible with a current-free move therefore have $h>1$. The 698 count includes formal spectra with no known realization in this argument. It counts neither isometries nor orbifolds.

## One example and a way to check every case

Take four blocks of order 2, six of order 6 and two of order 10. Their degrees add to 24. The order is 30, the ground weight is $29/30$, and the smallest jump is $3/30$. Weight one is skipped. But $b=-g^3$ gives a scaled mean of $-1{,}382{,}400$. No such isometry can preserve the shell.

Run the following from the repository root with Python 3.9 or later. The second command prints a witness for each of the 109 exclusions. Any unresolved case stops the calculation with an error.

```sh
python3 Energy/check.py
python3 Energy/check.py --witnesses
```
