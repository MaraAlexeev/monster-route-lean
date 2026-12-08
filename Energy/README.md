# Why the twisted energy levels leave no gaps

*A proof from the angles of the Leech kissing configuration. [The theorem in Lean](../VOAProof/GridRoute.lean) · [The finite check](../VOAProof/AllSpectra.lean)*

A Leech move can hide a low energy level. Suppose its new states start at $29/30$, and every available jump costs at least $3/30$. They can step right over level one. Why should the absence of states at level one tell us where they started?

The answer comes from touching spheres. Take one direction of contact and rotate it by a lattice symmetry. In the right units the overlap of the two directions is an integer. It can never be 3. A little polynomial detects that missing value. Averaging this polynomial over all directions of contact lets us reject an otherwise plausible list of energy jumps.

**Theorem.** Suppose a Leech move of order $n$ leaves its destination without currents. Then $n\leq78$. There is a single integer $b$ between 1 and 5 such that the occupied weights of **every** irreducible lowest-weight model of the generator twist are exactly

$$1+\frac{b}{n},\quad 1+\frac{b+1}{n},\quad 1+\frac{b+2}{n},\quad\ldots.$$

In particular the ground weight $h$ exceeds one. This supplies the strict energy inequality in [Carnahan, §2](https://arxiv.org/pdf/1707.02954). The bound applies to the generator twist. The other powers can have different spectra.

The statement about occupied weights gives no multiplicities. Its use is that we can always choose a comparison vector at weight two. We explain what still needs to be compared at the end.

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

## Why every subsequent tick occurs

To prove the stronger theorem, go back to the 698 spectra with $h>1$. For each one, ask whether all the following hold.

- The period $n$ is at most 78.
- The integer $a=nh$ satisfies $n<a\leq n+5$ and $a\leq 2n$.
- One angle is exactly $1/n$ of a turn.

There are 135 immediate successes. Each of the other 563 fails the same quartic test for a signed power. These counts describe a search that stops as soon as the bounds hold. Some successes may fail other tests. They need not come from genuine lattice symmetries.

Now set $b=a-n$. The direction with angle $1/n$ gives a creation operator increasing weight by exactly $1/n$. Its opposite lowers weight, and their commutator is a nonzero scalar. Starting from a lowest vector, repeated creation can never give zero. If it did, applying the lowering operator to the first zero would give a nonzero multiple of the preceding vector. Conversely the [spectrum theorem](../VOAProof/ExactSpectrum.lean) puts every weight on the same grid. This proves the claim. Since $a\leq 2n$, the sequence includes two and every larger integer.

## Where computation enters the proof

[Lean bounds the block orders](../VOAProof/PoolCheck.lean) and [proves coverage](../VOAProof/SpectrumTree.lean) by induction on the unused dimension. There is room for at most 24 blocks. At each step we append any block that fits and is at least as large in order as the preceding one. Sorting loses no possibilities.

[The checker](../VOAProof/EnergyCheck.lean) works with integers. If $nh$ is integral and the three tests fail, a hint must exhibit either jumps reaching one or a signed power with negative quartic sum. Lean verifies that the jumps exist or recomputes the sum from the actual blocks. A wrong hint cannot establish the result.

The [enumeration](../VOAProof/AllSpectra.lean) is split across files to bound memory use. Lean checks each branch by kernel reduction and proves that the branches cover the search. [StrictEnergy](../VOAProof/StrictEnergy.lean) applies this calculation to an arbitrary actual turn. The numerical tallies in the exposition come from Python. The theorem requires no trust in Python or in those tallies.

The normal Lean build reads the checked-in branches and hints directly. To reproduce the stronger tally and check the generated files separately, run

~~~sh
python3 Energy/grid_counts.py
python3 Energy/witnesses.py | cmp - VOAProof/EnergyHints.lean
out=$(mktemp -d)
python3 Energy/branches.py "$out"
for f in "$out"/*.lean
do
  cmp "$f" "VOAProof/$(basename "$f")" || exit 1
done
~~~

## What remains to identify

[FrameCondition](../VOAProof/FrameCondition.lean) writes the angles as a signed sum of complete cycles. With the exponents $a_d$ used above, Lean gives

$$\sum_d a_d=0,\qquad \sum_d d a_d=24,\qquad
-\sum_d \frac{a_d}{d}=\frac{24b}{n}>0.$$

The first equality counts fixed directions. The last equality includes the integrality of $n(h-1)$. This puts the comparison with Carnahan in the same numerical language.

[GridRoute](../VOAProof/GridRoute.lean) gives an exact test for a realized turn. Choose any irreducible lowest-weight twist and a weight-two vector $x$ with a linear functional $f$ satisfying $f(x)=1$. We need a copy of the fixed algebra in Moonshine, a corresponding vector in a primitive symmetry sector and a normalized functional there. For every homogeneous fixed state $u$ of weight $j$, the two readings of

$$f(u_{j-1}x)$$

must agree under that identification. The vector is at weight two. The test still ranges over fixed states of every weight. Constructing these matches and treating the separate moves starting at Moonshine remain open steps in this formalization.

## A second use of the same angles

[A rotation that tells the whole time](Return.md) uses the fifth moment to detect the full order of a Leech symmetry on a single eigenvector. This gives an exact test for a return from Moonshine to Leech.
