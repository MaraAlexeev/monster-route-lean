# The simplest possible split has to be Ising

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research argument, December 15. The result characterizes a possible first symmetry without prescribing its eigenvalues, its charge or its multiplicities. It **does not prove that a split with this property exists**.

Work with the positive real table and the [four mixed traces](../OneDirection/README.md). Split the stress as $\omega=e+f$ with $e^2=2e$, $f^2=2f$, $ef=0$, each nonzero. Measure the energy of the first part by the self-adjoint multiplication $L_e$. Discard the two chosen directions $e,f$.

**Theorem.** There are at least three different energies on the other 196,882 dimensions. There are exactly three **if and only if** one of the two parts is a charge-half axis. With that part first, the energies and their dimensions must be

| Energy | Dimension |
|---:|---:|
| 0 | 96,255 |
| $1/16$ | 96,256 |
| $1/2$ | 4,371 |

By the [mixed-product argument](../Reconstruction/Foundations.md), negating precisely the middle space preserves multiplication. The theorem decides the equality case of a *count*, with no assumed fusion rules. One still needs an existence argument, and a further step to reach the whole group.

## Why an arbitrary split reduces to one scalar

On the primary space $E=\omega^\perp$ put $X=F_x$, multiplication by $x$ followed by primary projection. Center the smaller-charge part and normalize to obtain a real unit $x$. With $c=2(e,e)\le12$,
$$
 n=c(24-c)/48,\quad x=(e-c\omega/24)/\sqrt n,\quad
 Xx=m x,\qquad m=(2-c/6)/\sqrt n\ge0.
$$
The transverse space is $x^\perp$ inside $E$. On it $L_e=cI/12+\sqrt n X$, so the two operators have the same number of different eigenvalues. The ceiling $m\le92/\sqrt{564}$ follows from $c\ge1/2$ in [Foundations §3](../Reconstruction/Foundations.md). Conversely every stationary unit primary line gives a split, by choosing the orientation $m\ge0$ and solving the displayed decreasing formula for $c$.

Write $T_i$ for the sum of the $i$-th powers of the transverse eigenvalues of $X$. The repeated fifth trace follows from the mixed laws by [Foundations §1](../Reconstruction/Foundations.md). Together the formulas say
$$
 \begin{aligned}
 (T_i+m^i)_{i=0}^5
  =\left(196883,0,\tfrac{13858}3,899m,
       \tfrac{644}3m^2+\tfrac{2050}9,
       \tfrac{175}3m^3+\tfrac{1075}9 m\right).
 \end{aligned}
$$
Use $m^0=1$ also at zero. Put $s=m^2$. The Gram matrix $H=(T_{i+j})_{0\le i,j\le2}$ of $1,z,z^2$ has determinant
$$
            \frac{92}3(2343s+6724)(526604-8319s)>0.
$$
At least three values are necessary. Let $P=z^3+bz^2+dz+a$ be the unique monic cubic orthogonal to these three polynomials for the transverse list. Its lower coefficients in increasing order are $-H^{-1}(T_3,T_4,T_5)^t$. If there are only three values, their monic root polynomial is precisely $P$. Thus every eigenvalue is a zero of $P$. Conversely that vanishing suffices.

## Short proof using one more trace relation

The [seventh trace identity](../Tests/Traces/Seventh.md) is an earlier tensor calculation from the same four laws. Its application at a stationary vector fixes
$$
 \operatorname{tr}X^7-\tfrac74m\operatorname{tr}X^6
 =-\tfrac{637}{54}m-\tfrac{2513}{36}m^3-\tfrac{301}{12}m^5.
$$
This is just enough. Multiply $P^2$ by $\rho-z$ with $\rho=7m/4+2b$. The two highest coefficients are now exactly $-1$ and $7m/4$, so the unprescribed sixth moment cancels. Summing over all transverse eigenvalues with multiplicity and substituting gives
$$
 \boxed{\quad
 \sum_\lambda(\rho-\lambda)P(\lambda)^2
   =\frac{m(2116-141s)(2343s+6724)(3009s+5776)(8319s+37156)}
   {6348(526604-8319s)^2}.\quad}
$$
The [exact calculation](weighted_seventh.py) verifies this factorization. If there are only three energies, the left side vanishes. Apart from $m=0$, the only possible zero is $s=2116/141$, precisely the charge-half endpoint. At zero one has $P(z)=z^3-25z/507$. Then the second moment requires $2342002/25$ nonzero values counted with multiplicity. This is not an integer. At charge one half, the actual energies and dimensions are as in the table by the equality calculation in Foundations.

**At a local maximum** of the primary cubic, each transverse eigenvalue is at most $m/2$ by the second variation. For $m>0$,
$$
 \rho=\frac{5m(91509s+8188604)}{92(526604-8319s)}>m/2 .
$$
The formula measures a sum of nonnegative errors there. It does not give a reason for the sum to be zero. A smaller maximum requires a strictly positive total contribution from the failure of three-value support.

## An independent arithmetic proof with only the first five moments

Even a bare list of real numbers with the displayed six power sums, the bound on $m$, and at most three values must give this same endpoint. This stronger statement about lists uses the integrality of the three multiplicities and needs no seventh trace.

Let $w_i$ be the multiplicities and $\lambda_i$ the three distinct numbers. Sum $P(Z)/(Z-\lambda_i)$ over the list, interpreting the quotient as a polynomial. One gets
$$
 w_iP'(\lambda_i)=T_2+(\lambda_i+b)T_1+
  (\lambda_i^2+b\lambda_i+d)T_0 .
$$
Eliminating $\lambda_i$ against $P$ gives a cubic in a multiplicity variable with roots $w_i$, counted even if two masses agree. Its normalized coefficients give two rational functions of $s$, the pair-product sum and product of the three multiplicities. Eliminating $s$ gives an integer polynomial of degree seven in those two symmetric functions. This last relation can be tested modulo any positive integer. We never reduce an unknown real eigenvalue or charge modulo a prime.

The [first exact computation](three_values.py) sieves by 449 and 457. Their product exceeds 196,882, so two residues determine any multiplicity. Of 17,494 triples left to test as integers, only $(4371,96255,96256)$ survives. At those values the two polynomials in $s$ have greatest common divisor $141s-2116$ up to scale. A [fresh proof from the statement](ThreeReproof.md) uses a different sieve. A [third calculation](ThreeReview.md) avoids resultants using the determinant and inverse of the three-by-three moment matrix. The latter two give details for reproducing the integer calculation.

## Limits and controls

* The integral count is essential in the five-moment proof. At $m=0$ put mass $1171001/25$ at each of $\pm5/\sqrt{507}$ and the remaining mass at zero. This positive measure passes all displayed moment identities, including the seventh. It cannot be the eigenvalue list of a finite matrix.
* For a shortest-line charge-one coordinate in the reference example, the [energy calculation](FivePercentReview.md) has five strictly interior energies as well as endpoints. Having a split alone does not suffice.
* The sharp question is now whether some split has the fewest permitted energy levels. A bare reformulation of that existential question supplies no evidence for it. A separate direction is to try to deduce a low number of energy levels from an independent geometric or physical condition, with the charge-one coordinate as a control.

[Independent review of the seventh identity](SeventhReview.md) gives a denominator-free proof. [TwoEnergies](TwoEnergies.md) instead counts only strictly interior energies. It gives a second case with substantial extra geometry.
