# What the squares leave out

The projected tests in [the charge-two example](Controls.md) add squares of individual multiplication coefficients. They lose the relative signs. **One can choose the example passing even §3 with less than one percent of the correlation required by the third trace.** Whether this trace and the remaining laws force the maximum to be 4 stays open.

## Four products

At a stationary point use [the peak notation](Peak.md). Use lowercase indices for individual transverse basis vectors and write $\lambda_i=(h_i-c/12)/\sqrt n$, where $n=c(24-c)/48$. Put $f_{ijk}=(v_i v_j,v_k)$ and $T_i=(f_{ijk})_{jk}$. On splitting off the primary line $\mathbb R x$, the multiplication matrix of $v_i$ has zero top left entry, off-diagonal vector $\lambda_i v_i$ and lower block $T_i$. The full primary third trace requires, **for every triple**,

$$
 \operatorname{tr}(T_iT_jT_k)
 =(899-\lambda_i\lambda_j-\lambda_i\lambda_k-\lambda_j\lambda_k) f_{ijk}.
$$

There are precisely three terms in the trace visiting the radial line. Multiply by $f_{ijk}$ and sum. The four factors have the incidence pattern of the four faces of a tetrahedron. Each index labels a shared edge.

$$
 \mathcal T=\sum_{i,j,k,a,b,l} f_{ijk}f_{iab}f_{jbl}f_{kla}
 =\sum_{ijk}(899-\lambda_i\lambda_j-\lambda_i\lambda_k-\lambda_j\lambda_k) f_{ijk}^2 .
$$

The right side depends only on the 560 block masses. For the example it exceeds **800 billion**. The left side can be made smaller than **8 billion** in absolute value while retaining those masses, global maximality at 2 and all the other tests of [Controls](Controls.md).

## Why the comparison is simultaneous

Use the exact-radius random construction of Controls §2. Write $N=196882$ and $w_{ijk}$ for the variance bound of that section, indexed by blocks or coordinates as appropriate. Take $w_*=\max_{ijk}w_{ijk}\le0.0000081$. Different unordered basis triples have independent signs. Joint even moments of a uniform sphere vector are bounded by those of independent Gaussian coordinates with matching variances. To see this multiply the sphere vector by an independent Gaussian radius normalized to mean square one and apply Jensen to powers of its square.

Discard zero terms with repeated indices within a face. If two of the four unordered faces agree, the other two must agree as well. For instance equality of the first two forces $a=j,b=k$, since $b=j$ gives a repeated index on the third. Use the triangle inequality in $L^2$. For distinct face types $s,t$ the norm of $f_s^2f_t^2$ is at most $3w_s w_t$ by the fourth Gaussian moment. If all four faces agree the bound is $\sqrt{105}w_*^2$, and there are at most $N^3$ choices. Thus a bound for the paired part is

$$
 9\sum_{J,K} d_Jd_K\left(\sum_I d_I w_{IJK}\right)^2+11N^3 w_*^2 ,
$$

using the three pairings, where capital letters denote blocks. Including coincidences again in the first term only enlarges the estimate.

Terms with four distinct faces are orthogonal in expectation unless they have the same unordered set of faces, by sign symmetry. Such a set occurs at most $24\cdot6\cdot2$ times. Order the four faces, then order the first triple and choose which of the two unused labels in the second is $a$. The third determines $l$. Here unused means the two labels other than $i$ in the second face. Each term has second moment at most $w_*^4$. The squared norm of the unpaired part is therefore at most $288N^6 w_*^4$.

The [exact calculation](peak/corr.py) bounds the total $L^2$ norm by 215 million. Thus the probability of $|\mathcal T|\ge 8$ billion is below $0.0008$.

For the random sphere tensor let $S=\sup_y (Z(y)-0.89\delta(t))$ as in Controls §3. The same comparison gives $\mathbb E S\le\sqrt{18w_*\,21}<0.05534$. Testing the last block with both signs gives $S\ge-0.65$. Therefore $\Pr(S<0.056)>(0.056-0.05534)/(0.056+0.65)>0.0009$. There is a simultaneous choice with both properties. One may also avoid the measure-zero set satisfying the full second trace.

## A test for the next argument

The third trace constrains a signed sum of three products for **each** entry. The tetrahedral sum measures one consequence. An argument using only the previous block totals and global maximality cannot even recover this consequence. The next question is whether the entrywise equation, together with the bilinear second trace, forces a larger peak on the transverse space than the global bound permits. A test on the fourteen blocks of the example would already distinguish this approach from the earlier one. The estimate here does not rule out other choices of signs and magnitudes with those block totals.
