# Reading the mixed traces from the sphere

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

*Private classical derivation. This resolves a normalization issue in the reconstruction argument.*

There are two reasons to check the fifth trace carefully. Adding traces with two adjacent inputs exchanged helps isolate the multiplication table. Its alternating part determines the five-point function. In the conventions of [Matsuo, (2.2) and Corollary 4.1](https://arxiv.org/pdf/math/0007169), the arXiv text prints **52** multiplying the normalized alternating form. The calculation below gives **26**. The other coefficients needed on primary inputs agree. Both uses in the present proof survive the correction.

The calculation starts from the Virasoro action and sphere poles. It never assumes a trace formula of length five. All rational arithmetic can be reproduced using the short files linked below.

## 1. Sphere functions with at most five insertions

Use the [hypotheses and notation of the reconstruction proof](Orbifold-next.md). Write $`z_{ij}=z_i-z_j`$, $`g_{ij}=(a_i,a_j)`$ and $`f_{ijk}=(a_i a_j,a_k)`$. The fields here are weight-two quasi-primaries, which includes all of $`B`$ since $`V_1=0`$. Their vacuum sphere function has decay of order four in each coordinate. Its fourth pole at a collision inserts the pairing, its third pole vanishes, and its double pole inserts the product.

Knowing just these poles determines the function through four points. Indeed any ambiguity multiplied by $`\Delta=\prod_{i<j}z_{ij}`$ is polynomial of degree at most $`n-5`$ in each variable. At five points this leaves at most a constant divided by $`\Delta`$.

Here is an explicit solution to the pole conditions. In each row multiply the tensor by the rational function in the second column and include each distinct labelling once. Write


```math
Q(ijk)=(z_{ij}z_{jk}z_{ki})^{-2},\qquad
 R(ij|kl)=
 \frac{1}{z_{ij}^2z_{kl}^2 z_{ik}z_{il}z_{jk}z_{jl}} .
```

| Tensor | Rational function |
|---|---|
| $`g_{ij}`$ | $`z_{ij}^{-4}`$ |
| $`f_{ijk}`$ | $`Q(ijk)`$ |
| $`g_{ij}g_{kl}`$ | $`z_{ij}^{-4}z_{kl}^{-4}`$ |
| $`(a_i a_j,a_k a_l)`$ | $`R(ij\mid kl)`$ |
| $`g_{ij} f_{klm}`$ | $`z_{ij}^{-4}Q(klm)`$ |
| $`((a_i a_j)a_k,a_l a_m)`$ | $`S(ij\mid k\mid lm)`$ |

In the last row average the following expression and its copy interchanging $`l,m`$.


```math
\frac{1}{
 z_{ij}^2 z_{lm}^2
 z_{ki}z_{kj}z_{kl}z_{km}z_{il}z_{jm}} .
```


This average has both pair symmetries and is unchanged by exchanging the two ends of the tree. Collapsing $`i,j`$ in its double pole gives precisely $`R((ij)k\mid lm)`$. Collapsing $`l,m`$ gives the other channel. There are no other double poles in this term. The fourth and remaining double poles in the table follow directly. For instance at five points a pair in a triangle collapses to a pairing of the merged product with the remaining triangle input. This supplies the disconnected terms of the four-point function. The degrees at infinity also agree.

At five points add $`A/\Delta`$. Joint permutation symmetry makes $`A`$ alternating in the inputs. Every other tensor in that part of the table has a symmetric pair. Apply the normalized alternation in the inputs alone and take the coefficient with exponents $`(-4,-3,-2,-1,0)`$ in descending radii. The coefficient in $`1/\Delta`$ is one, so $`A`$ is exactly the normalized form of Matsuo (2.2).

## 2. A trace as a Laurent coefficient

From here take the $`n`$ inputs primary, with $`2\le n\le5`$. Write their function as $`F(z)`$. Insert two further fields, from dual bases of the **whole** of $`B`$, at $`x`$ and zero and sum over the basis. Call the result $`D(x;z)`$. Set


```math
P(x)=\prod_i(x-z_i)^2,\qquad m=2n-4 .
```


Extract $`x^m`$ in $`P D`$ at infinity and then $`z_1^{-2}\cdots z_n^{-2}`$ in descending radii. Sending $`x`$ to infinity gives the adjoint pairing with the state at zero. Each remaining extraction acts by multiplication on $`B`$. Thus the result is $`\operatorname{tr}(R_{a_1}\cdots R_{a_n})`$.

Compute the same number at the origin by subtracting the Taylor contributions of the poles away from zero. This is partial fractions in $`x`$. The principal part at zero contributes no nonnegative power, and the polynomial part agrees in both expansions.

**Poles away from zero.** Write $`P_i=P/(x-z_i)^2`$ and $`F_i=F(z_1,\ldots,0,\ldots,z_n)`$, moving the $`i`$th input to zero. The entire principal part of $`P D`$ at $`z_i`$ is


```math
F_i\left(\frac{P_i(z_i)}{(x-z_i)^2}
          +\frac{P_i'(z_i)}{x-z_i}\right).
```


Only the original fourth pole contributes. Its paired basis sum puts $`a_i`$ at zero. The Taylor coefficient to subtract is therefore


```math
F_i\left((m+1)z_i^{-m-2}P_i(z_i)
               -z_i^{-m-1}P_i'(z_i)\right).
```


To get exponent $`-2`$ in $`z_i`$, only degree $`m`$ of $`P_i`$ matters, with net multiplier $`(m+1)-m=1`$. The remaining variables have total degree two in that piece of $`P_i`$. This explains the finite sum called `poles` in the calculation.

**At zero.** The two new fields give $`\sum_{k\ge0}x^{k-4}\kappa_k`$ inserted at zero, with the full quadratic Casimirs of Matsuo. The required coefficient uses only $`k\le 2n`$. The [vacuum projection argument](Orbifold-next.md) puts all these states in the Virasoro vacuum space. Their coefficients can be checked without taking any trace formula on trust. Subtract $`L(2-k)\omega/12`$ from $`\kappa_k`$ to obtain $`\lambda_k`$ for primary basis pairs. Start with $`\lambda_0=196883\,\mathbf1`$. The identities


```math
L(j)\lambda_k=(j+k-2)\lambda_{k-j}\qquad(1\le j\le k)
```


determine the vacuum descendants uniquely, since a difference would be a positive-weight singular vector in the irreducible Virasoro vacuum module. The [Virasoro check](casimir_check.py) verifies every identity on the coefficients in [the input table](five_point_check.py), which uses the even entries printed after Matsuo (2.9) and skew symmetry for odd entries.

An outer $`L(-s)`$ at zero acts on the remaining function by the sphere Ward operator


```math
\sum_i \left(2(s-1)z_i^{-s}-z_i^{1-s}\partial_i\right).
```


Thus to read a coefficient with exponent vector $`d`$, sum the inner coefficients at $`d+s e_i`$ with multipliers $`s-2-d_i`$. Once all modes are removed we need only coefficients of the elementary rational functions above. Expanding each factor $`(z_i-z_j)^{-b}`$ by the binomial theorem in the ordered region finishes the calculation.

For clarity, choosing in $`P`$ a term of degree $`r_i`$ in $`x`$ from factor $`i`$ gives coefficient $`1,-2,1`$ for $`r_i=0,1,2`$, times $`z_i^{2-r_i}`$. This calls for $`k=2n-\sum r_i`$ and exponents $`d_i=r_i-4`$ in the Ward calculation.

## 3. Results

The [mixed trace calculation](mixed_check.py) evaluates all placements at five points. The table groups them by cyclic and reversal symmetry. With labels starting at 1 the multipliers are as follows.

| Input tensor in the table | Trace multiplier |
|---|---:|
| Pairing | 4620 |
| Cubic | 900 |
| Two pairings | 52 |
| Four-point tree, partition $`12\mid34`$ or $`14\mid23`$ | 166 |
| Four-point tree, partition $`13\mid24`$ | −116 |
| Pairing times cubic | 8 |
| Five-point tree $`12\mid3\mid45`$ and cyclic images | 30 |
| Five-point tree $`14\mid3\mid25`$ and cyclic images | 4 |
| Five-point tree $`15\mid3\mid24`$ and cyclic images | −22 |
| Normalized alternating form | **26** |

The first trace vanishes on primary inputs by modularity. Mixed traces involving the stress direction follow by $`R_\omega=2I`$. The [full-space check](full_trace_check.py) substitutes the stress vector into every slot of the nonalternating formulae and obtains twice the preceding trace in each case. The tree contractions use the full product, including intermediate stress components. Splitting off the stress direction only after this calculation gives exactly the equations of the [primary-space rigidity proof](Local-algebra-next.md).

For the alternating entry the nonzero contributions at zero, in order from $`k=3`$ to $`10`$, are


```math
-98442,\quad 973332,\quad -3897500,\quad 8345512,
```

```math
-10427092,\quad 7650922,\quad -3065806,\quad 519100.
```


They sum to 26. The other poles contribute zero in this entry. The [separate alternating calculation](five_point_check.py) checks this with an expansion specialized to the Vandermonde. The [independent review](Review-reconstruction.md) gives a further check by a different method.

For reproduction, keep the Python files together and run `python3 -B casimir_check.py`, `python3 -B mixed_check.py` and `python3 -B five_point_check.py`. Only the standard library is used. The [full-space](full_trace_check.py) and [primary-space](check_local_rigidity.py) calculations of infinitesimal rigidity start from the trace identities. Neither uses the value of the alternating multiplier.

## A concrete check using a pentagon

One can see the discrepancy on five particularly simple states in the known Leech inversion extension. Choose five orthonormal oscillator directions $`h_1,\ldots,h_5`$, use subscripts cyclically, and take


```math
a_i=h_i(-1)h_{i+1}(-1)\mathbf1 .
```


Each direction occurs twice. Wick contraction therefore gives just $`\prod_i z_{i,i+1}^{-2}`$. Alternate over the five labels with the factor $`1/120`$, multiply by $`\Delta`$ and evaluate at $`(0,1,2,3,4)`$. The result is $`A=1/2`$. The [short check](five_point_check.py) sums all 120 terms.

One can also do this by hand. Extract the ordered coefficient with exponents $`(-4,-3,-2,-1,0)`$ directly. Of the twelve undirected cycles, only $`12345`$ and $`12453`$ contribute. To see this, orient each edge from its smaller label to its larger one. A binomial term on an edge moves a nonnegative number of powers forward, starting from exponent $`-2`$ at the smaller label. Vertex 1 sends no powers. Vertex 2 must neighbor 1 and send one power along its other edge. Vertex 3 must have exactly one outgoing edge and forward any power it receives. Vertex 5 receives no powers. Vertex 4 must send an edge to 5 and receive the one power. It travels either through vertex 3 or directly from 2. These give the two cycles above. Both permutations are even and their coefficients are $`2^2`$ and $`2`$. The average is $`(4+2)/12=1/2`$.

Now compute the alternating trace on the three pieces of weight two in the [Leech inversion construction](https://arxiv.org/abs/2508.01037). On the 24-dimensional oscillator space $`H`$ put $`M_i=E_{i,i+1}+E_{i+1,i}`$. The normalized alternating trace of their product is $`s=10/120`$. Only the ten cyclic walks around the pentagon contribute and all have even sign.

* On the norm-four lattice lines the operators are diagonal, so the contribution vanishes.
* On the twisted part the single half-oscillator gives $`M_i/2`$ on each of 4096 copies. The commutator of the half-integer modes supplies the factor $`1/2`$. There is no scalar correction for these orthogonal inputs. This contributes $`128s`$.
* On $`\operatorname{Sym}^2 H`$ the operators are induced by $`M_i\otimes I+I\otimes M_i`$. Insert the projector $`(I+\mathrm{swap})/2`$. In the identity term no proper nonempty subset of the pentagon closes, leaving $`24s`$. The swap term concatenates the two ordered subsequences assigned to the two factors. Alternation weights each choice by the sign of the corresponding permutation. For subsequence lengths zero through five the signed counts are $`1,1,2,2,1,1`$. This adds $`4s`$.

The observed alternating trace is therefore $`156s=13`$. Dividing by $`1/2`$ gives **26**. This example tests the normalization on a nonzero value. The sphere argument above explains why the same coefficient works for every candidate.
