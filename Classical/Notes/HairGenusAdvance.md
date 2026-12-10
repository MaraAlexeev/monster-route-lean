# Transferring identities to a complex rival by counting polynomials

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

See [the independent check](HairGenusAdvanceCheck.md) for an audit and a further proposed numerical improvement.

Private argument for checking. No Lean run or priority claim.

**Proposed genus bound.** In [the finite comparison with Moonshine](HairFiniteGenus.md) one can take

```math
G=10^{96}.
```

The same graded dimensions and the all-weight-two coefficients as functions of the positions through this genus suffice even against an arbitrary complex self-dual CFT-type competitor at charge 24. As there, a single full channel at the top genus suffices. This remains far too big for practical use. It bounds the comparison once equalities are supplied. I cannot deduce those equalities from the weight-one gap.

The new point is to **reverse the direction of transfer of polynomial identities without positivity on the rival**. One failed identity would give too many independent polynomials in an ordinary matrix of variables. For the last step we use the low number of character values of the Monster and a finite interpolation calculation. Neither a one-vector generation experiment nor local rigidity of the rival is needed.

## 1. What the tests buy

Put $`n=196884`$, $`b=n^2<4\cdot10^{10}`$. Write $`P`$ for the full real weight-two cubic of Moonshine in positive orthonormal coordinates, $`Q`$ for the corresponding arbitrary complex cubic in bilinear orthonormal coordinates. By the paired tree argument in [the finite comparison](HairFiniteGenus.md), equality of the specified data gives equality of every closed contraction with at most $`2(G-1)`$ cubic vertices. A connected cubic graph with $`v`$ vertices uses $`1+v/2`$ handles. Disconnected graphs can be evaluated by components.

Write $`H`$ for the real orthogonal stabilizer of $`P`$ and $`m=|H|`$. We use $`m<10^{54}`$ and at most $`200`$ distinct traces on the full space. These follow from the known identification with the Monster, its order and 194 classes. See [Höhn and Seysen, Theorems 5.1 and 5.7](https://arxiv.org/pdf/2508.01037#page=26) and [Breuer, Magaard and Wilson, Proposition 1](https://arxiv.org/pdf/2412.12182#page=10). Even inclusion in the full complex group suffices for the bounds, since traces are constant on ambient classes.

A recipe $`A_C(X)`$ is a polynomial in the entries of a variable $`n`$ by $`n`$ matrix $`X`$, built from scalar linear combinations, products and metric contractions of copies of the test cubic $`C`$ and columns of $`X`$. All scalar coefficients are fixed complex numbers. In particular a coefficient may depend on the reference in some chosen coordinates. Its cost is the maximum number of test cubics in a term. Marker degree means ordinary degree in $`X`$.

**Forward transfer.** At cost at most $`G-1`$,

```math
A_Q=0\quad\Longrightarrow\quad A_P=0
```

as polynomial identities. Integrate $`A_C`$ times the recipe with conjugated scalar coefficients against independent standard real Gaussian marker entries. Wick contractions use at most twice the cost. The integral vanishes at $`Q`$. At $`P`$ the integrand is an absolute square. This proof provides no reverse implication by itself.

## 2. An efficient supply of reference invariants

For $`1\le k\le10^{76}`$, every degree-$`k`$ homogeneous $`H`$-invariant polynomial on the markers is realized at $`P`$ by a recipe of the same marker degree costing at most

```math
B k,\qquad B=2\cdot10^{20}.
```

Here and only here we need quantitative information about the **real reference** besides the size and character bounds. The details follow to make the cost checkable.

Write $`u=\omega/\sqrt{12}`$, $`E=u^\perp`$, $`d=n-1`$, $`f=P|_E`$. The unit of the algebra is proportional to $`u`$. Thus $`H`$ fixes $`u`$ and is precisely the orthogonal stabilizer of $`f`$ on $`E`$, since $`P(u,-,-)=I/\sqrt3`$. The trace vector of $`P`$ is $`nu/\sqrt3`$ by tracelessness on $`E`$, so $`u`$ costs one full cubic.

Use [the reference orbit estimate](FirstOrbit.md) and [its check](Review-FirstOrbit.md). Only the first four actual Moonshine traces enter it. In Frobenius norms $`A=13858/3`$, $`N=\|f\|^2=dA<10^9`$, the slice Gram is $`AI`$ and for $`g\in O(E)`$ with $`t=\|f-gf\|\le1`$ the distance from $`g`$ to $`H`$ is less than $`t/40`$ if $`t>0`$. Indeed the correcting path there has length bounded by $`R\arcsin(t/R)/(78\sqrt2)`$ with $`R^2=251472/131`$. The conclusion at $`t=0`$ holds directly.

Set $`a=1/k`$, $`D=10^{19}k`$, and weight Haar probability on $`O(E)`$ by

```math
W(g)=T_D\left(\frac{4N+a^2-2t^2}{4N-a^2}\right)^2,
```

where $`T_D`$ is Chebyshev. Outside $`t\le a`$ the weight is at most one. Inside $`t\le a/2`$ it is at least $`\exp(2D\cdot10^{-5}/k)/4`$, since the argument exceeds $`\cosh(10^{-5}/k)`$. This inner set contains the chordal Frobenius ball about identity of radius $`r=a/(6\sqrt A)`$ by telescoping the three slots and using the slice Gram. Its probability is at least $`(1+2\sqrt d/r)^{-d^2}`$ by packing disjoint half-radius balls around a maximal separated set in the ambient matrix space. The negative logarithm of this lower bound is below $`10^{13}`$ over our entire range, while the exponential in the weight has logarithm $`2\cdot10^{14}`$.

On $`E^{\otimes j}`$ for $`j\le k`$, the weighted average of $`g^{\otimes j}`$ therefore maps **onto** the $`H`$-fixed tensors. Its image lies there by invariance on the left. On each unit real fixed tensor the quadratic form is positive, since on $`t\le a`$ displacement is at most $`ja/40`$ by telescoping, and the tail has negligible relative mass. This gives invertibility on that space and then the complex statement.

Expand $`W`$ as a polynomial of degree at most $`2D`$ in $`(f,gf)`$. Each summand of the average, in output slots, is a Haar projection with up to $`2D`$ groups of three slots additionally contracted against copies of $`f`$. By the orthogonal first fundamental theorem these projected tensors are sums of metric pairings. The input contractions enter only scalar coefficients. Hence every fixed $`j`$-tensor is obtained by diagrams using at most $`2D`$ primary cubics. Returning to the full space, decompose each exterior slot into $`u`$ and $`E`$. Use $`P`$ for each cubic with primary indices and $`I-uu^t`$ on primary links. These projectors add at most two full cubics per incident primary port, a deliberately loose count. The full cost is at most $`7(2D)+2k<Bk`$. Polarizing marker polynomials proves the assertion.

## 3. A failed identity would exceed the available dimension

Write $`S_{\le L}`$ for polynomials of degree at most $`L`$ in the $`b`$ marker entries. There are many independent reference invariants. For $`L\ge m`$,

```math
m\dim S_{\le L}^H\ \ge\ \dim S_{\le L-m}.
```

Indeed choose a linear form $`v`$ separating the $`hX`$ for generic $`X`$. Send $`p`$ to the $`m`$ Reynolds averages of $`p v^j`$ for $`0\le j<m`$. This is injective by Vandermonde inversion.

**Reverse transfer.** Let a recipe $`F`$ of marker degree $`\le e=2\cdot10^8`$ and cost $`\le Be`$ satisfy $`F_P=0`$. Then $`F_Q=0`$.

Suppose otherwise. Choose a basis of $`S_{\le L}^H`$ for $`L=10^{75}`$ and recipes $`A_i`$ of cost $`\le BL`$ and marker degree $`\le L`$ giving this basis, by §2. The following polynomials on the rival side are linearly independent.

```math
(F_Q)^j (A_i)_Q,\qquad 0\le j<2m.
```

In a dependence cancel the smallest occurring power, legally since $`F_Q\ne0`$ in the polynomial ring. Apply forward transfer to what is left. Its cost is bounded by $`B(L+2me)<G-1`$. At $`P`$ only the coefficients at that smallest power survive. This contradicts independence of the reference basis.

There would be at least $`2\dim S_{\le L-m}`$ independent polynomials of degree $`\le L+2me`$. But

```math
\frac{\dim S_{\le L+2me}}{\dim S_{\le L-m}}
\le\exp\left(\frac{b(2me+m)}{L-m}\right)<2
```

by the product formula for binomial coefficients. This proves reverse transfer. The bound works because the dimension discrepancy due to reference symmetry costs at most the group order, and the number of extra independent powers beats that factor.

## 4. Short identities that force an actual isometry

Use a second matrix of indeterminates $`Y`$. For each monomial $`p(Y)`$ through degree $`2s+3`$, $`s=200`$, choose a recipe giving at the reference

```math
\ell_X(p)=\frac1m\sum_{h\in H}p(hX).
```

These are invariant marker polynomials realized by §2 at their exact marker degrees. Extend linearly and use the same notation for the transported functional at $`Q`$, where no orbit interpretation is assumed. Matrix entries in $`Y`$ always refer to the **fixed reference coordinates**, with its numerical $`P`$. The variable test cubic in a recipe enters only through contractions allowed in §1.

Let $`J=X^tX`$, $`c=\det(J)^s`$. Choose a univariate polynomial $`w`$ of degree at most $`s`$ equal to one at $`n`$ and zero on every other trace of $`H`$. Only identity has trace $`n`$. Put

```math
K_X(Y,Z)=c\,w\big(\mathrm{tr}(J^{-1}Y^tZ)\big).
```

This is polynomial by the adjugate formula. At invertible $`X`$ its value on $`hX,h'X`$ is $`c`$ times the Kronecker delta, by cyclicity of trace. Its degree in each of $`Y,Z`$ is at most $`s`$. Its marker coefficients use only Gram entries, and have degree at most $`2ns`$.

For $`p`$ through degree three define an operator on polynomials of degree at most $`s`$ in $`Y`$ by

```math
T_p v(Y)=\ell_{X,Z}\big[K_X(Y,Z)p(Z)v(Z)\big],\qquad T=T_1.
```

These are finite matrices. At the reference, the kernel on the orbit gives the following identities for generic $`X`$, hence identically.

* $`\mathrm{tr}(T)=c`$. Indeed evaluating the diagonal kernel computes the trace.
* $`T_pT_r=(c/m) T_{pr}=T_rT_p`$ whenever $`\deg p+\deg r\le3`$. In the double orbit average the middle kernel kills all unequal pairs, leaving one extra factor $`c/m`$.
* $`T_q=0`$ for each entry of $`Y^tY-J`$, and for each difference
  

```math
q=P(Y_i,Y_j,Y_l)-C(X_i,X_j,X_l)
```


  with columns as subscripts and $`C=P`$ at the reference. Here $`T_q`$ uses coefficients depending on the markers. These equations hold because the corresponding $`q`$ vanishes at every orbit point.

These are all scalar recipe identities entry by entry. For fixed $`p`$, each matrix entry has marker degree at most $`2ns+2s+3`$, and cost at most $`B(2s+3)`$. Products cost twice this. Allow three extra marker degrees and one cubic for coefficients in the last equations. Both marker degrees and costs fit §3 since $`2(2ns+2s+3)+3<2\cdot10^8`$. Thus every displayed identity holds at the rival with $`C=Q`$.

Now specialize $`X=I`$, so $`c=1`$. By the product and trace identities $`mT`$ is idempotent of rank $`m`$. On its image the operators $`D_p=mT_p`$ act with $`D_1=I`$ and $`D_pD_r=D_{pr}`$ through total degree three. Thus the matrices $`D_{Y_{ij}}`$ commute, and substituting them into each displayed equation $`q`$ gives zero. Take any simultaneous diagonal tuple after triangularization over the complex numbers. It is a numerical matrix $`Y`$ satisfying

```math
Y^tY=I,\qquad P(Y_i,Y_j,Y_l)=Q(e_i,e_j,e_l).
```

This proves the metric algebra identification. A trace detects a surviving summand even if the transported functional is indefinite or has no measure interpretation. The device is adapted from the finite moment test (additional notebook).

Finally [Dong, Griess and Lam, Theorem 2](https://arxiv.org/pdf/math/0506321) applies exactly as in the original finite comparison. The rival did not need to satisfy the primary trace estimates used in §2.

## Checks still worth making

The vulnerable points are the quantitative reference spanning estimate, the direction of the two transfers, and the distinction between the numerical reference cubic on $`Y`$ and the variable test cubic on $`X`$. In particular replacing the former by any test cubic would make the last identity useless. I found no missing implication under the stated comparison hypotheses. The first unsupported step toward unrestricted uniqueness is still to force the closed equalities. The argument makes no claim that the genus bound is sharp.
