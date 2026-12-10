# Check of the order-two and order-three rotation counts

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Pass for both rotations**, assuming the [boundary note](Icosahedral-boundary.md) and the transverse upper bound $`h\le1`$ on $`V_2`$. The latter needs a maximum on the appropriate sphere, since optimizing only among stresses of the same charge would give no Hessian bound. The argument needs just the modular transformation with the index-one Gaussian. I would avoid claiming the usual full Jacobi translation law, since the combined series has fractional charges.

## Restriction and multiplicity

Write $`A=V_{A_1}^{A_5}`$, $`D=\langle g\rangle`$ of order $`p=2,3`$, $`B=V_{A_1}^D`$. In units with root charges $`\pm2`$, $`B`$ is the lattice theory of the index-$`p`$ sublattice. The $`g`$-twists have charge sets


```math
2\mathbb Z+1/p,\qquad 2\mathbb Z+1+1/p
```


up to the common choice of twist sign. Splitting each into residues modulo $`2p`$ gives its $`p`$ simple $`B`$ labels. Each charge $`m`$ has intrinsic weights $`m^2/4+\mathbb Z_{\ge0}`$, with a single Fock ground vector.

Use [Dong–Ren–Xu, Theorems 3.1–3.3](https://arxiv.org/pdf/1507.03306#page=10) on twisted-module orbits. It is the stabilizer **of the twisted module** that matters. A cyclic stabilizer acts projectively with one-dimensional simples. Positions within its list can depend on lift conventions, but the underlying eigenspaces do not. Within each twist module here, inequivalence even after restriction to $`A`$ also follows immediately from the distinct weight residues. Replacing $`m`$ by $`m+2`$ changes $`m^2/4`$ by $`m+1`$, a generator modulo one of the order-$`p`$ subgroup.

* At three the centralizer is $`D`$ and acts on each twist by the Cartan implementation. The normalizer exchanges $`g`$ and its inverse by reversing the Cartan line. Each twisted $`A`$ label over this rotation class therefore occurs in exactly two different twisted $`B`$ labels, each restricting to that simple once. One comes from each generator.
* At two the group centralizer is the Klein four. Either perpendicular half-turn reverses Cartan and interchanges the **disjoint** charge sets $`2\mathbb Z+1/2`$ and $`2\mathbb Z+3/2`$. The stabilizer is exactly $`D`$. Again each $`A`$ label has exactly two $`B`$ representatives with opposite charges, this time within the same twist sector.

There is no additional multiplicity from other conjugate cyclic subgroups. The restriction matrix uses the one chosen $`B`$. Each of the two representatives has exactly the original complementary series. Consequently its entire graded uncharged contribution occurs in $`V`$ once per representative comparison, so it contributes no formal current. The corresponding total in the formal $`B`$ series is twice the original. This uses no assumption on a permutation of lift eigenvalue indices under reversal.

All twisted weight-two states are off $`e,\omega`$. Since $`m\ne0`$, an oscillator excitation would violate $`h\le1`$, and the only permitted magnitudes are $`1/3,2/3,4/3,5/3`$ or $`1/2,3/2`$, respectively. Conversely the weights $`m^2/4`$ in these lists cannot come from another rotation order or from ordinary modules, by the reduced fractional denominator and the same oscillator bound. Thus dividing the **total of both signs** at each magnitude by two recovers the full original multiplicity at that weight.

## Modular arithmetic check

Use the contracted lattice theta series divided by eta, with the complementary series as in the boundary note. Its modular Gaussian is cancelled by $`\exp(-E_2 w^2/12)`$ for $`w=2\pi i z`$. Indeed the anomalous factor at inversion is $`\exp(w^2/(2\pi i\tau))`$. The centered coefficients are holomorphic on the upper half-plane. At $`w=0`$ the simple vacuum pole and modular invariance give the grade-two dimension 196884. The formal grade-one charges have $`24+5T`$ zeros and $`T`$ total units, with $`T=t_3`$ or $`t`$ at three or two respectively. At two the two defining lift eigenvalues are $`\pm i`$, and every spin line matches exactly one of them.

I independently eliminated the equations, using the following derivative normalization. Let


```math
H_0(x)=1,\quad H_1(x)=x,\quad
 H_{n+1}(x)=xH_n(x)-nH_{n-1}(x)/6.
```


For $`n=2,4,6,8,10,14`$ the weight $`2-n`$ auxiliary modular forms with numerator $`E_4^3,E_4E_6,E_4^2,E_6,E_4,1`$ respectively over $`\Delta`$ have expansions $`q^{-1}+P+Qq+\cdots`$, with


```math
(P,Q)=(744,196884),(-240,-141444),(504,73764),
       (-480,-28404),(264,8244),(24,324).
```


Write $`s=n(n-1)`$, $`u=s(n-2)(n-3)`$, taking negative subscripts to give zero. Define


```math
J(x)=P H_n(x)+2s H_{n-2}(x),\qquad
 K=Q H_n(0)+(2P+6)s H_{n-2}(0)+2u H_{n-4}(0).
```


These use the $`q,q^2`$ corrections $`2w^2,6w^2+2w^4`$ multiplying the leading corrected exponential. With $`N_m`$ counting both signs at nonzero magnitude $`m`$, the weight-two residue equations are


```math
\sum_{m>0}N_m(H_n(m)-H_n(0))
 =-196884 H_n(0)-K-(24+5T)J(0)-T J(1).
```


At three the six rows have rank six. At two the first four already have rank four and the last two are consistent. The resulting totals agree with the proposed script.

| Rotation | $`N_1`$ | $`N_2`$ | Nonintegral totals in increasing magnitude |
|---|---:|---:|---|
| 3 | $`21516-64t_3`$ | $`66+10t_3`$ | $`75816,48114,6318,972`$ |
| 2 | $`32384-64t`$ | $`92+10t`$ | $`94208,4096`$ |

The original multiplicities are therefore **37908, 24057, 3159, 486** and **47104, 2048**, respectively.

## Matching the ordinary roots

Only integer charges of magnitude at most two can occur in the ordinary sectors by nonnegative complementary energy. At magnitude two an excited root at intrinsic degree two would need complementary degree zero. Only the $`B`$ vacuum has that term, and it contains neither root charge. Thus count just the two roots paired with the complementary degree-one representation, which excludes the intrinsic rotation triple.

The ordinary current representation before taking $`D`$ invariants has dimension $`72+10t`$. The fixed ordinary dimension is $`24+5T`$. Passing from current representation to complement removes **two** nonfixed directions in either case. At three the two nontrivial characters match one root each. Hence


```math
66+10t_3=46+10t-5t_3,
```


which gives $`b=a+2`$ using the boundary expressions. At two the same nontrivial character matches both roots, giving $`2(46+5t)=92+10t`$ exactly. There is no general two-thirds shortcut for the nonfixed dimension. This calculation uses only formal multiplicities and the order-two and order-three sectors.
