# A gap around the symmetry orbit

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

[Independent review](Review-FirstOrbit.md)

*Private classical argument for independent review.*

Use a **positive real weight-two table**. No higher-grade positivity is needed. Assume no symmetry, special idempotent or subalgebra. The results below use only the first four [mixed trace identities](Local-algebra-next.md) until the separate recognition step for an actual VOA.

I cannot force the first symmetry. I obtain three consequences of a quantitative rigidity estimate.

* **Approximate signs suffice.** Split the primary space orthogonally into two arbitrary parts, marking a part of dimension 98304 negative. Add the squares of all ordered cubic entries with odd negative parity, in adapted orthonormal bases. If the sum is less than $`62868/131=479.908\ldots`$, there exists an exact sign with this negative dimension. On a candidate VOA this identifies Moonshine by lifting table symmetries (additional notebook) and sign recognition (additional notebook). The corrected splitting can differ from the trial one.
* **A polynomial cutoff for irreducibility.** All invariant matrices are spanned by two-ended multiplication diagrams with at most $`3\cdot10^{14}`$ vertices. This replaces the exponential general invariant bound (additional notebook) in the positive case. There is a single scalar test with a strict gap. The cutoff is still far beyond the eighteen vertices (additional notebook) currently controlled.
* **One polynomial separates the reference orbit.** The same construction with a known cubic in one slot detects its whole orbit among these positive solutions. It requires no transport of a point, frame or sign.

The number to compare with the sign tolerance is the full primary cubic's squared norm $`909468204+2/3`$. These are absolute errors, counting every ordered entry.

## The tetrahedron estimate

Set $`d=196883`$, $`A=13858/3`$, $`B=155/3`$, $`N=dA`$. For a real primary cubic $`f`$, write $`F_i`$ for its slices. Norms of tensors and matrices are Frobenius norms. The slices are traceless and pair to $`A I`$. On symmetric matrices


```math
K_f(Y)=\sum_i F_i Y F_i
```


has eigenvalue 899 on the slices. On the perpendicular complement of the slices and metric it has eigenvalues among $`155/3,-7/3`$. These are precisely the third and fourth trace consequences in [local rigidity](Local-algebra-next.md#remove-the-rotations).

Let $`T`$ be the complete contraction on a tetrahedron, one symmetric cubic at each vertex. It is symmetric in its four arguments by vertex permutations. Take **any two** positive solutions $`f,b`$ on the same Euclidean space. Put $`h=b-f`$, $`t=\|h\|`$ and write


```math
Q_{ij}=(H_i,H_j),\qquad D_{ij}=(H_i,F_j),\qquad Z=(D-D^t)/2.
```


Here $`H_i`$ are slices of $`h`$. Equality of the two slice Grams gives $`D=-Q/2+Z`$. Using $`b`$ instead of $`f`$ gives $`D+Q=Q/2+Z`$. Both matrices have squared norm $`\|Q\|^2/4+\|Z\|^2`$.

By the third trace, $`T(h,f,f,f)=899(h,f)`$ and likewise for $`b`$. Subtract, using the exact cubic difference in endpoint form,


```math
899t^2=\tfrac32\{T(h,h,f,f)+T(h,h,b,b)\}-\tfrac12T(h,h,h,h).
```


Now $`T(h,h,f,f)=\sum_i(H_i,K_f(H_i))`$. Its upper bound is


```math
Bt^2+\frac{899-B}{A}\left(\|Q\|^2/4+\|Z\|^2\right)
```


by projection onto the slices. The same bound works at the other endpoint.

For the final term form $`U_{ijkl}=\sum_r h_{ijr}h_{klr}`$. Its squared norm is $`\|Q\|^2`$. Its pairing with either other grouping is the tetrahedron of $`h`$. The squared norm of the sum of the three groupings is nonnegative, hence


```math
T(h,h,h,h)\ge-\|Q\|^2/2.
```


Combining these facts gives the useful inequality


```math
\boxed{744t^2\le\frac{131}{338}\|Q\|^2+\frac{93}{169}\|Z\|^2.}        \tag{1}
```


In particular $`Q\succeq0`$ and $`\mathrm{tr}\,Q=t^2`$ give $`\|Q\|^2\le t^4`$. Whenever $`Z=0`$, either $`b=f`$ or


```math
t^2\ge R^2=251472/131.
```

Vary $`b`$ orthogonally with $`f`$ fixed. The derivative of $`(b,f)`$ along a skew matrix $`L`$ is three times the contraction with the skew part of the cross Gram, up to the transpose convention. Thus $`Z=0`$ at any stationary alignment. In particular **different positive orbits have distance at least $`R>43`$**. This is a global estimate from four traces alone.

## The sign test

Take $`b=gf`$ with $`g`$ an orthogonal involution and write $`B_i`$ for the slices of $`b`$. Then $`g`$ transposes the matrix $`((B_i,F_j))`$ by conjugation, since it interchanges the two tensors. Thus $`gZg^{-1}=-Z`$. All such anti-invariant skew directions are tangent to conjugating the involution, in left coordinates. Indeed $`L-gLg^{-1}=2L`$ on them. At minimum distance on the compact conjugacy class of $`g`$ the derivative must therefore vanish in the $`Z`$ direction itself. Apply (1). The squared distance is four times the ordered odd sum, which proves the sign test.

There is a useful extra obstruction. At any stationary nonzero error one must have $`\mathrm{tr}(Q^2)/\mathrm{tr}(Q)\ge R^2`$. In particular some **unit slice** differs by at least $`R`$ in Frobenius norm. The total-error test avoids any need to locate a stationary point first.

## Correcting an arbitrary approximate symmetry

On the full orthogonal group let $`b=gf`$ and give the group the Frobenius path metric. Wherever $`0<t<R`$,


```math
\|\nabla t\|=3\|Z\|/t
 \ \ge\ 78\sqrt2\sqrt{1-t^2/R^2}.
```


The constant is $`3\sqrt{744\cdot169/93}`$. Follow normalized negative gradient until reaching zero distance. On each compact intervening level band the field is smooth and the speed of decrease is bounded below. Integrating the displayed estimate gives finite total length, so there is a limit in the stabilizer. In particular every such $`g`$ is within path length


```math
\frac{R}{78\sqrt2}\arcsin(t/R)<0.625
```


of an actual symmetry. The flow also works for an involution within its class by tangency, or one may use the separate minimization above.

Let $`H`$ be the orthogonal stabilizer. If $`Y`$ is a unit matrix fixed by $`H`$ acting by conjugation, every $`g`$ with $`t\le43`$ satisfies


```math
(Y,gYg^t)>0.60 .
```


Indeed $`\|[L,Y]\|\le 2\|L\|_{\mathrm{op}}\le\sqrt2\|L\|`$ for skew $`L`$ by paired singular values. The displacement is less than $`0.625\sqrt2`$ along the correcting path. Use the squared distance between the two unit matrices. For $`t=0`$ the pairing is one.

## A polynomial concentrated near the stabilizer

Write $`a=43`$, $`m=150000000000000`$ and $`T_m`$ for the ordinary Chebyshev polynomial. Define


```math
W(s)=T_m\!\left(\frac{4N+a^2-2s}{4N-a^2}\right)^2,\qquad
 I(f,b)=\int_{O(d)}W(\|f-gb\|^2)\,dg
```


with Haar probability. The argument $`s`$ always lies in $`[0,4N]`$. At $`s\ge a^2`$ the weight is at most one. At $`s\le a^2/4`$ it is at least $`\exp(2m\cdot0.00123)/4`$, since


```math
1+\frac{3a^2}{2(4N-a^2)}>\cosh(0.00123).
```

For $`b=f`$ the latter region contains the Frobenius ball $`\|g-I\|\le r=a/(6\sqrt A)`$. Indeed telescoping the three tensor slots gives $`\|gf-f\|\le3\sqrt A\|g-I\|`$ by the slice Gram. This ball has probability at least $`(1+2\sqrt d/r)^{-d^2}`$. A maximal $`r`$-separated set covers by translates and its ambient radius-$`r/2`$ balls pack inside radius $`\sqrt d+r/2`$. For a simple numerical check $`d^2\log(1+2\sqrt d/r)<3.51\cdot10^{11}`$ whereas $`2m\cdot0.00123=3.69\cdot10^{11}`$. Thus $`I(f,f)>1000`$, with very large slack. The normalized mass with $`s>a^2`$ is below $`1/1000`$.

Two consequences follow immediately.

1. For different orbits $`I(f,b)\le1`$ by their distance gap. For identical orbits $`I(f,b)=I(f,f)>1000`$. For fixed reference $`b`$, use $`s=2N-2(f,gb)`$ on this locus to see a separating invariant polynomial of degree at most $`2m`$ in $`f`$.
2. Form the matrix operator


```math
\mathcal R(Y)=\frac1{I(f,f)}\int gYg^t W(2N-2(f,gf))\,dg .
```


Its image lies in $`H`$-fixed matrices by left invariance. It kills their orthogonal complement by right invariance. On each unit fixed matrix its quadratic form is greater than $`0.59`$ by the path estimate and the tail bound. Thus its image is **exactly** the full fixed matrix space. The same holds separately for symmetric and skew matrices.

In particular the single number


```math
\frac1{I(f,f)}\int\left(
 \frac{(\mathrm{tr}\,g)^2+\mathrm{tr}(g^2)}2-1\right)
                  W(2N-2(f,gf))\,dg
```


is zero in the irreducible case and greater than $`0.59`$ in the reducible case. It is the trace on traceless symmetric matrices. Real irreducibility is equivalent to absence of a nonzero fixed matrix there, by taking orthogonal projectors or eigenspaces. Odd dimension makes real irreducibility imply absolute irreducibility.

## Why this bounds the actual diagrams

Expand $`W`$ in powers of the overlap. At power $`k`$, integrating the matrix entries uses Haar projection on $`P^{\otimes(3k+2)}`$. By the orthogonal first fundamental theorem this projection has its image spanned by metric pairings. The output indices are contracted with **only $`k`$ copies** of the fixed cubic, leaving two ends open. Thus every matrix in the image is spanned by two-ended diagrams of at most $`2m`$ vertices, including disconnected diagrams. Symmetrizing gives the asserted cutoff. No independence of pairings is required. For vectors the same argument with one end and the simpler displacement bound $`\|Lv\|\le\|L\|`$ spans all fixed vectors too.

There is even an equivalent **single ordinary moment** for irreducibility. Write $`\chi(g)`$ for the traceless symmetric character in the last display. Test


```math
\int\chi(g)(f,gf)^{2m}\,dg=0.             \tag{2}
```


Each term in the character trace is a squared norm of Haar projection of $`Y_j\otimes f^{\otimes 2m}`$ for an orthonormal basis of traceless symmetric matrices $`Y_j`$. Hence equality is equivalent to vanishing of every traceless symmetric two-ended diagram at exactly $`2m`$ vertices by the same pairing theorem. Lower even degrees can be padded to this degree by pairs of completely contracted cubics, each worth $`N`$. Odd degrees give no pairings. This proves equivalence by the cutoff. The trace integral with $`W`$ has the advantage of a numerical gap.

For actual candidates the separate irreducibility argument (additional notebook) identifies Moonshine once (2) is proved. The complex stabilizer causes no ambiguity here. It is finite by the skew tangent calculation in [local rigidity](Local-algebra-next.md). In real positive coordinates it is stable under entrywise conjugation, so $`g^*g`$ is a positive Hermitian element of finite order and must be the identity. Every complex orthogonal stabilizer element is therefore real.

## What is still missing and two controls

1. The required orbit for averaging here is always present, namely the entire orthogonal orbit of the multiplication tensor. The gap makes the kernel concentrate near its exact self-identifications. But this works just as well when the identity is the only symmetry. I cannot prove that the traceless integral vanishes, or even that enough mass occurs near a nonidentity transformation. Taking only low powers in (2) gives zeros already accounted for by short diagrams. Finite generation alone gives no descent from the new cutoff to those low powers.
2. As a control on moment extrapolation, split $`d`$ as one three-space and many planes. On the three-space use the cubic $`6xyz`$ and on each plane use $`x^3-3xy^2`$. Scale the whole orthogonal sum by $`\sqrt{A/2}`$. All slices are traceless with Gram $`AI`$. Thus the moment (2) with exponent two vanishes, since every two-vertex symmetric diagram is scalar. But the exponent-four moment is strictly positive. The four-vertex matrix $`((F_i,K_f(F_j)))`$ is zero on the planes and $`A^2 I/2`$ on the three-space, directly from the two traceless plane reflections and the three off-diagonal swaps, respectively. This control fails the third trace.
3. Small odd leakage by itself has no such effect on general positive tensors. Start with the known Moonshine cubic and perturb in a small traceless direction normal to its compact orthogonal orbit, also perpendicular to the cubic. Choose that direction to break every old sign of the tested rank. This is possible since each such sign negates already the harmonic cubics supported on its negative space, of dimension greater than $`\dim O(d)+1`$. The finite union of the fixed proper subspaces cannot exhaust the normal choices. For a sufficiently small perturbation the old cubic is its unique nearest orbit point by the tubular neighborhood theorem. Thus any symmetry of the perturbed cubic fixes the old one, excluding every sign of this rank. Rescale to the old norm without changing the stabilizer. The odd sum for an old splitting is arbitrarily small. This control preserves tracelessness and the total norm and deliberately drops the full trace requirements.

The gap proof uses positivity twice, in bounding the tetrahedron and in bounding the slice Gram by its trace. It does not transfer to arbitrary complex tables. Nor do the estimates turn formal low-degree point averages into measures supported on genuine special stresses.

The remaining existence problem is genuine. A single subspace with the small leakage above would suffice, without any stipulated group, axis or charge-one piece. I see no reason yet that minimizing over the Grassmannian gives a value below the gap.
