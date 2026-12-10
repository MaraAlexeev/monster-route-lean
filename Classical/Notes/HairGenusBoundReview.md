# Independent review of the finite genus bound

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

For the subsequent, much smaller proposed bound see [the polynomial argument](HairGenusAdvance.md).

I reviewed the draft with $`D=415`$. The elementary cutoff $`1+3^{n^2}`$ passes independently. The sharper bound and the assertion about one full channel also pass, with one arithmetic correction in the last moment argument. Here $`n=196884`$. There is a further reduction to

```math
D=142,\qquad N=1+424\cdot426^n<10^{517692}.
```

The last section supplies the proof. It replaces the moment argument entirely. Without the six-coordinate interpolation, the same modification gives $`D=172`$.

This is a genus bound. The self-dual statement still uses the entire graded dimension sequence, recoverable from one full channel. For a holomorphic competitor the usual charge-24 character formula also gives the dimensions once weight one vanishes. None of this shows that weight one alone forces the needed higher genus equalities. The claim answers the special Moonshine comparison following [Carpi–Codogni, Question 9.4](https://arxiv.org/pdf/2605.26972v1#page=49). The uniform problem for arbitrary pairs is separate.

## The elementary cutoff

The cleanest route to existence is to give the many-vector argument first. It uses no Leech product calculation.

1. Genus one gives the dimensions. For a purely formal justification one can recover the quasi-primary multiplicities by subtracting the differentiated lower towers as in [the word argument](HairComplexCheck.md). This avoids interpreting convergence in [Remark 3.3](https://arxiv.org/pdf/2605.26972v1#page=18) for unrestricted self-dual VOAs.
2. Each connected cubic contraction on $`m>0`$ vertices costs precisely $`1+m/2`$ paired leaves in the spanning-tree construction, counting one pair as a handle. Cutting all chords includes cutting loops. Root the tree at an exterior leaf and repeatedly fuse sibling leaves. In the rational amplitude the coefficient of $`(z-w)^{-2}`$ at fixed $`w`$ inserts exactly the first product. Descendants from moving a midpoint cannot enter because $`w`$ stays fixed. At the last pair the fourth-order coefficient is the normalized form with positive sign. [Definitions 3.1–3.2 and Theorem 3.5](https://arxiv.org/pdf/2605.26972v1#page=17) supply the paired sums and rational permutations. All label sums at this step are finite. Disconnected diagrams require only products of the connected answers.
3. Let $`P,Q`$ denote the reference and competing cubics in bilinear orthonormal coordinates. Use a real orthonormal form for $`P`$. A direct reference is [Dong–Lin, Theorem 4.15](https://arxiv.org/pdf/1308.2361#page=27). The fixed real space of the unitary conjugation has positive normalized invariant form and real products. [Höhn–Seysen, Theorem 2.7](https://arxiv.org/pdf/2508.01037#page=9) gives Griess finiteness. The orthogonal stabilizer preserves the recovered product, so is finite. Real finiteness alone would suffice, since a nonzero complex infinitesimal stabilizer would have a nonzero real part after multiplication by a scalar, giving a real one-parameter subgroup.
4. On an arbitrary matrix of $`n`$ columns record their Gram matrix and their cubic entries. For either cubic this is a degree-at-most-three polynomial map in $`n^2`$ variables. Suppose the reference record at the identity lies in the competing image closure. Complex constructibility gives a convergent sequence of records. For the column matrices $`X_j`$ one has $`X_j^tX_j\to I`$, so $`X_j(X_j^tX_j)^{-1/2}`$ are orthogonal and their cubic records still tend to the reference. No bound on $`X_j`$ is needed. A boundary orbit has smaller dimension, whereas the reference orbit already has the full group dimension. This works for the disconnected orthogonal group by taking its finitely many identity-component orbits.
5. Otherwise a polynomial $`R`$ of degree at most $`3^{n^2}`$ vanishes on the competing image and misses the reference record. The degree argument in the draft works. For image dimension $`r`$, the general section misses the bad locus of missing image points, jumping fiber dimension and points at infinity. Further general domain cuts meet a top-dimensional affine component in each of the finitely many selected fibers and leave isolated solutions. Affine Bézout bounds the count by $`3^r`$. To obtain the separating equation, in projective ambient dimension $`M`$ the join with the excluded point has dimension at most $`r+1`$, so a general center of dimension $`M-r-2`$ misses it. The finite projection has hypersurface image of no larger degree and still excludes the point. Codimension one needs no projection.
6. Average $`R`$ times its coefficient conjugate, both evaluated on the **same** record, over independent standard real Gaussian columns. The answer vanishes for the competitor and is positive at the reference. Wick expansion pairs slots separately within each column label. It gives complete contractions of at most $`2\cdot3^{n^2}`$ cubic vertices, plus dimension factors. Coefficients may depend on the competing cubic but are fixed for this comparison. This avoids every positivity assumption on that cubic.
7. The resulting isometry identifies the first product. [Dong–Griess–Lam, Theorem 2](https://arxiv.org/pdf/math/0506321#page=2) requires simplicity, charge 24, vanishing weight one, the Griess first product and the upper bound by Moonshine dimensions in every degree from three onward. All hold. In particular the assumptions of their Theorem 1 are unnecessary. For simplicity, a proper ideal is graded by $`L_0`$, misses the vacuum and hence pairs trivially with the whole space by invariant adjunction. The form is nondegenerate by self-duality.

This proves the advertised fallback. For one vector and words of length at most $`D`$, replace the domain dimension by $`n`$, the record degree by $`3D`$ and its cubic-tensor degree by $`3D-2`$. Each word of length $`l`$ uses $`l-1`$ products. A fixed initial change of basis reduces the limiting nonsingular Gram matrix to the identity in step 4. All other steps carry over unchanged.

## The separating channel

The bridge placement in [Definition 3.2](https://arxiv.org/pdf/2605.26972v1#page=17) is exactly as required. On the left take the constant coefficient at the innermost insertion. On the right take the indicated coefficient at the outermost insertion. These are expansions about zero and infinity respectively in the prescribed field order. A zero bridge degree and zero on all but one handle give genus one. Weight one then vanishes.

For bridge degree $`k`$, adjunction on the right acts on a weight-$`k`$ vector by

```math
(-1)^k z^{-2k}\exp(L_{-1}/z)\exp(z L_1).
```

The order follows by applying $`(-z^{-2})^{L_0}`$ first. Extracting $`z^{-2k}`$ keeps equal powers of the two generators. Each resulting endomorphism is self-transpose. On the tower based at $`a>0`$, put $`d=k-a`$. Its sum after removing the sign has eigenvalue

```math
\sum_{r=0}^d {d\choose r}{2a+d-1\choose r}
={2k-1\choose d}>0.
```

The tower induction uses only $`L_1=L_{-1}^t`$, $`L_1 V_1=0`$ and the nonzero lowering constants on positive towers. Thus universal interpolation in $`L_{-1}L_1`$ works, including when some towers are absent. For degree zero use the identity. Inserting successive operators on the left means applying the negative Ward operators to the shorter word, with the outer differentiation acting also on coefficients formed at the inner step. Quasi-primary weight two is sufficient. An empty left product sees only the vacuum. Summing over $`k`$ is legitimate on each fixed exterior mode tuple. The right state of such a tuple has one weight. This proves the required ordinary tests from any one *full* top channel, without using [Corollary 8.2](https://arxiv.org/pdf/2605.26972v1#page=47) outside its holomorphic scope.

## Checks on the original one-vector proof

* The Jordan normalization is consistent with unit $`\omega/2`$. On the twisted half-oscillator the two terms in [Abe–Dong–Li, (4.8)](https://arxiv.org/pdf/math/0310425#page=21) contribute $`I-2\alpha\alpha^t`$ after extracting the integral mode. The group action is as in [Nguyen, (5.6.2)](https://arxiv.org/pdf/1903.04665#page=14). Inversion gives the same integral coefficient on the other exponential in the invariant combination. The exceptional eigenvalue is $`-7`$. The two opposite exponentials in the ordinary square contribute the nonzero rank-one term.
* The derivative of the degree-four associator difference is the displayed cubic in the diagonal entries. On an indicator it equals $`-p_i(1-p_i)(1-2p_i)`$. The generic completion of the basis supplies a nonzero such value for every line. The $`2v+u`$ direction has norm squared 24. The value 81 is isolated and the spin values 3 and 27 miss the entire lattice spectrum. The interpolations and the two successive limits are legitimate. For clarity, choose the scalar parameters in reverse order after taking limits of a **finite** list of word combinations whose determinant at the limiting frame is nonzero.
* In the six-coordinate argument the subtraction removes the same-index products $`d_i e_i`$ and $`d_j e_j`$ even when $`i=j`$. The identity multiplier costs zero because it acts directly on a vector. It need not be obtained as a free state. In the squarefree reduction, every repeated index lowers the number of odd exponents by at least two, including after restoring the even powers. For $`k=2,4,6`$ the position-one costs before restoring even powers are $`50,117,177`$. They fit the budget. Subtraction of spin components is legal because all Jordan products keep that component in $`H\otimes t`$, already accessible. The original $`415`$ accounting checks.
* **Correction.** Expanding the moment average gives
  

```math
96s-\frac{820}{13}s^2+15s^3-\frac{20}{13}s^4+\frac{3}{52}s^5
  =\frac{s(s-4)(s-6)(s-8)(3s-26)}{52}.
```


  The extra root is $`26/3`$. Integrality excludes it. The smaller averages $`184/91`$ and $`368/39`$ are correct. Thus the two-minimum argument survives, as does the exponent $`609393`$.

## A shorter proof using one action on the twisted ground space

### Choose the ground vector

Choose a Leech isometry $`J`$ with $`J^2=-I`$. For an explicit choice use [Wilson, *Sporadic groups*, the quadratic residue code and the Leech lattice](https://webspace.maths.qmul.ac.uk/r.a.wilson/FSG/notes5.pdf#page=8). In the projective-line coordinates over $`\mathbf F_{23}`$ the set of squares including zero is a Golay dodecad. The code permutation $`x\mapsto-1/x`$ interchanges it with its complement, including $`0\leftrightarrow\infty`$. Compose with the sign change of this dodecad. Both maps preserve the lattice and the composite squares to global negation.

Write $`M=(1+J)\Lambda`$. The map doubles inner products, hence $`M`$ has minimum squared length eight and index $`2^{12}`$. It contains $`2\Lambda`$ by $`(1+J)(1-J)=2I`$. Thus $`K=M/2\Lambda`$ is Lagrangian for the nondegenerate mod-two pairing. The zero coset of $`M`$ has no minima. Two distinct minimum lines in one coset have representatives $`\alpha,\beta`$ with both $`\alpha+\beta`$ and $`\alpha-\beta`$ nonzero in $`M`$. Their squared lengths sum to 16 so both equal eight. The lines are orthogonal. Each nonzero coset therefore contains at most 24 lines. Since $`4095\cdot24=98280`$, each contains exactly an orthogonal frame.

Choose $`t`$ to be a common eigenvector of the abelian preimage of $`K`$ in the extraspecial group acting on $`T`$. Its central involution acts as $`-1`$. The commutator pairing changes the character of $`e_\alpha t`$ by $`k\mapsto(-1)^{(k,\alpha)}`$. Distinct cosets give distinct characters since $`K=K^\perp`$. Counting dimensions, these 4096 character spaces are lines and exhaust $`T`$. Vectors from the same coset span the same line.

Suppose a mixture of lattice states with $`h\otimes t`$ is available at cost $`c`$, every lattice line and the Jordan space at cost $`l`$, and $`H\otimes t`$ is already available. Require $`h`$ nonorthogonal to every minimum. Multiply each lattice line by the mixture and subtract its untwisted output, already available at cost $`l`$. Within a nonzero coset take the orthonormal frame $`\alpha_i/2`$ and write $`h_i`$ for the coordinates of $`h`$. Up to nonzero column factors the spin outputs in this block have coordinate matrix

```math
\operatorname{diag}(h_i)(\mathbf 1\mathbf 1^t-8I).
```

Here $`\mathbf 1`$ is the all-ones column. The second matrix has eigenvalues 16 and $`-8`$, so all 24 directions occur. The whole algebra is available at cost at most $`l+c`$ provided the initial $`H\otimes t`$ fits. With the original mixture and costs this already gives $`D=194`$.

### Make the rank-one matrix cheaper

Use one more scalar limit after the two in the draft. At fixed $`\delta\ne0`$ prescribe the derivative mixture $`X_v+\delta Y`$ where $`X_v`$ now denotes a fixed nonzero vector on that line. In the last limit obtain $`X_v`$ at cost four. Squaring produces $`vv^t`$ at cost eight. At the same time obtain

```math
Z=(96L_{E_1}-81)(X_v+\delta Y)/\delta
```

at cost five. This new mixture has nonzero entries on all other lattice lines. Its spin part is still $`h\otimes t`$ with arbitrary generic $`h`$, because the two spin eigenvalues avoid 81. Choose $`h`$ with every coordinate nonzero and nonorthogonal to every minimum. Killing the seven remaining possible lattice values costs seven more and preserves every spin coordinate. Diagonal actions then give $`H\otimes t`$ at cost $`5+7+23=35`$. Although $`Z`$ lacks an $`X_v`$ entry, the separate $`X_v`$ state is available for the one-action argument.

The entire Jordan space now costs at most $`8+46=54`$. Applied to $`Z`$, three Jordan multipliers isolate any other lattice line after subtracting the spin part. This gives $`l=167`$, $`c=5`$, hence **$`D=172`$** without the six-coordinate trick.

For the sharper version the proof with squarefree monomials is unchanged except that the cost 26 for $`vv^t`$ drops to eight for every pair. The table includes the cost of restoring even powers.

| Number of odd indices | Without position one | With position one |
|---|---:|---:|
| 0 | 69 | — |
| 2 | 98 | 78 |
| 4 | 119 | 104 |
| 6 | 132 | 123 |

These are upper bounds. Thus every lattice line is available at $`l=5+132=137`$. The remaining spin blocks cost $`137+5=142`$. All three limits use one common marker, by the same finite determinant argument. Taking $`b=426`$ in the degree estimate gives the bound at the start.

This is a private mathematical review. I checked the cited hypotheses, algebra, costs and exact moment arithmetic. I did not independently reprove the cited classification theorem, search for priority, or run Lean.
