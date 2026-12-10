# Independent review of the cancellation scan

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Private.** The identification in [HairScan](HairScan.md) passes, using the elementary cutoff. The finite test can be strengthened. For $`d=\dim S-1`$, **any $`d`$ distinct sufficiently small positive scan settings work**, simultaneously for all rivals. This still needs exact Moonshine shapes and exact zeros.

## The comparison has no normalization circle

The scan uses a labeled deformation chart at an elliptic normalization. The simple derivative lies along the elliptic modulus by vacuum factorization. Distinct positive rationally independent exponents give a first surviving term for every nonzero restricted Taylor germ. Absolute convergence justifies the limit even if the gaps between later exponents shrink. Thus infinitely many hits tending to zero force vanishing on a genuine open divisor patch. The [divisor proof](HairZeroReview.md) applies downstairs. No irreducibility on the cover is needed. Reducedness, normality and properness yield **proportionality** of global sections.

Now change charts. [Carpi–Codogni, Theorem 8.1(2), $`i=0`$](https://arxiv.org/pdf/2605.26972v1#page=47) provides a single trivialization for every holomorphic VOA at fixed genus and central charge on the ordinary rational sewing family. This is the essential input. An arbitrary isomorphism of local lines would allow a theory-dependent function. In the common frame the ordinary series are proportional on an open set, hence coefficientwise by Taylor uniqueness and continuation in the marked positions. Both all-vacuum coefficients are one by [Definition 3.2](https://arxiv.org/pdf/2605.26972v1#page=17), so the scalar is one. Setting unused handle variables to zero inserts only vacua and supplies all smaller ordinary series. This avoids comparing independent normalization choices across genera.

I checked the [fallback](HairFiniteGenus.md) used here. With $`n`$ markers, Gram and cubic data have degree at most three in $`n^2`$ variables and at most one in the cubic. The separating equation has degree at most $`3^{n^2}`$ by the projection argument. Gaussian pairing after multiplication by the coefficient conjugate costs at most $`2\cdot3^{n^2}`$ vertices. Reality is needed only on the reference side. Cutting the complement of a spanning tree costs at most $`1+3^{n^2}`$ handles per connected graph. The full-dimensional reference orbit excludes a strict boundary degeneration. [Dong–Griess–Lam, Theorem 2](https://arxiv.org/pdf/math/0506321#page=2) applies with the common graded dimensions. No shorter word bound is needed. This identifies a rival with the reference in the stated class. It does not classify arbitrary pairs or establish that every candidate must share the cancellations.

## Why arbitrary nearby settings work

Restrict representatives of a basis of $`S/\mathbb C F`$ to the scan in one holomorphic frame. The germ map is injective by the argument above. Eliminate successive leading coefficients in this finite-dimensional space, normalizing each pivot to one. The resulting functions $`h_j`$ have distinct increasing leading powers $`t^{a_j}`$. Each expansion has a power-saving remainder, also after any fixed number of Euler derivatives $`t\partial_t`$, by convergence on a slightly larger polydisk. For just one prescribed list, use $`t,t^2,\ldots,t^d`$. Strict rearrangement gives a unique lowest term in the evaluation determinant.

For arbitrary $`0<t_1<\cdots<t_d`$ near zero, the determinant has argument tending uniformly to zero, even for coalescing points. Prove this by induction on $`d`$, allowing arbitrary real leading exponents and the same derivative control with leading coefficients normalized to one. For one function the assertion is immediate. Factor $`h_1(t_i)`$ out of row $`i`$. The first column becomes constant. Subtract preceding rows, starting at the bottom, then expand on the first column. By multilinearity the residual determinant is the integral over $`\prod_{i<d}[t_i,t_{i+1}]`$ of the smaller evaluation determinant for

```math
(h_j/h_1)',\qquad 2\le j\le d .
```

These functions have distinct increasing leading exponents $`a_j-a_1-1`$ and positive leading coefficients $`a_j-a_1`$. Division and differentiation preserve the required estimates. After positive rescaling, induction places all interior integrands in an arbitrarily narrow sector around the positive real axis, uniformly as $`t_d\to0`$. Their integral is nonzero in the same sector. The factored terms have uniformly small arguments too. This proves the claim over complex coefficients without applying Rolle's theorem to complex functions. The common threshold depends on the reference, chart and section space. There is no numerical estimate here.

## Measurement scope

Assume reflected factorized sewing for these finite annuli and their perforations, with a nowhere-zero conversion to the compactified section at each smooth test point. Ensure this holds on the same chosen shapes for every theory being tested. A sufficient check of nonzero preparation, when vacuum capping is available, is to cap every added hole. This recovers a nonzero annulus vector up to nonzero factors. A theory-dependent neighborhood of convergence alone would only justify a tail comparison for each rival.

The chiral normalized half-turn expectation changes sign locally by the simple root and the common annulus orientation. The diagonal parity difference has a **double** zero. The mixed sign assertion concerns the local interval between roots with the other parameters fixed. The tests concern exact equalities of probabilities. One observation produces one parity outcome and no finite sample certifies equality. No resolution guarantee, bulk prediction of the target shapes or independent mixed-pair law follows.
