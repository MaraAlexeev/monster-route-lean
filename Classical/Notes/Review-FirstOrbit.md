# Review of the tetrahedron and orthogonal average

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Pass.** I checked the global estimate, the correction within a sign class, the Haar concentration and the diagram cutoff. I found no unsupported step in those deductions.

## The distance estimate

Label the common edge of the two difference vertices by $`i`$. Contracting their other four ports cyclically through the two reference vertices gives exactly $`\sum_i(H_i,K_f(H_i))`$. The endpoint identity follows by expanding $`b=f+h`$. In order of increasing powers of $`h`$, both expressions have coefficients $`3,3,1`$ on the tetrahedra with two, three and four differences. No fifth trace is needed. Tracelessness removes the metric eigenspace of $`K`$, which would otherwise spoil the upper bound. Orthogonal projection onto the slices costs the factor $`1/A`$.

The three groupings of the two copies of $`h`$ have the same squared norm $`\|Q\|^2`$, and every distinct pairing gives the same complete graph. Squaring their sum yields precisely the lower bound $`-\|Q\|^2/2`$. With both endpoint projections included the coefficient of $`\|Z\|^2`$ is $`3(899-B)/A=93/169`$. The coefficient of $`\|Q\|^2`$ is $`(1+93/169)/4=131/338`$. This verifies the sign and the constants in (1).

In left tangent coordinates the derivative of the overlap is, up to sign, $`3(L,Z)`$. For an involution, conjugation transports the cross slice Gram to its transpose. The skew part is therefore anti-invariant, exactly the tangent space available for minimizing within its conjugacy class. Thus one really obtains the prescribed negative dimension. The test makes no claim that the input splitting itself preserves multiplication.

For arbitrary approximate symmetries the Frobenius gradient norm of the distance is $`3\|Z\|/t`$. Its lower bound integrates to a total correcting length at most $`R\pi/(156\sqrt2)=0.6239064\ldots`$. Smoothness away from zero, compactness of intermediate bands, and completeness give convergence to a stabilizer point. The stated conjugation displacement and inner-product bounds follow. This argument never needs uniqueness of the nearest symmetry.

## Haar weighting and the exponent

I recomputed $`N=909468204+2/3`$ and $`r=0.1054453794\ldots`$. The Chebyshev argument at $`a^2/4`$ exceeds $`1.0000007623`$, while $`\cosh(0.00123)<1.0000007565`$. The negative logarithm paid in the covering estimate is below $`350340000000`$. The maximal separated set uses the ambient chord metric, and left translation preserves that metric and Haar probability even on the disconnected orthogonal group. The resulting mass and tail estimates have ample room.

Left and right stabilizer invariance respectively force the image into fixed matrices and factor the map through their orthogonal projection. The quadratic form lower bound on that finite-dimensional space gives injectivity there, hence surjectivity onto it. Taking the trace on traceless symmetric matrices consequently has exactly the asserted dichotomy. A traceless symmetric fixed matrix detects reducibility over the reals by its eigenspaces, and the odd dimension suffices for passage to complex irreducibility.

At overlap power $`k`$ the Haar projection has $`3k+2`$ tensor positions in each of input and output. Expand the **output** in metric pairings before contracting its $`3k`$ positions against $`k`$ copies of the fixed tensor. Input contractions only supply scalar coefficients. Thus $`k`$, rather than twice that many vertices, is indeed the required cutoff at this power. In the single ordinary moment test each character summand integrates the squared norm of an orthogonal projection. Vanishing annihilates every pairing against the corresponding traceless test tensor, including if the metric pairings are linearly dependent. Padding by the nonzero closed two-vertex norm works in every even degree.

Both controls survive checking. In the three-dimensional block $`K_f(F_j)=(A/2)F_j`$, while on the planes it vanishes. In the perturbation example the nearest orbit point is unique for a sufficiently small normal displacement, so every surviving symmetry fixes that old tensor. The final scalar normalization preserves the stabilizer.

**First gap.** Concentration near the stabilizer is possible even when it is trivial. Neither the distance gap nor the finite spanning cutoff forces one small-leakage splitting or vanishing of the high ordinary moment. The separate recognition theorem enters only after such a witness.
