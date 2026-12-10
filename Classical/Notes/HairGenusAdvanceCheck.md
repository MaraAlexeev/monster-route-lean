# Independent check of the finite genus comparison

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Conditional pass.** I found no gap in the $`10^{96}`$ cutoff in [the proposed argument](HairGenusAdvance.md). It assumes equality with Moonshine of all graded dimensions and the indicated paired coefficient functions through the cutoff. The single-channel alternative needs the **full formal series** in the sense of [Carpi–Codogni, Definition 3.2](https://arxiv.org/pdf/2605.26972v1#page=17). A single top coefficient at one configuration would not supply those data. The first missing implication toward unrestricted uniqueness remains how to force the comparison equalities.

## Direction and degree

In the Gaussian step conjugate only the scalar coefficients of the chosen expression. At the rival the first factor is identically zero. At the real reference full support detects every nonzero polynomial. Wick integration pairs marker ports of the same column, with no added cubic vertices. This proves exactly the implication from rival to reference. The paired tree argument in [the earlier comparison](HairFiniteGenus.md) covers loops and parallel edges too.

To reverse it, choose the invariant basis degree by degree, with the constant recipe in degree zero. The Vandermonde test works already with $`v(X)=\mathrm{tr}(X)`$, since the linear forms $`\mathrm{tr}(hX)`$ are pairwise distinct. In a putative dependence one cancels a common power **inside the rival polynomial ring**, then applies the forward implication to the remaining expression, which is still a recipe. No division occurs on the reference side. Using $`m<10^{54}`$, the dimension-ratio exponent is below $`0.01551`$ and the cost below $`2.001\cdot10^{95}`$. The latter is paid before Wick doubling, hence fits the genus budget.

## Reference estimate

I checked [the orbit estimate](FirstOrbit.md) back through the four [Moonshine traces](https://arxiv.org/pdf/math/0007169#page=16). The slice bound uses traceless differences, excluding the large metric eigenvalue. The three pairings of two differences give the tetrahedral lower bound by squaring their sum. The resulting path bound divided by $`t`$ is below $`0.00907`$ for $`0<t\le1`$. Chord distance is at most path length. Thus even on the $`k`$th tensor power the displacement on fixed unit vectors is below $`1/40`$ in the inner region $`t\le1/k`$.

At $`k=10^{76}`$ the packing loss is below $`7.28\cdot10^{12}`$ in the logarithm, and smaller $`k`$ cost less. The Chebyshev gain easily dominates. Left invariance and positivity on the fixed space suffice for surjectivity. Expanding the Haar projection in output pairings is legitimate in arbitrary tensor degree, regardless of linear dependence. Each term with $`p`$ primary cubics and $`j`$ primary external slots needs only $`(3p+j)/2`$ primary metric links. Charging two full cubics per link and one per remaining external unit gives at most $`4p+k`$ full cubics, even better than the stated allowance.

## Interpolation over the complex numbers

The group bounds follow already for a subgroup from [Höhn–Seysen, Theorems 5.1 and 5.7](https://arxiv.org/pdf/2508.01037) and [Breuer–Magaard–Wilson, Proposition 1](https://arxiv.org/pdf/2412.12182#page=10). Extend the transported functional linearly over marker coefficients while acting only on the dummy polynomial variables. Each coefficient of the cleared kernel uses just the Gram matrix. Each numerical entry of $`P`$ on the dummy side is a fixed scalar. Neither introduces a free reference direction into Wick integration. The stated conservative maximum marker degree is $`157508009`$.

At the reference, $`T`$ is the average of rank-one maps given by orbit evaluation times the corresponding kernel column. This yields trace $`c`$ and the product factor $`c/m`$. At the rival, after setting $`X=I`$, products with $`p=1`$ preserve the nonzero idempotent image. Commuting coordinate operators there admit a common eigenvector. Products through degree three then evaluate both required equations on its eigenvalues. Nilpotents and complex isotropic vectors are harmless. Orthogonality gives an actual invertible map, and [Dong–Griess–Lam, Theorem 2](https://arxiv.org/pdf/math/0506321#page=2) applies under the stated hypotheses.

## Optional smaller bound

The same proof gives **$`G=10^{92}`$**. Keep $`e,s`$ unchanged. Set $`D=2\cdot10^{17}k`$, $`B=1.61\cdot10^{18}`$ and $`L=3\cdot10^{73}`$. The link count above gives $`4(2D)+k<Bk`$. At $`t\le1/(2k)`$ the Chebyshev argument exceeds $`1+3.75\cdot10^{-10}/k^2`$ since $`N<10^9`$. This exceeds $`\cosh(1.9\cdot10^{-5}/k)`$ by the power series. The logarithmic gain is at least $`7.6\cdot10^{12}-\log 4`$, still greater than the uniform packing loss by more than $`10^{11}`$. The dimension-ratio exponent is below $`0.517<\log 2`$, and $`B(L+2me)<4.84\cdot10^{91}<G-1`$. All interpolation costs remain inside the revised budgets.
