# How many stress differences can two theories share?

[Overview](../FirstGap.md) · [Exchange fields](LowPowers.md) · [Gram matrices](GramReduction.md) · [Genus 19](Genus19Proof.md)

**13 December 2026 · AI-generated classical proposal for human review**

The degree count in the [Gram calculation](GramReduction.md) first permits a discrepancy at twenty stress differences. The following argument rules that out. It also gives a way to use the existing unmarked comparisons.

## 1. A bound from one variable

Compare two systems in the setup of [the exchange calculation](LowPowers.md), with the same normalizations. Consider scalar vacuum functions with $2n$ exchange fields $G$ and $j$ stress differences $A$. Charge forces $j$ even. Among discrepancies choose the least $j$, then the least $n$. There is none at $n=0$ by the ordinary stress relations.

Clear the mixed square roots in the difference and divide by the Vandermonde in the $2n$ exchange positions. The result $R$ is a nonzero polynomial symmetric in these positions, by [the same collision proof](LowPowers.md#2-a-degree-bound-with-arbitrarily-many-insertions). All pure principal parts cancel by minimality. Diagonal stress insertions are free by the Ward identity.

For one exchange position $z$, the original vacuum function is $O(z^{-3})$ by moving the weight-$3/2$ primary to infinity. The mixed factors contribute $j/2$ powers and the Vandermonde costs $2n-1$. At a stress position $x$ the decay is $O(x^{-4})$ since the central terms cancel in the difference of the two stress fields. Consequently

$$
\deg_z R\le j/2-2n-2,\qquad \deg_x R\le n-4.
$$

In particular $n\ge4$ and $j\ge4n+4$. This per-variable test is stronger than total degree alone.

## 2. No first discrepancy through twenty-three

For $j\le23$ only $n=4$, $j=20$ or $22$ survive. In either case $R$ has degree at most one in each of eight exchange positions. We claim its restriction to four coincident pairs is zero.

Use four disjoint pairs with distinct midpoints, away from all stress insertions. The difference of the original functions is $R$ times the Vandermonde divided by the mixed factors. It therefore vanishes to at least first order in each pair separation. The coefficient of the product of the four first powers equals the restriction of $R$ times a generically nonzero factor.

In the unnormalized symmetric product of a pair of $G$ fields, the first power of the separation gives weight four. By [the covering sphere formula](LowPowers.md#1-replacing-matched-pairs-by-two-fields) this coefficient consists of a multiple of $C_2$ and diagonal vacuum descendants. Consequently we need at most four paired weight-two inputs, with arbitrary extra stresses on either copy. The latter reduce by Ward identities. On the weight-two inputs $L_1$ vanishes and $L_2$ contracts with the stress, giving only stress or vacuum on the paired side. With four or fewer inputs [the sphere formula](Sphere.md#1-sphere-functions-with-at-most-five-insertions) uses only pairings and full products. Their scalar contractions are the common ones tabulated in [the two-pair calculation](TwoPairs.md#detecting-the-new-generators). Thus the coefficient agrees in both systems.

It follows that $R$ vanishes on the paired diagonal, and hence on the full diagonal as a polynomial. A symmetric polynomial of degree at most one in each variable is a linear combination of elementary symmetric functions. Their restrictions are distinct powers with nonzero binomial factors. Thus $R=0$, a contradiction.

## 3. From unmarked agreement to arbitrary numbers of pairs

**Extra hypothesis.** Suppose the genus-$g$ vacuum partition functions agree for every $g\le b$, in the sense of [Carpi and Codogni, Definitions 3.1–3.2](https://arxiv.org/pdf/2605.26972#page=17). In concrete terms, all sphere amplitudes with $g$ metric pairs of any specified weights agree as rational functions of their $2g$ separate positions. Agreement only when positions match would be weaker.

**Claim.** Then for every number of exchange pairs the scalar functions agree for $j<4b+12$.

Here is a way to handle local coordinates. On one or two spheres with a fixed number of metric pairs, assume the amplitudes agree for every list of weights and independent positions, with standard local coordinates. They then agree with arbitrary Virasoro descendants applied to the individual slots. Commute modes to put positive modes nearest a metric pair. A positive $L_m$ on one end of $C_k$ can be replaced by $L_{-m}$ on the other end of $C_{k-m}$, by transposition. This lowers the sum of the underlying paired weights. Zero modes on homogeneous states give scalars. A negative mode $L_{-1}$ is a derivative in that slot. To remove $L_{-p}$ with $p\ge2$, move the stress contour with kernel $(z-z_i)^{1-p}$ to the other positions on the same sphere. There is no contribution at infinity. At the other positions only indices at least $-1$ occur. Thus one inducts first on the sum of paired weights and then on the total level of negative modes. Reordering never increases the level of the negative modes. The same argument allows stress insertions at new positions by giving them their own vacuum slots.

For $n\le b+1$ take $g=n-1$ pairs on one sphere. Let $X$ be the product of fields at one list of $g$ positions, $Y$ the product at the other list. Sum over the matched dual bases, indicated by the prime below. Compare

$$
\sum{}' (\mathbf1,X\,t^{L_0}Y^{\mathrm t}\mathbf1)
   =\sum_{k\ge0}t^k\sum{}'\sum_{a\in\mathcal B_k}
        (\mathbf1,Xa)(\mathbf1,Ya^\vee).
$$

The left side is covered by one-sphere agreement. The invariant adjoint reverses order, inverts the positions in the second list and applies $e^{zL_1}(-z^{-2})^{L_0}$ to each state. Dilation moves the resulting list to small radius. These are exactly the position changes and Virasoro operations just allowed. The identity is the homogeneous expansion at $t=0$, inserting dual bases at weight $k$. Its right side gives two independent spheres with one extra pair at the two origins. Translations put that pair anywhere. We now have agreement for $n$ pairs on two spheres, with any stress insertions by the same contour argument. The case $g=0$ uses only the vacuum amplitude.

Expand the $2n$ exchange fields in $n$ disjoint pairs. Each coefficient is a combination of these matched insertions and diagonal descendants. Hence every coefficient agrees, and so does the function. A first discrepancy must have $n\ge b+2$, which gives $j\ge4b+12$ by §1.

**Examples and limits.** The [comparison through genus twelve](https://arxiv.org/pdf/2605.26972#page=48) would give agreement through 59 stress differences. If the [genus eighteen](Genus18.md) and [genus nineteen](Genus19Proof.md) arguments hold, the bound becomes 87. This gives identical scalar pairings of words using up to 43 stress differences on each side. It does not prove that an individual one-point function is zero. The expansion uses both vacuum copies and no specified primary at the output.
