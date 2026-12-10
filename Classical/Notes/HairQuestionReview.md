# A check and a control for the uniform-circle question

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

The equivalence in [the question](HairQuestion.md) passes for the stated experiments. It concerns exact expectations on the $`(2,2)`$ band, with one unknown input, independent uniform auxiliaries and the four-label continuum replica prescription. It is worth putting the band and the disjoint exchanges in the opening question. I take lifting and order-59 recognition as separate inputs.

## The stress insertion

Use $`P`$ for the chiral primary space of dimension $`d=196883`$, $`t`$ for unit stress and $`B=\mathbb C t\oplus P`$.

For the semicircle map in [the calculation](HairStress.md), the local logarithmic derivative at each incoming or outgoing puncture has square one, including in the inverse coordinate at infinity. Thus the four transformed insertions have the simple rule


```math
x\longmapsto w^2 x(w)+k(t,x),\qquad k=3/\sqrt{12}.
```


The plane two-point factors for the first term are $`1/4`$ and $`1/16`$ at adjacent and opposite sites. Every bare triple has factor $`-1/16`$ on the cubic. In the bare four-point formula the coefficients of products sum to $`8+8-4=12`$. With one unit stress this gives $`12/\sqrt3-16k=-4\sqrt3`$ in units of $`1/256`$. With two the answer is


```math
m+4-32k/\sqrt3+256k^2 v,
```


where $`(m,v)=(16,1/4)`$ or $`(1,1/16)`$. This gives $`52`$ or $`1`$. Three stress labels give zero and four give $`37-32+216+144=365`$. Using the stated two multiplication traces I recover both eigenvalues $`10238281,3693697`$ of $`256\operatorname{Tr}_2 M`$, with zero mixed block. Fixing the stress phase, the opposite entry fixes the real metric and the single insertion fixes the cubic. This determines exactly the claimed stabilizer. The squared-distance identity and the purity of the optimal mixture follow as stated.

## A common proof for both questions

The compact orbit and contraction argument in One unknown (additional notebook, OneUnknown.md) passes. Hermiticity supplies conjugates. Pair exchange symmetry permits marking the incoming end of any cut contraction as slot one. Whole permutations preserve the band, so a disjoint layer needs only its band matrix elements. The span statement is chiral. In the double one may measure only the real part with the same permutation on both sides.

Here is an alternative to the numerical range argument, following the primary check (additional notebook, OneUnknownReview.md). A proper invariant projection on $`P`$ forces one actual contraction $`A`$ with nonscalar compression $`C`$ to $`P`$. Compare the primary inputs $`d^{-1/2}\sum_j Ue_j\otimes\bar e_j`$ as $`U`$ varies. Both marginals stay fixed. With $`b=d+1`$, their real signals satisfy


```math
s(I)-s(U)=\frac{\|CU-UC\|_{\rm HS}^2}{2d\,b^{2(2n-1)}}.
```


Some $`U`$ gives a strict difference. This uses the same distance identity as the two-specimen optimization. Conversely irreducibility makes every $`A`$ scalar on each of the two chiral blocks. Hence every signal depends only on the four stress probabilities. No assumption of a measurable chiral operation is needed. For more general sequences one would need control of intermediate states outside the band or covariance under actual independent chiral symmetries. A vacuum-normalized amplitude need not itself be a probability.

## A counterexample to a broader physical rationale

Even with the gap and precisely the proposed apparatus, uniform auxiliaries can reveal more than total stress. Change the chiral theory to **two independent Moonshine factors**, now at charge 48, and again pair with its conjugate. Its weight-two band is $`B\oplus B`$. Relative stress $`r=(t_1-t_2)/\sqrt2`$ and a unit primary $`x`$ in the first factor are both primaries for total stress. Thus $`r\otimes\bar r`$ and $`x\otimes\bar x`$ agree on all those measurements.

One exchange with just one uniform auxiliary distinguishes them. Write $`N`$ for the chiral partial trace in the new theory. Factorization and the insertion rule above give


```math
\begin{aligned}
 N_{xx}&=3693697/256+(1+d/4)/4,\\
 N_{11}=N_{22}&=10238281/256+1+d/4,\\
 N_{12}=N_{21}&=2k\left[b\left(-1/(16\sqrt3)+k/4\right)
             +k(1/4+1/16)+k^3\right].
\end{aligned}
```


Here $`1,2`$ denote the two stress states. In the diagonal entries an auxiliary in the other factor contributes its summed adjacent pair $`1+d/4`$. In the cross term either factor can carry the auxiliary pair. The isolated stress gives $`k`$. In the remaining triple, shifting either auxiliary insertion is possible only for auxiliary stress, giving the two extra pair terms and the all-shift term.

Consequently $`256 N_{rr}=7087921`$ while $`256 N_{xx}=6843889`$. The doubled signals are the respective squared entries of $`N`$ divided by $`(2b)^2`$. No label enters the apparatus. This example lies outside the proposed charge-24 class. It isolates the failure of an argument from the gap, Ward identities and absence of an auxiliary reference alone.

## The boundary bound

The $`g\ge1`$ argument in the boundary note (additional notebook, HairBoundary.md) passes under its explicit unitary sewing assumptions. Normalize the open vacuum to norm one. Reflection of a chiral insertion across the radial semicircle remains chiral. Purely chiral Gram matrices are therefore plane Gram matrices by the interior expansion. This gives each isometry and intertwines the global conformal modes by the Ward identities. For the upper bound it suffices to take mixed overlaps of Virasoro primaries. With the right coordinate reflected, global covariance fixes the kernel to a constant matrix times $`(z-w)^{-2h}`$. Its separated boundary limit gives the matrix $`L_h^*R_h`$ on multiplicities, up to conventional unitary changes. Bulk coincidence of the physical insertions is regular because the two chiralities have no mutual pole. This reads the same coefficient on the disk. Gluing propagates the contraction through descendants.

At square modulus the lower and upper estimates coincide if $`g=1`$. Every missing open state has strictly positive weight in that trace, so either image exhausts the open space. For product recovery, take the separated boundary limits **before** extracting the common double pole. This is where identification of states with boundary fields and uniqueness of the ordered expansion matter. Scalar annulus data alone cannot furnish the matrix. The published [Collier–Mazáč–Wang theorem](https://arxiv.org/pdf/2112.00750#page=7) independently checks the bound and self-annulus in Moonshine.

The codimension inequality also passes. There is a slightly stronger numerical consequence. For a new ray the open complement of the left image contains at least $`74654`$ weight-two vectors. It is invariant under $`L_{-1}`$ by adjunction and the global intertwining above. At positive weight $`L_{-1}`$ is injective by $`[L_1,L_{-1}]=2L_0`$. Thus each subsequent integral weight has at least as many extra vectors. Since $`\chi(t)=\chi(1/t)`$, with $`u=e^{-2\pi t}`$ the same annulus gives


```math
g^2\ge 1+\frac{74654\,u}{(1-u)\chi(t)}.
```


Take $`t=7/8`$. Then $`u>0.0040958248`$ and $`\chi(t)<1476.618`$, giving **$`g>1.09905`$**. Even dropping the descendants gives $`g>1.09866`$. To check the character bound put $`q=e^{-16\pi/7}<0.000762`$ in $`E_4^3/\Delta-744`$. Keeping five Lambert terms of $`E_4`$ and five Euler factors of $`\Delta`$ gives $`1476.6174694`$ to the shown rounding. Both the omitted positive Eisenstein sum and the omitted negative logarithm of Euler factors are below $`10^{-12}`$ by geometric comparison. This remains a sufficient test. It supplies no reason for small disks to span.
