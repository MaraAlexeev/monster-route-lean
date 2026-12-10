# The first failure of a broader no-hair law

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

[The question at the first energy](HairQuestion.md) · Independent calculation (additional notebook, HairSixthReview.md)

Give an observer one unknown primary state and just one reference circle, uniformly mixed among the 196,883 weight-two primaries. Exchange the same arc between them. Can the observer distinguish two primary states of equal energy?

There is an exact threshold. **Through weight five the answer is always no. At weight six there is always a distinguishable pair.** The same two states of weight six work for every nonempty proper arc. The distinction occurs even in Moonshine. It needs no named primary in the reference, no group charge detector and no change in the theory.

This is a control on the proposed physical explanation. It does **not** contradict the first-band statement. The unknown now has higher energy than the reference. It rules out justifying the first-band rule by saying that energy alone must suffice for such experiments at all levels.

## Assumptions and measurement

Use the same strongly rational, unitary holomorphic chiral theory of charge 24 with compatible positive real form and zero weight one. Double it with the conjugate. Both right partners may be vacuum, so the following chiral calculation is the full ratio. Alternatively use fixed common right inputs with a nonzero overlap factor. Compare the two possibilities for the unknown left input at the same energy and spin. The expectation is that of the interval swap, divided by vacuum purity in the usual continuum prescription. The reference on the left is $`I_P/d`$, with $`P`$ the weight-two primaries and $`d=196883`$.

Put $`q=\sin^2(\pi r/2)`$ and $`p=1-q`$ at interval fraction $`r`$. I find states $`u,v`$ of weight six for which the difference is at least


```math
\frac4d p^2 q^{12} .
```


At a semicircle the lower bound is $`4/(16384d)`$. This concerns exact distinguishability of expectations. Small signals can require many trials. The difference vanishes at either degenerate interval.

## Why only one coefficient matters

Let $`x_i`$ be a real orthonormal basis of $`P`$. Compare two unit primaries of the same weight $`h`$ by subtracting their sphere functions with the basis sum at infinity and $`z`$, and the unknown bra and ket at $`1,0`$. Write $`G(z)`$ for this difference before division by $`d`$, using unitary bra conventions throughout.

As $`z`$ goes to infinity the first possible nonzero term is $`z^{-12}`$. Indeed the internal state from the summed pair at each weight below twelve lies in the Virasoro vacuum representation. The vacuum contribution is identical for the two normalized unknowns by the Ward identities. To see the assertion about the summed pair, its pairing against a positive-weight primary is the weight-two primary trace of the corresponding zero mode, up to the standard primary conventions. Adding the stress line does not change that trace since the stress state is a vacuum descendant. By Zhu modularity the full trace function is a cusp form, since the vacuum term and the absent weight-one term vanish. At weights below twelve it vanishes. Pairings against descendants reduce to primary pairings by moving positive Virasoro modes through the two primary insertions. See [Matsuo, Remark 4.3 and the preceding conformal design argument](https://arxiv.org/pdf/math/0007169).

The only finite poles are at $`0,1`$. If $`h\ne2`$, the identity contribution at either collision vanishes and there is no weight-one channel. Thus both orders are at most $`h`$. At $`h=2`$ both are at most four. Through five this leaves no rational function with the required decay. At six it leaves exactly


```math
G(z)=\frac{C}{z^6(1-z)^6}.
```


The sixth-order pole at zero measures the squared strength of the return to weight two, summed over the inserted primary. The stress output vanishes by the same Ward identity for distinct primary weights. In particular with $`P_6`$ the primary space at six and


```math
J:P\otimes P\to P_6,\qquad
       J(x\otimes y)=\operatorname{proj}_{P_6} x_{-3}y,
```


one has $`C=\|J^*u\|^2-\|J^*v\|^2`$. This follows by expanding at zero and inserting an orthonormal basis of weight two. Moving the weight-two field across the pairing takes its mode $`5`$ to mode $`-3`$. All three relevant weights are even.

The independent derivation (additional notebook, HairSixthReview.md) shows the exact range and rank. The bound above is attained, and a single arc reads the same population as the entire family of arcs.

On the double cover put the unknown at $`a=e^{i\pi r},1`$ and the reference at $`-a,-1`$. Sending the first reference to infinity and the unknown pair to $`0,1`$ gives $`z=-p/q`$. The common coordinate factor is $`p^{h+2}`$. One way to check it is to apply the same transformation to the product of the two normalized same-sheet two-point functions. In the target coordinates it is one. Before moving the points each weight-$`k`$ pair has factor $`p^k`$ from the two local derivatives and the separation. Hence at six the normalized difference is exactly $`C p^2 q^{12}/d`$.

## The coefficient cannot be scalar

Here is a short way to see this that works in every candidate. The character gives


```math
\dim P_6=312092484374>d^2 .
```


Thus some unit $`v`$ is orthogonal to the image of $`J`$. For the opposite inequality it suffices to find one unit symmetric tensor $`X`$ with $`\|JX\|=2`$.

Take $`X`$ real symmetric and kill the weight zero, two and four terms of the colliding pair by linear equations. There is ample room. The domain has dimension $`d(d+1)/2`$ and even the full target spaces have dimensions only $`1,196884,864299970`$. Odd terms up to five vanish by skew symmetry because all earlier even terms vanish. The weight-six term is primary by the Virasoro commutator. It is therefore $`JX`$.

For completeness, contract the four-weight-two sphere function at infinity, one, $`z`$, zero against $`X`$ on each pair, with the incoming indices reversed under taking adjoints. The result $`f`$ starts at $`z^2`$ with coefficient $`\|JX\|^2`$. It is bounded at infinity, and at one has a pole of order four with leading coefficient $`\|X\|^2=1`$. Weight one is absent, so there is neither a cubic pole at one nor an inverse-linear term at infinity. These requirements determine


```math
f(z)=\frac{z^2(2-z)^2}{(1-z)^4} .
```


Thus $`\|JX\|^2=4`$. Take $`u=JX/2`$. Then $`\|J^*u\|\ge2`$, as required. This last interpolation is also used in the neutral-field check (additional notebook, HairSixReview.md).

## Scope

The ordinary stress observables give the same answers on both candidates for the unknown. The swap measures correlations beyond that algebra. All arguments concern a single specified measurement with a fixed reference ensemble, and use the four-label continuum prescription. The threshold here says nothing about more complicated measurements below six. No private order-59 or lifting theorem is needed. The result is a private mathematical deduction, without a claim of priority or a proven exterior interpretation.
