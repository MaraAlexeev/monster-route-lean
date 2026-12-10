# Independent review of the quadratic gluing argument

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private review of [HairGluing](HairGluing.md), version with SHA-256 beginning `acc01654bc81`. I checked the argument on paper, especially §§3–6, and the relevant hypotheses of the sources listed below.

**Verdict.** I find no gap in the dimension $`196884`$ for the actual Moonshine sheets with the stated local inputs. The equality of character lines really holds in the quotient by point identifications. Agreement on the common fixed spaces and passage from a Klein group to the whole graph both work. The projector then recovers the actual distances. There are two useful ways to reduce the inputs.

## The transported tetrad

Let $`K=\langle z,t\rangle`$ and let $`w=4\sum_{i\in T}\epsilon_i e_i`$ in suppressed coordinates. Then $`w\in L`$, since $`(w,8e_i)=0,\pm4`$ in lattice units. In particular $`w\in N`$, so $`x\mapsto(-1)^{(w,x)}`$ makes sense on *all* of $`N`$. It restricts to the right character on $`U=V_L^+`$, even if the two inversion lifts were matched by rephasing momentum states. Its values on all roots are $`+1`$ because $`(w,4e_i)=0,\pm2`$. It fixes the three currents in each position and commutes with the simultaneous rotation, including on the glue sectors.

Here it matters that the pointwise stabilizer is computed in the full VOA. For this index-two $`L`$ the discriminant has order four, $`2L^*\subseteq L`$, and all dual norms are integral. Thus [Shimakura, Corollary 4.3](https://arxiv.org/pdf/math/0610671#page=13) applies to this full, 2-elementary totally even sublattice. The four summands are inequivalent and simple. A pointwise stabilizer acts by a character by Schur's lemma and nonzero products. The four characters already act through $`K`$. Equivalently one can use quantum Galois for this actual finite abelian action.

It follows that the conjugates of $`u`$ by the lifting rotation belong to $`uK`$. The restriction to the old part after pulling back the chart is therefore either $`c`$ or $`c+b`$, in exactly the coordinates used for the rotation. No assertion that the lift commutes on all of Moonshine is needed. Reversing one tetrad sign adds $`b`$, so both alternatives have the needed representative on the same four positions. The seven signs are distinct because $`c\notin\{0,b\}`$. Each member of $`K\setminus\{1\}`$ joins every outsider in $`uK`$. For distinct outsiders $`a,d`$, the join between $`ad\in K`$ and $`a`$ has third sign $`d`$. This proves all the required joins.

## Why projection identifies the lines before passing to the image

The relations are invariant under the actual group. In particular $`Q_z`$ preserves each $`D_b`$, even when it exchanges the two other summands. [Carnahan, Theorem 4.4](https://arxiv.org/pdf/2206.15391#page=17) identifies the relevant extraspecial group and its lattice action. The one-frame calculation is exact because the image attains the upper bound $`852`$. For each pair of distinct positions, expanding either transverse product gives all four momenta with nonzero coefficients. The two products are independent in the root tensor product and lie in the two inversion-even lines. No choice of cocycle signs can remove a momentum, as its summand occurs once.

For the actual shared tetrad point $`v`$, one has $`v\in D_b\cap D_c`$ in $`R`$. Consequently the **same** operator $`P_\lambda`$ preserves both spaces and


```math
p(P_\lambda v)=P_\lambda p(v)\ne0 .
```


The inequality holds for either shortest line over any pair in the tetrad. The unit representative has nonzero coordinates there, the transverse product sees both lines, and every other pair has disjoint support in momentum. The projected intersection is therefore nonzero. Each projected space has dimension at most one by the separate one-frame injections. This even proves that $`c`$ carries the label, without assuming it. There is no use here of injectivity on a sum of frames.

## Fixed-label paths and a shorter global connectivity proof

The partner correspondence is bijective. Changing either representative changes $`[\lambda+\mu]`$ by zero modulo $`2\Lambda`$. In that frame $`\lambda+\mu,\lambda-\mu`$ are perpendicular axes. Conversely the two nonzero coordinates of $`\lambda`$ determine its pair of axes and then its unique other shortest line on that pair. A frame can of course contain many *other* perpendicular shortest partners on disjoint pairs.

I checked the transition rule against [Fairbairn §2, immediately before Lemma 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r18/pdf/#page=4). The lattice isometry uses the extra negation on one tetrad. The underlying reflection alone would require separate justification. [Wilson §§5.2–5.3](https://webspace.maths.qmul.ac.uk/r.a.wilson/FSG/notes5.pdf) gives the coordinate congruences, code, sextets and frame facts.

* Regard a step as changing *coordinates* for two fixed geometric lines. In Golay-oriented coordinates the signed block reflection is involutive. A code flip first changes the orientation and preserves the coordinate frame. The new axes on every block, written in old coordinates, are signed tetrads because every block entry has magnitude $`1/2`$. In particular use the block containing the two current positions of $`\lambda`$, even when another block defined the sextet. The block matrix preserves differences and takes sums to complementary sums up to sign. Relabel the support of $`\lambda`$ after the step.
* For odd $`\mu`$ the sum on a prescribed tetrad is even. Flipping exactly one of its signs there toggles the residue by two. The code permits this local prescription by dual distance eight. The block reflection now subtracts an odd integer and the lattice parity condition propagates evenness.
* For octad support disjoint from the two positions, the octad through the two and any three support positions is distinct from the support octad. The intersection is even by self-orthogonality and at most four by minimum code weight eight. It has size four. Both complementary halves belong to the sextet of that intersection, so the two positions stay together. In the contained case one chooses the tetrad inside the octad directly. A code flip can make one half have odd minus parity and then the other does too. Each becomes one coordinate of magnitude four. No independent prescription on eight positions is used.
* Now the supports coincide or are disjoint by perpendicularity. In the second case $`[\lambda+\mu]`$ is a signed tetrad step. The target is the original geometric frame because the labels have been held fixed throughout. Thus at most three steps connect any two carrying frames, with the same character line in $`R`$.

**Suggested replacement in §6.** Pick any shortest label carried by the target frame. Starting in the other frame, the odd and octad reductions, with no positions prescribed, put that label on two coordinates in at most two steps. This also proves that every label occurs. The fixed-label path just proved then reaches the target in at most three further steps. Each step lies in a seven-sign configuration. This gives global connectivity in at most five signed tetrad steps and dispenses with a separate generator theorem for the lattice group. The use of standard Golay coordinates in each frame is still justified by frame transitivity.

## Common neighborhoods and descent

In $`V^z`$, $`t`$ acts by the parity of a numerator. Hence the common fixed dimension is


```math
300+552+759\cdot 64=49428 .
```


There are $`64`$ even sign patterns up to simultaneous reversal on each octad. The first $`852`$ dimensions are clear in $`D_b`$. For each octad line the single sextet change has both lifts adjacent to $`t`$, and $`z`$ itself is adjacent to $`t`$. Thus all three sheet summands of $`D_c`$ lie in $`E_t`$ as well as $`E_z`$. Their image contains the required momentum line. This argument produces a common preimage, which is stronger than finding two images with nonzero intersection. The two inverses coincide there by their individual injectivity.

Pairwise agreement need not glue arbitrary subspaces. Here simultaneous real eigenspaces give a direct sum. Each character of either elementary abelian group has a nonidentity fixing element. On each summand use any such sign, with independence by common agreement. The resulting section restricts to each original section since its entire fixed space is a sum of these summands. For a numerical check $`3\cdot98580-2\cdot49428=196884`$. Uniqueness for each Klein group implies equality of all its sections inside a seven-sign configuration. Frame connectivity and then sheet connectivity propagate equality. The common right inverse contains every sheet summand in its image, hence is surjective.

Sheet connectivity remains a genuine group input. The route in [LeechReason](LeechReason.md) uses [Griess–Lam, Proposition 4.23](https://arxiv.org/pdf/1103.1414#page=24). It requires finiteness and the indicated **isomorphism type** of the centralizer. Its application to the subgroup generated by the centralizer and the turn works because that subgroup has the very same centralizer. The elementary abelian four-group injects modulo every normal odd subgroup, so the conjugacy of its distinct signs excludes the odd alternative. Alternatively use the established generation result for actual Moonshine directly.

## Fewer intersection hypotheses and scope of recovery

The whole dimension argument can use only the designated joins given by triality on the actual sign sheets. Take their orbit, with their 24 shared coordinate projectors at each join, and impose just these relations. Define neighbors in this proof by those designated joins. They are symmetric and closed under the third sign by the triality cycle. All the relations and group invariance used above already hold. Any further actual point identifications factor the isomorphism $`R\to V`$ through a quotient and therefore leave $`R`$ unchanged. Consequently the upper bound needs no exhaustive classification of moving stresses or exclusion of additional meetings. To *describe* the geometric set of all meetings and establish its finiteness one may still use the separate intersection argument.

For the metric step it suffices that the chosen finite point set be invariant and include the triality points. Its centered sum vanishes by irreducibility. With evaluation matrix $`B`$ having rows $`a_x^t`$, the symmetric invariant operator $`B^tB`$ is scalar and its trace is $`|X|\,23/48`$. Hence $`BB^t`$ is exactly the scalar in §7 times the orthogonal projector onto the centered column space. The uncentered space also contains the constants. The continuous extension uses trace one, so the coefficients in any local projector expansion sum to one. The final symmetry identification uses [HairDistances](HairDistances.md), including the classical full weight-two comparison in [Höhn–Seysen, Theorem 2.16](https://arxiv.org/pdf/2508.01037#page=14).

This proves recovery for the given metric data. Uniqueness among unrestricted Euclidean completions and reconstruction from incidence alone would each require a further argument.
