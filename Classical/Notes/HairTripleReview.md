# What the meeting triples determine

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Verdict.** Both arguments in [HairTriangles](HairTriangles.md) pass, conditional on the stated identification of the moving families and the usual Moonshine and Monster theorems. The two rules give the Monster itself. The cubic gives the entire centered configuration, including distances between families that never meet. Below I spell out the source check and a further rigidity result. Even if one keeps only the distances *within* each family, a symmetry of the incident families and their positions is already a Monster element. For this last test it suffices to keep the finite meeting positions.

## Which relations the theorem actually uses

The [1996 Ivanov–Pasechnik–Shpectorov paper](https://doi.org/10.1006/jabr.1996.0132) identifies the universal representation group for the Monster's 2-local parabolic geometry. Its abstract alone does not specify the line convention. I checked the exact statement in a subsequent paper by the first author, [Ivanov, *Y-groups via transitive extension*, Lemma 3.9, printed p. 433](https://math.nsc.ru/conference/g2/g2s2/exptext/A.%20A.%20Ivanov-%281999%29-Y-groups%20via%20transitive%20extension.pdf#page=22). He explicitly credits that lemma to the 1996 paper. I could access the later statement and the original abstract, but could not inspect the body of the 1996 article. Cite the lemma alongside the original. It gives precisely what is needed without any inference from the names of geometries.

The points are **all** involutions of class $`2B`$. For a relation on three such labels $`z_1,z_2,z_3`$ the conditions are


```math
z_1z_2z_3=1,\qquad z_i\in O_2(C_M(z_j))\quad\text{for every }i,j.
```


In particular these are the three nonidentity elements of a singular Klein group. The paper also uses a graph on $`2A`$ involutions elsewhere. Arbitrary triangles of a commuting graph, or even arbitrary three pairwise perpendicular vertices without the product condition, would give the wrong prescription.

Here is the full comparison in both directions.

1. By [the meeting calculation, §7](HairAxisGeometry.md) the other two signs at a meeting through $`s`$ are the two lifts of the frame character. They belong to $`Q_s`$ because in the Leech centralizer $`Q_s/\langle s\rangle`$ gives the full momentum sign group and restriction has kernel $`\langle s\rangle`$. Their product is $`s`$. Repeating at the other two families directly supplies every ordered membership in Ivanov's condition.
2. Conversely all singular Klein groups form one conjugacy class by [Dietrich, Lee, Pisani and Popiel, Proposition 3.3(a), pp. 12–13](https://users.monash.edu/~heikod/files/monster_subs_const.pdf#page=13), summarizing Meierfrankenfeld–Shpectorov. At least one meeting exists, and the actual family list is stable under conjugation. Transport that meeting to get every required line. This avoids an unproved converse from the extraspecial quadratic form alone. Parts (b) and (c) also justify testing perpendicularity on one generating pair.

Send each abstract letter to the corresponding actual sign first. This is a well-defined surjection, since the conjugacy class generates a nontrivial normal subgroup of the simple Monster. Thus even if “involution” in Lemma 3.9 requires exact order two and the labelling is required to be injective, both hold before applying the lemma. One ordering of each triple suffices because $`xy=z`$ forces $`yx=z`$. The lemma gives the abstract group, and finiteness makes the displayed surjection an isomorphism.

Permuting the families compatibly with the triples acts faithfully on this group. Conversely all inner automorphisms preserve the list, and [the ATLAS entry](https://brauer.maths.qmul.ac.uk/Atlas/spor/M/) records trivial outer automorphism group. The topological recovery also works. A finite union of compact embedded charts with just the stated overlaps has the quotient topology of their disjoint union. Near a meeting this gives three balls joined at their centers. Removing all meetings leaves each punctured chart connected and relatively closed, hence also relatively open. Their closures give the families.

## Why one cubic suffices

The [ordinary character table](https://arxiv.org/abs/2412.12182) starts in dimensions $`1,196883,21296876`$, counting multiplicity. See also [the three smallest degrees stated explicitly](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/SIGMA/2011/009/sigma11-009.pdf#page=13). The real primary space realizes the middle character. Choose a **real** invariant Euclidean form and a nonzero **real** invariant symmetric cubic on this real form $`P`$. Any two models are related by an equivariant isometry, since the invariant Euclidean form is unique up to a positive scalar and the intertwiner may be rescaled.

I checked [Meyer–Neutsch, equation (3)](https://archive.mpim-bonn.mpg.de/id/eprint/1389/1/preprint_1990_64.pdf#page=6). The symmetric square of the complexified primary representation contains that representation exactly once. Raising the last index embeds invariant symmetric cubics into the equivariant maps $`\operatorname{Sym}^2P\to P`$. This gives the upper bound one. For existence the actual product and form give $`C(x)=(x_1x,x)`$, nonzero already on the oscillator matrices below. No assumption that every equivariant bilinear map automatically gives a fully symmetric form is needed.

For each $`s`$ take the fixed space of the **whole** $`Q_s`$. The central sign excludes the twisted part. On the untwisted part the inversion projection excludes derivative currents and the momentum characters jointly exclude all norm-four exponentials. Indeed no norm-four vector is twice a lattice vector, and unimodularity separates the classes. The remaining real symmetric oscillator square has dimension $`300`$ before removing the trace, $`299`$ afterwards. In the normalization in the draft,


```math
(Q(A),Q(B))=\tfrac12\operatorname{tr}(AB),\qquad
 Q(A)_1Q(A)=2Q(A^2),\qquad C(Q(A))=\operatorname{tr}(A^3).
```


The middle equality uses the full product. Projection off the total stress would give the same last pairing for traceless $`A`$.

On the indicated sphere $`\operatorname{tr}(A^2)=23/24`$. Trace zero and nonzero norm give independent constraints on the real eigenvalues. At an extremum the multiplier equation is quadratic, with exactly two roots attained. For the larger root of multiplicity $`k`$ the normalized value in the draft is correct. Its derivative as a function of real $`k`$ is $`-m^{3/2}/(2[k(m-k)]^{3/2})`$. Thus the maximum at $`m=24`$ has eigenvalues $`23/24`$ once and $`-1/24`$ twenty-three times. Its value is $`253/288`$. The full maximum locus is exactly $`Q(uu^{\mathsf T}-I/24)`$ for unit $`u`$. The normalizing center is $`\omega/24`$ since $`Q(I)=\omega`$.

Under a single equivariant isometry with the actual primary space, the chosen cubic becomes a common nonzero scalar times $`C`$. If the scalar is negative, compose the isometry with $`-I`$ once. This proves simultaneous reconstruction without any independent signs or coordinate choices at different meetings. One can recover even the normalized cubic by rescaling the chosen one to have maximum $`253/288`$ on one such sphere. To display uncentered stresses adjoin one perpendicular vector $`\omega`$ of squared norm $`12`$ and add $`\omega/24`$ everywhere.

This prescription takes the genuine global list as input. A homeomorphism acting within each chart need not respect the resulting metric, and a bare label on one of 24 indistinguishable positions has no prescribed partner. The construction determines a model up to isometry.

## A further result using only distances inside each family

Keep the families, their shared positions and the distances between any two positions belonging to a common family. Discard all other distances. **Every automorphism of these data comes from a unique Monster element.** This also holds for maps of the continuous space required to be isometries only separately on the families. It strengthens the symmetry test in [HairDistances](HairDistances.md) for this particular configuration. The following argument uses the presentation theorem and a small design calculation.

Every such automorphism permutes the family triples. By the first section there is a unique Monster element with this permutation. Cancel it. Each family is now preserved, and each of its frames is preserved individually as a set because the frame is exactly the intersection with a specified other family. It suffices to establish rigidity inside a single chart.

**Passing from the finite data to a projective isometry.** Normalize the norm-eight shell to unit vectors. The squared distance of two positions in one chart is $`1-(u^{\mathsf T}v)^2`$. Thus the map preserves the trace Gram matrix of the projectors $`uu^{\mathsf T}`$. The normalized shell is a spherical 11-design by [de la Harpe, Pache and Venkov, p. 16](https://www.unige.ch/~laharpe/articles/10HaPaVe2006.pdf#page=16). In particular a nonnegative polynomial of degree at most eight vanishing on the shell vanishes everywhere on the unit sphere, by equality of the two averages and continuity.

The projectors span all real symmetric matrices. A matrix $`B`$ perpendicular to their span gives the vanishing polynomial $`(v^{\mathsf T}Bv)^2`$, hence $`B=0`$. The Gram-preserving permutation therefore extends to an orthogonal linear map $`T`$ of this matrix space. Write $`Y(v)=T(vv^{\mathsf T})`$. The nonnegative polynomial


```math
\big\|Y(v)^2-\|v\|^2Y(v)\big\|_{\rm F}^2
```


has degree eight and vanishes on the shell. Thus for all unit $`v`$ the matrix $`Y(v)`$ is a symmetric idempotent of Frobenius norm one, hence a rank-one projector. Applying the argument also to the inverse gives a projective bijection preserving squared overlaps. For continuous charts with all internal distances known, one starts directly with this bijection.

For completeness this bijection is induced by an orthogonal $`U`$. Postcompose to fix the coordinate lines, whose images are mutually orthogonal. Then absolute unit coordinates are preserved. Use a diagonal sign change to fix the all-ones line. Each line of $`e_i+e_j`$ is now fixed, since its overlap with the all-ones line distinguishes it from the difference. Its squared overlap with an arbitrary unit vector recovers the product of that vector's $`i`$th and $`j`$th coordinates. All rank-one projectors are therefore fixed after the two normalizations.

**Fixing every frame.** Let $`K`$ be the subgroup of the projective orthogonal group preserving every Leech frame separately as a set. For a representative $`U`$ of any element, every shell vector $`v`$ goes either to its own line or to a perpendicular line. Thus the nonnegative degree-eight polynomial


```math
(v^{\mathsf T}Uv)^2\big(\|v\|^4-(v^{\mathsf T}Uv)^2\big)
```


vanishes on the shell and hence on the sphere. Connectedness implies $`|v^{\mathsf T}Uv|`$ is identically one or identically zero there. The first case gives the projective identity. In the second $`U`$ is skew and orthogonal, so $`U^2=-I`$ and $`U`$ has no real eigenline.

In particular $`K`$ has exponent dividing two. Its permutation image on the standard coordinate frame is an elementary abelian 2-group. That image is normalized by $`M_{24}`$, which acts doubly transitively on those 24 coordinates and permutes the full collection of Leech frames. The orbits of the image of $`K`$ form an $`M_{24}`$-invariant partition. A 2-group cannot be transitive on 24 points, so all the orbits are singletons. But every nonidentity element of $`K`$ was shown to have no fixed line at all. Hence $`K=1`$. This proves the result.

One consequence is a unique matching for **genuine** charts with their frame labels and internal distances. Against the reconstructed model, prescribe an isomorphism of the family lists. An internal isometry carrying each labelled frame to the corresponding frame exists by the Monster action and is unique by the last argument. This matches the individual shared positions and recovers cross distances on that input. Existence for arbitrary invented charts or independent gluings does not follow.
