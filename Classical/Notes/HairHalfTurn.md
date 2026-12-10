# A half turn and a possible reason for the Monster

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

A [separate analysis of parity](HairParity.md) checks whether another choice of reflection or a parity projection could enforce the sign.

See [how a finite set of exact ties would identify Moonshine](HairScan.md).

Take the left-moving states of one candidate theory and the right-moving states of another. Prepare a state using a surface with circular boundaries and no insertions. On one circle measure angular momentum in integer units. Ignore all other circles.

> Is even angular momentum at least as probable as odd angular momentum?

There is a precise sense in which a positive answer would settle the question. A natural proposal based on nonnegative local weights fails even for Moonshine, as explained below. The open question is whether there is a different justification for **independent choices of the two chiral theories**.

## Conditional result

Work with two unitary holomorphic chiral theories $`A,B`$ at central charge 24 with no weight-one states, as in [the smooth test](HairSmooth.md). Assume convergent reflection sewing at the finite annulus heights around the crossing below, including small perforations and consistent nonvanishing frames. Require nonzero preparations. Sewing only on very long cylinders would need a further continuation argument. Use that sewing for the factorized boundary theory $`A\otimes\bar B`$. Use the [proposed irreducibility of the vacuum divisor](HairVacuumReason.md) and the [unitary reconstruction argument](HairBlindPartition.md).

If $`A`$ and $`B`$ are different, some smooth **planar** preparation gives strictly more odd than even angular momentum on one circle. If $`A=B`$, even is always at least as probable on this class of preparations.

Thus if *any* two admissible chiral halves could be combined and every such pure-gravity combination obeyed this single sign rule, the existence of the Moonshine example would imply uniqueness in the class. Its Monster symmetry would follow. We have no proof of the two physical premises.

## Where the sign comes from

Write $`J=L_0-\bar L_0`$ on the chosen circle. Its half-turn operator is Hermitian, squares to one and measures the difference between the probabilities of even and odd $`J`$. On a fixed parametrized surface the prepared state factorizes into a chiral vector and a conjugate chiral vector, up to a scalar. Write $`s_A`$ for the normalized expectation of $`(-1)^{L_0}`$ on that circle in the chiral vector. It is real. Then


```math
\langle e^{i\pi J}\rangle_{A\bar B}=s_A s_B.
```


In a diagonal theory this is a square. No symmetry of angular momenta beyond the two identical factors is needed.

Sew the surface to its reflection along all circles. Insert the half turn in the gluing of just the chosen circle. The *unnormalized* chiral numerator of $`s_A`$ is the vacuum amplitude on this modified double, in the corresponding sewing frame. The factor for a possible cylinder vacuum-energy shift or change of frame is nowhere zero. In particular the zero set and its orders are the zeros and orders of the chiral vacuum section. We use analytic collars and normalized nonzero preparations. Independent phases in the preparation cannot affect either measured sign.

## Why the two signs cannot always agree by accident

Begin with an annulus. The ordinary character of either candidate is $`j-744`$. After a half turn the numerator, up to a fixed nonzero scalar of constant sign, is


```math
j(1/2+iy)-744 .
```


The line segment $`1/2<y<\sqrt{3}/2`$ maps under $`\tau\mapsto1-1/\tau`$ to the circular arc from $`i`$ to $`e^{i\pi/3}`$. The real $`j`$ value runs between 1728 and 0, without ramification in the interior. There is a **simple sign change**. In particular this zero has no exceptional elliptic stabilizer.

Remove $`g-1`$ small disjoint disks from the annulus. Keep the original boundary parametrizations, and again turn one original circle through $`\pi`$ when joining to the reflected surface. The modified double has genus $`g`$. The new holes join points to their reflected partners on the original torus via independently thin necks. As their radii go to zero, vacuum propagation recovers the preceding simple zero, after removal of common nonvanishing factors. In the normalized expectation the vacuum collar factors cancel. Equivalently use the ratio of the reflected amplitudes with and without the half turn. The denominator is nonzero near this degeneration. Choose two nearby endpoints in $`y`$ with opposite signs. Continuity preserves their signs for small holes. The intermediate value theorem gives a real zero and the holomorphic implicit function theorem gives just one nearby simple zero. Thus the real crossing persists.

These real shapes test a full set of local moduli. In the complex plumbing chart we can vary the elliptic modulus, the $`2(g-1)`$ marked branch positions modulo translation, and $`g-1`$ smoothings. For $`g\ge2`$ this gives $`3g-3`$ complex dimensions. On our real locus the modulus moves along the line above, the points come in conjugate pairs, and the smoothings are real with prescribed signs. Translation along the real fixed circle removes one real parameter. Locally these are independent real coordinates of a maximal totally real family. One may label the branches and work on a local cover before finite identifications. To see the reflection explicitly, take a horizontal strip and its mirror, with real period one, and identify the remaining horizontal boundaries with displacement $`1/2`$. Conjugation is well defined since twice the displacement is a period. The two holes of each reflected pair have equal radii. Gluing their circular boundaries by reflection gives the real plumbing parameter up to the choice of local coordinates.

Suppose the product of the two signs is never negative. Along each nearby real scan, the simple zero of $`s_A`$ must be a zero of $`s_B`$. Otherwise the product changes sign there. The common real zero graph is maximal totally real **inside the smooth complex zero hypersurface of $`A`$**. Equivalently solve holomorphically for the elliptic modulus and apply the identity theorem in the remaining coordinates. Hence the section for $`B`$ vanishes on an open complex patch of that hypersurface.

If the divisor for $`A`$ is reduced and irreducible on compactified moduli, this gives inclusion of divisors. Both are sections of the same line bundle. Their ratio extends regularly and is constant by properness. Common vacuum degeneration fixes the constant. This argument at each genus gives equality of the formal vacuum amplitudes, hence unitary isomorphism. For a fixed first differing genus the converse is particularly concrete. Tune $`y`$ strictly between the two displaced zeros. More than half of the spin measurements then give odd values. The interval and the excess may both be arbitrarily small.

## A possible physical premise and its first failure

[Independent review](HairZeroReview.md) rules out the most tempting mechanism. In a fixed configuration representation with ordinary two-circle tensor products, even allowing zero weights does not work. The reason is that the observed exact tie occurs at an **isolated** cylinder length.

Suppose a real configuration representation on the circles has a nonnegative preparation kernel, and the rotation acts by permuting configurations without phases. Then the half-turn overlap is an integral of products of nonnegative numbers. Alternatively a positive Euclidean measure directly on every modified closed double would suffice, with the physical sewing normalization. A strictly positive overlap on every shape would already contradict the common torus zero. Any proposed explanation must allow exact zeros.

For the obstruction let $`f_t`$ denote the nonnegative annulus wavefunction at length $`t`$, with irrelevant overall factors removed. Adding a collar acts by a positive self-adjoint injective operator $`S_s`$ on one boundary. It preserves pointwise nonnegativity because its kernel is proportional to a reduced density made from two nonnegative shorter annulus wavefunctions. Therefore the support can only grow with length. Otherwise cut $`f_t`$ down to the region on which $`f_{t+s}`$ vanishes, obtaining a nonzero $`k`$ with


```math
0=\langle k,S_s f_t\rangle\ge\langle k,S_s k\rangle>0.
```


A zero overlap with a fixed rotation permutation would mean disjoint positivity sets. They would then be disjoint at every shorter length as well. The isolated tie already contradicts this in diagonal Moonshine. See the review for the precise tensor representation assumptions. A measure supplied separately on each closed surface escapes this argument.

Ordinary reflection positivity gives a squared norm only for **unmodified** gluing. Inserting a rotation allows negative eigenvalues. An instructive control is a left Leech lattice theory paired with the right theory of the lattice $`E_8^3`$. They have the same central charge, but respectively 24 and 744 states of weight one. At a point on the same arc with $`j=700`$ their characters are $`-20`$ and $`700`$. The common cylinder signs cancel, so odd wins on the annulus. Both chiral factors are unitary. This example has currents and different spectra. It refutes a general positivity inference but does not decide the proposed current-free law. For the lattice models and character constraints see [Möller and Scheithauer](https://msp.org/ant/2024/18-10/ant-v18-n10-p04-p.pdf).

A real classical action alone does not provide the required measure. There is a familiar conformal-factor problem in Euclidean gravity, discussed by [Gibbons, Hawking and Perry](https://doi.org/10.1016/0550-3213(78)90161-X). More fundamentally, a bulk dual of $`A\otimes\bar A`$ and one of $`B\otimes\bar B`$ need not imply a bulk dual of $`A\otimes\bar B`$ with that positivity. One must justify independent pairing without already assuming uniqueness. Restricting the test to a single diagonal completion gives a square identically for any candidate and has no selection power.

This is a private proposed consequence and a concrete way to challenge a physical explanation. The strongest unresolved question is whether the absence of independent matter makes a sign constraint compulsory even for a mixed pairing, or whether the allowed pairings and their relative phases are further quantum data.
