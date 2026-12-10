# The Monster from the first return

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**A question for a human reader.** In Moonshine, allow one charge-one part of the energy to evolve. Watch only the first excited level. How soon can every state return to its starting value?

In the usual units the earliest time is **16**. Look halfway, at time **8**. There are two kinds of answers.

* Sometimes the transformation is a symmetry. These give generators.
* Sometimes it fails to preserve multiplication. Its fixed space then specifies **exactly three** of the generators. Their product is one.

These rules present the Monster. One can read the rules from matrices on a single energy level, including with small measurement errors. The proof uses the classical [presentation of Ivanov, Pasechnik and Shpectorov](https://doi.org/10.1006/jabr.1996.0132). The proposed observation explains how to find its generators and relations by the same experiment. It does not give an independent construction of the group from nothing.

**Scope.** The short calculation below ranges over all real oscillator lines in all Leech presentations of the known Moonshine theory. For the extension to *every* real charge-one split see the [modular argument](HairRotationTest.md). That extension depends on earlier proposed results and recent preprints. A separate [linear correction argument](HairReturnRepair.md) treats approximate stress inputs. The [accuracy estimate](HairReturnAccuracy.md) treats approximate records. Separate AI readers checked the finite experiment, the accuracy bound and the modular exclusion conditional on the earlier reduction. These private arguments need human review.

## The experiment

Write $`B`$ for weight two, of dimension 196884. The vacuum energy is set to zero. For an allowed direction let $`H`$ be its energy operator on $`B`$, so in VOA notation $`H=e_1`$ for the partial stress $`e`$. Use the evolution


```math
U(t)=\exp(2\pi i tH).
```


There is no assumption that it preserves multiplication. Require return as a linear map, including phases. Compare different measurements in the same space $`B`$.

Once the earliest time is known, **a single observation time suffices**. Record $`U(8)`$ whenever its square is the identity. Discard repetitions. Even a projective record can be calibrated against the total stress, which is fixed at time eight because its two components have first energies two and zero.

Here is the full rule in terms of the data.

1. For every halfway matrix $`s`$ of positive trace introduce a generator with $`s^2=1`$.
2. For every halfway matrix $`D`$ of negative trace take all the positive ones that fix its positive eigenspace pointwise. There are three. Impose the relation that their product is one.

No decomposition of $`B`$ or choice of a lattice is needed to apply the rule once the matrices have been collected.

## Why the first time is sixteen

Fix one presentation. Write $`u`$ for a unit vector in the Leech space. In the Frenkel–Lepowsky–Meurman construction the first excited states are of three kinds.

| States | Energy in this direction |
|---|---|
| Oscillator pairs | $`0,1,2`$ |
| Opposite momenta $`\pm x`$, $`x^2=4`$ | $`(x,u)^2/2`$ |
| Twisted states with one half-mode | $`1/16`$ or $`9/16`$ |

The twisted ground contributes $`1/16`$ in this direction. A transverse half-mode leaves that value unchanged. This forces the return time to be a multiple of 16. At 16 just one condition remains.


```math
8(x,u)^2\in\mathbb Z
          \qquad\text{for every shortest lattice vector }x .
```

The shortest shell generates the lattice and determines every quadratic form by its values. For the second assertion, average the square of the form using the spherical four-design property. For the first see the coordinate argument below. Thus $`8uu^t`$ has rational entries in a lattice basis. Indeed the evaluations form a rational linear system of full column rank, and the inverse Gram matrix is rational. Its image is a rational line.

Take a primitive vector $`a`$ along it. The integers $`(a,x)`$ on the shell have gcd one by generation and unimodularity. Consequently $`a^2`$ divides eight. The only possibilities are **four and eight**, and both work. They even return the whole theory at sixteen by the same oscillator formula, although only the first level was tested.

## Why the two halfway answers differ

Let $`z`$ be the defining sign. It is positive on the inherited states and negative on the twisted states. On either kind of line all twisted states have acquired a minus sign at time eight.

For $`a^2=4`$ every inherited state has returned. The halfway operator is exactly $`z`$. Its trace on $`B`$ is


```math
300+98280-98304=276 .
```

For $`a^2=8`$ a momentum $`x`$ instead gets the factor $`(-1)^{(a,x)}`$. Let $`t`$ be either lift of that lattice character in the extraspecial group at $`z`$. The classical frame description gives commuting conjugate signs $`z,t,zt`$. See the [description of the triples](HairTriangles.md) and the [alternative conjugacy argument](HairExchange.md).

On their common fixed space all three signs are positive. On each other joint space precisely one is positive. Hence the halfway matrix is


```math
D=2P-I=\tfrac12(z+t+zt-I),\qquad
        P=\tfrac14(I+z+t+zt).
```


Indeed on inherited states this is $`t`$, and on twisted states it is negative throughout. Its trace is $`-98028`$. This also explains the failure of multiplication. Take states in two distinct nontrivial joint characters. A nonzero product coefficient has the third nontrivial character. Negating both inputs preserves that coefficient, while $`D`$ negates it. One can see a failure even for multiplication on $`B`$. Pick a shortest momentum $`x`$ pairing oddly with $`a`$, and a twisted state with its half-mode transverse to $`x`$. Their product is nonzero. In the standard twisted lattice field the transverse oscillator commutes through both exponentials. The coefficient at $`z^{-2}`$ on the twisted ground space is a nonzero multiple of the invertible lift of $`x`$. The inversion partner gives the same integral coefficient by twisted monodromy. The halfway matrix negates both inputs and their twisted product. For a different proof on the full VOA see [the period argument](HairReturns.md).

Thus the intermediate transformation distinguishes the common fixed space of a four-group. **Why are there exactly three answers to the pointwise test?**

Suppose a positive sign $`s`$ fixes that space. It fixes all 300 oscillator pairs. In particular it fixes the stress of a shortest line, hence commutes with its time-eight operator $`z`$. This holds on $`B`$, which is faithful. Now use the usual Leech centralizer. Modulo its extraspecial group the action on oscillator pairs is the faithful action of $`Co_1`$ on symmetric squares. Thus $`s`$ belongs to the extraspecial group. On inherited momenta it acts by a binary lattice character.

The fixed space includes all shortest momentum pairs with $`(a,x)`$ even. These vectors generate the index-two sublattice cut out by that parity. Consequently the character is either trivial or the one belonging to $`a`$. Its lifts are exactly $`1,z,t,zt`$. Removing the identity leaves the stated three.

Here is the lattice detail. Use [Leech coordinates](https://webspace.maths.qmul.ac.uk/r.a.wilson/FSG/notes5.pdf) and frame transitivity (§§5.3.1–2), with all vectors divided by $`\sqrt8`$. Take $`a=(8,0,\ldots,0)/\sqrt8`$. Even pairing means even coordinates. Before the common division by $`\sqrt8`$, write such a vector as $`2b`$. The residue of $`b`$ modulo two is in the extended Golay code, and its coordinate sum is zero modulo four. Short vectors of type $`(\pm4,\pm4,0^{22})`$ generate the kernel of this code map. Vectors with eight entries equal to two lift the octads. The octads span since one can take five positions in any nonempty codeword and add the octad through them to reduce its weight. Finally any odd shortest vector generates the other coset. This also proves the full shell generation used above.

## What the result explains

Every sign occurs, by taking a shortest direction in its own Leech presentation. Every singular four-group at that sign occurs, by taking a norm-eight frame there. Conversely those are exactly the triples just obtained. For the precise source match see [the presentation check](HairTripleReview.md). In particular [Dietrich, Lee, Pisani and Popiel, Proposition 3.3](https://users.monash.edu/~heikod/files/monster_subs_const.pdf#page=13) identify the conjugacy orbit and the mutual two-core conditions. The presentation theorem, also stated by [Ivanov, Lemma 3.9](https://old.math.nsc.ru/conference/g2/g2s2/exptext/A.%20A.%20Ivanov-%281999%29-Y-groups%20via%20transitive%20extension.pdf#page=22), now gives the assertion.

There is an even shorter rule if only the presentation matters. Impose the product relation whenever three positive answers sum to $`I+2D`$ for some negative answer. All the required triples occur by the formula for $`D`$. Every relation imposed holds. Indeed on the positive space of $`D`$ each of the three involutions must fix every vector by equality in the norm bound. On its orthogonal complement the three positive projections sum to the identity, hence are pairwise orthogonal. The product is therefore one on both spaces. This proof of the presentation avoids having to show that no other sign fixes the common space.

The same time evolution therefore supplies the individual symmetries and the relations among them. The essential distinction is whether any inherited momentum has odd pairing at halfway. The failure in the second case specifies the common invariant states.

The remaining existence question comes earlier. Why should even one such partial energy occur in a smallest current-free theory? The [thermal calculation](HairWarmLines.md) gives a sufficient growth condition and a caution about hard cutoffs. Deriving such a condition from an independent physical principle remains open.
