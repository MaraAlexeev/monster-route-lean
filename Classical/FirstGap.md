# How many directions must a sign reverse?

[Research guide](Discoveries.md) · [The earlier one-round test](AllSizes.md) · [Technical index](Notes/README.md)

**13 December 2026 · AI-generated classical arguments for human review**

Suppose a sign change preserves multiplication. How small can its negative space be? Under the [positive primary table and mixed trace identities](Notes/SharpSign.md#1-statement), our proposed answer is **96,256**. Equality singles out the Ising signs. The known Moonshine example attains the minimum. Whether every table under consideration admits any sign at all remains open.

## A gap above the minimum

On the 196,883-dimensional primary space, let $W$ be the space reversed by a nonidentity sign, and $D$ its orthogonal complement. With $r=\dim W$ and any orthonormal basis $w_i$ of $W$, form

$$
\bar s=\frac1r\sum_i w_i*w_i.
$$

Every square is in $D$ since changing both factors' signs preserves their product. There are two alternatives.

| Dimension of $W$ | Length of the mean square | Conclusion |
|---|---|---|
| 96,256 | $1/\sqrt{564}$ | The sign comes from a charge-$1/2$ Ising axis. |
| 97,328 to 98,491 | Less than $1/120$ | Further restrictions apply. If the mean vanishes, only 97,740 and 98,304 survive these tests. |

The [rank proof](Notes/SignRank.md) uses the same operator on symmetric matrices twice, first on the projector onto $W$, then on its comparison with the line of the mean. When the mean is large enough, multiplication by its direction has to be scalar on $W$. The [scalar-action argument](Notes/OneMissing.md#5-a-consequence-for-arbitrary-subalgebras) then recovers an axis. A [fifth-trace identity](Notes/SignBias.md) improves the bound on the small mean. These are necessary conditions. The arithmetic leaves 97,740 undecided even with zero mean.

## Two searches for a first symmetry

**For any sign**, look for a symmetric matrix $Q$ satisfying

$$
Q(x*y)=Q((Qx)*y+x*(Qy)).
$$

Zero and half the identity always solve it. The [third solution argument](Notes/ThirdSolution.md) proposes that every other complex solution is a real orthogonal projection onto the negative space of a sign. In particular any third solution has rank at least 96,256. We also find that these roots are isolated and simple. The question is whether the affine coordinate ring can have dimension only two under the full hypotheses.

**For an Ising sign**, start with an arbitrary complex vector $v$. Take the span of all $v*x-x$ and close it under multiplication. The [complex subalgebra argument](Notes/ComplexSearch.md) gives exactly two possible dimensions, 196,883 and 100,627. In the second case $v=48e-\omega$ for a real Ising axis $e$. No real extremum is needed at the start. This test allows repeated products. With real stationary inputs the [previous result](Notes/OneMissing.md) uses only one round.

## What a proposed solution must avoid

* [A single cyclic example](Notes/ThirdSolution.md#3-what-goes-wrong-with-three-shortcuts) has the full dimension and first two trace identities. It makes every one-ended diagram through 16,406 vertices vanish, yet the only solutions are the two constant ones. It violates the fourth trace.
* A [charge-two spectrum](AxisMoments/MixedMaximum.md) passed the earlier mixed and thermal checks. The [new exclusion](AxisMoments/ChargeTwo.md) forces the mean square of some orthonormal family to have length above 1.70 and below 1.69. Thus no multiplication realizes **that particular spectrum**, even at a saddle. Other spectra at charge two remain possible as far as this argument goes.
* In the separate [geometric test](Notes/Hyperelliptic.md#6-a-collision-criterion), one identity $A^s\in E_{s-1}$ for $2\le s\le9$ would have sufficed for vanishing in every genus. We now propose that all eight identities fail even at the Moonshine reference. This rules out that method of proving vanishing. It leaves vanishing itself open.

## Reading the geometric obstruction

1. [The first four powers](Notes/LowPowers.md) replace unrestricted matched insertions on two spheres by pairs of exchange fields. Antisymmetry forces a Vandermonde factor. Its degree bounds the number of pairs even if the original expression is arbitrarily long.
2. [The scalar products](Notes/GramReduction.md) are universal in the required range. A finite relation in a candidate would transfer to the compact reference by pairing its residual with the conjugate combination.
3. [The two-pair calculation](Notes/TwoPairs.md) explains how zero modes act on independent pairs of primaries. [Explicit Leech vectors](Notes/LeechProbes.md) distinguish the remaining terms through the eighth power.
4. [At the ninth power](Notes/SixthOrder.md), six exchange fields can contribute one more direction modulo translations. An explicit pair of weights 8 and 10 detects it with normalized sixth coefficient $-75/1048576$. It annihilates the earlier terms.
5. [How long scalar agreement lasts](Notes/Delay.md) explains why the first ambiguity in total degree at twenty stress differences also disappears. Under the proposed unmarked agreement through genus 19, scalar agreement would extend through 87 differences. A prescribed primary at the output is a different question.

## Reproduce the arithmetic

From the repository root, with Python 3.9 or later and assertions enabled, run

~~~sh
python3 -B Classical/Notes/check_complex.py
python3 -B Classical/Notes/check_sign_rank.py
python3 -B Classical/Notes/check_sign_bias.py
python3 -B Classical/AxisMoments/check_charge_two.py
python3 -B Classical/Notes/check_primary_counts.py
python3 -B Classical/Notes/split_test.py
python3 -B Classical/Notes/check_leech_probes.py
python3 -B Classical/Notes/six_test.py
~~~

These scripts test the stated arithmetic, including a rational dual certificate, a modular nonvanishing test and exact interpolation. Independent AI reviewers examined the main arguments. Human checks of the spectral comparison, complex degenerations, exchange-field replacement and twisted signs would be particularly helpful. These arguments are separate from the Lean theorem.
