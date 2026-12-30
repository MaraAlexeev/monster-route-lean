# Ten inputs for the neighboring switches

[Drawing and card rule](TwoDrawings.md) · [Point and translation formulas](FromThreeStrings.md) · [Verification](Forward.py) · [Exact output](Forward.txt)

**A second proof.** [Four dots and the two orders](Cancellation.md) explains the ten comparisons geometrically with checked local data. This earlier proof gives an independent numerical control.

**Proposed computer-assisted theorem.** In the three-string construction, the point switch $V$ commutes with its neighbor $W=TVT^{-1}$. After the local checks below, ten short input vectors suffice for the final comparison. In each case compare the **entire output** in the two orders. There is no claim that ten is minimal.

There are two useful levels of the proof. The first argument takes us from 107 inputs to 27 with one braid and a half-turn. The longer argument replaces another 17 comparisons with structural calculations. It reveals a common reflecting line on eight cards, a pair of Fourier transforms, and the role of the blank card. It still requires computation to check the local data, enumerate orbits, and compare the ten remaining pairs of outputs.

The [two drawings](TwoDrawings.md) explain why a commuting construction of this form has to use this particular translation. The argument below starts with the formulas and never assumes the conclusion of the comparison.

## The short argument

Use right actions over the reals and the original [three families of coordinates](FromThreeStrings.md#make-the-space). Give the short and tensor vectors unit length and symmetric matrices the Frobenius inner product. An off-diagonal unit has squared length two. Both switches are then self-adjoint involutions. Write $K^{\ast}$ for the adjoint in this metric. Measure the discrepancy by

$$
K=VW-WV,\quad K^{\ast}=-K,\quad VK=-KV,\quad WK=-KW.
$$

Say a vector passes if it gives the same result in either order, so $xK=0$. Its images under either point also pass. Choose a line switch $p$ through the first point and missing the second. It braids with $V$ and commutes with $W$. Take the commutator of $VpV=pVp$ with $W$ to obtain

$$
VpK+KpV=pKp .
$$

Thus if $x$ passes and $xp=\pm x$, then $xVp$ passes too.

**Suppose all the short inputs pass.** Each is an eigenvector of $p$. At odd readings the point exchanges short vectors with tensor vectors, up to sign. Following by $p$ toggles one through bit and supplies every even tensor vector as well. No tensor test remains.

At the zero reading $V$ exchanges the difference of two short vectors with a symmetric off-diagonal unit, up to sign. This supplies every off-diagonal input. Hence the image of $K$ lies among the diagonal matrices by skew-adjointness. They are fixed by $V$. But for any diagonal $x$, $xK$ is negated by $V$ by anticommutation, so $xK=0$. This proves the assertion from short inputs alone.

The [nine common symmetries](FromThreeStrings.md#the-decisive-comparison) commute with both points and permute the short inputs up to signs. The half-turn $(x,y)\mapsto(2-x,-y)$ exchanges the two points and negates $K$ by conjugation. It belongs to the already checked affine action. It also permutes short labels up to sign. Closing the 98,280 labels under these ten permutations gives **27 classes**. One complete output comparison per class now suffices.

## The ten remaining inputs

Each class is named by its least short label $(a,b)$ ordered by the integer $a+4096b$. Use the [line numbering](FromThreeStrings.md#one-coefficient-selects-the-sign) to draw any representative.

| First mask | Second mask | Class size |
|---:|---:|---:|
| 6 | 0 | 10,752 |
| 9 | 0 | 21,504 |
| 24 | 0 | 448 |
| 34 | 0 | 3,360 |
| 58 | 0 | 8,960 |
| 2047 | 0 | 7,168 |
| 4091 | 0 | 6,720 |
| 1184 | 2 | 3,360 |
| 16 | 8 | 1,680 |
| 1442 | 9 | 3,584 |

[All ten pass](Forward.txt), using the same signed integer arithmetic as in the [full check](FromThreeStrings.md#run-it). The rest of this note proves why these comparisons, together with the local facts checked in the replay, suffice.

## The first thirteen omitted classes

We can describe any short vector in two frames. In the first we use its ordinary labels. In the second we first apply $T$, so the rule for $W$ in the original frame becomes the rule for $V$ in the new one.

* **Six classes on eight cards.** The classes $(0,2),(0,3),(2320,2),(2320,3),(2320,584),(2320,585)$ are exactly the 120 short vectors of the [eight-card calculation](EightCards.md). With the symmetric matrices on those cards they form a space of dimension 156. The negative spaces of the two reflections split into perpendicular pieces and common lines. This gives commutation there by hand.
* **Seven classes with both readings odd.** These are $(1,0),(3,0),(23,0),(511,0),(827,3),(1207,8),(8,16)$. The [Fourier argument](DoublyOdd.md) handles all 25,600 labels in these classes. The six unchanged bits split the work into four kinds. The local checks identify the short partners of two-term sums and differences. The proof then compares the two routes around one square for each kind.

## Two more classes from the blank card

Set aside $(8,0)$ and $(1768,0)$, and the last two classes $(1256,0)$ and $(72,0)$ treated below. The first two have at least one odd reading and use only the blank card whenever the reading is odd. Both readings of the last two are even. These are checks on labels alone.

It follows that all odd shorts with a nonblank card pass in **each** frame. The braid argument now supplies all tensors with a nonblank card in either frame. The two orthogonal complements inside the tensor space are the bit space tensored with the two respective blank lines. Their intersection is zero because the translation factors on tensors and the absolute overlap of the two unit blank vectors is $3/4$. Hence the nonblank inputs in the two frames together span the entire tensor space. Returning across the odd exchanges supplies all the remaining odd shorts.

## The last two classes

Let $L$ be the image of $K$. It is invariant under both involutions, and is orthogonal to every vector that passes. Its vectors can now have only symmetric coordinates and short coordinates in the two remaining classes. The replay checks that these classes never share a nonzero 64-dimensional block in either frame.

**A strict contraction.** The 2,240 labels of $(1256,0)$ occur in 280 blocks of eight inside the 64-dimensional blocks of $V$. In each, the eight-by-eight principal submatrix has every entry of absolute value $1/8$. Its squared Frobenius norm is one, and a two-by-two minor is nonzero. Its largest singular value is therefore strictly below one. The projection of $L$ to each full 64-dimensional block is $V$-invariant and supported on these eight coordinates. A nonzero vector there would keep its norm under the compression, a contradiction.

**A matching.** The 480 labels of $(72,0)$ split equally between two sets. Labels in $A$ have nonzero reading in the first frame and zero in the second. In $B$ the two roles reverse. The replay verifies two small facts.

1. In each of the 30 relevant blocks for $A$, the compression of $V$ to its eight remaining positions is $hh^{\mathsf T}/8$ with $h$ a vector of eight signs. The same holds for $B$ and $W$. This time the only norm-preserving direction is the line through $h$, with eigenvalue $+1$. Thus $V$ fixes the $A$ component of every vector in $L$, and $W$ fixes the $B$ component.
2. Express each of the 30 sign vectors for $A$ in the second frame. It now lies on short pairs at reading zero. At each pair take the first coefficient minus the second as the corresponding symmetric off-diagonal entry. The resulting matrix $Z$ is a signed matching on sixteen cards, and $RZR^{\mathsf T}$ is diagonal, where $R$ is the normalized card translation.

For example, in the first frame take reading 72 and second entries $0,1,166,167,1060,1061,1154,1155$. The eight signs are all positive. In the second frame the pairs are

~~~text
32   — 128        1024 — 1185       219 — 365        3145 — 3582
56   — 2188       1290 — 3519       448 — 2146       1108 — 3575
~~~

In every pair the two footprints differ by the same mask, 160. A translation by a fixed mask is diagonal in a character basis. This is the reason to look at matchings. The replay checks the diagonal property directly in all 30 cases.

Take $x\in L$ with $xW=-x$. Its $B$ component vanishes by the first fact. Its remaining short component is in $A$. In the second frame the zero-reading formula for $W$ determines the symmetric component uniquely. At each pair with coefficients $a,b$ the negative eigenvector has $b=-a$ and off-diagonal entry $(a-b)/2$. Its diagonal is zero. By the second fact this symmetric component is diagonal back in the first frame. Hence $V$ fixes it and also fixes the $A$ component. So $V$ fixes the negative space of $W$ in $L$ pointwise.

By orthogonality $V$ preserves its complement in $L$ as well. Thus the two switches commute on $L$. This gives $K^2=0$, and skew-adjointness gives $K=0$ on the whole space.

## A sign the six lines cannot choose alone

Leave the translation unchanged. On symmetric matrices negate just the 23 off-diagonal units with one end at the blank card. Let this sign change be $J$, acting trivially on the other two families. Replace the origin switch by $JVJ$ and transport that new switch to the neighbor by the original $T$.

The line and star operators fix the symmetric part. The outside symmetries and the stabilizer of the origin permute the card axes up to signs and fix the blank axis. They therefore commute with $J$. All the old local braids and star identities survive, and the affine action is unchanged. The two drawings also give the same entries, since their successful paths never use the symmetric part. But starting at the symmetric blank diagonal, the coefficient of $d(2320,2)$ is now $1/16$ in the first order and $-5/64$ in the second. [The last check](Forward.py) computes both exactly.

This explains a limitation of any statement about the six lines in isolation. The rule for attaching the symmetric coordinates matters. The [eight-card proof](EightCards.md) explains how the prescribed attachment works.

## Replay

Place [Forward.py](Forward.py), [OddSquares.py](OddSquares.py), [ThreeStringAction.py](ThreeStringAction.py), [OnePoint.py](OnePoint.py), and [ThreeStrings.py](ThreeStrings.py) together. Use Python 3.10 or newer with NumPy.

~~~sh
python3 -B Forward.py
~~~

The [transcript](Forward.txt) separates the local checks from the final ten comparisons. For a direct test independent of the new reductions, run the [original full replay](FromThreeStrings.md#run-it). The [current question](../NextStep.md#the-next-experiment) is how to derive the local coordinates by hand.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
