# Seven possible first coefficients in genus 19

[Comparison through genus 18](Genus18.md) · [The first fifteen orders](Genus19.md) · [Orders sixteen and seventeen](TwoMoreHandles.md) · [Arithmetic](check_pencils.py)

**Earlier reduction for review.** The [new proposed proof in genus 19](Genus19Proof.md) would imply all seven identities simultaneously. It bypasses the reduction below. Both arguments are AI-generated and await independent human review.

## A finite target

Use the channel with 19 pairs of marked points on a sphere and 19 sewing parameters. Suppose all partition data through genus 18 agree. Under the hypotheses of [the comparison](Genus18.md), the proposed test for agreement at genus 19 is to compare the coefficients of

```math
q_1^2\cdots q_{17}^2 q_{18}^a q_{19}^b,\qquad
(a,b)\in\{(2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(3,5)\}.
```

Each comparison is an identity in the **positions of the 38 marks**, with the two states at each pair contracted against the inverse form at the indicated weight. Seven numerical evaluations would not suffice. One may use [Carpi–Codogni, Definition 3.2 and Theorem 8.1](https://arxiv.org/pdf/2605.26972#page=17) for the formal series and common local normalization.

Indeed, if the difference were nonzero, successively take its first nonzero coefficient in the prescribed order of parameters. The geometric orders $m_i$ are precisely these generic successive orders. At each step the remaining marked boundary chart is a deformation chart of the lower-genus normalization. A generically nonzero section cannot vanish identically in its entire formal neighborhood there. Multiplication by a common unit has no effect on the first multi-index in this order. The preceding two notes propose that $m_1,\ldots,m_{17}$ must all be two. Here we bound the final two orders.

## The genus-two step

We have 34 marks on a genus-two curve. Assume $m_{18}\ge4$. Use the same [operation of fusing marks](TwoMoreHandles.md#changing-the-number-of-marks-without-changing-genus) from different intact pairs whenever the collision order is exactly two.

Use plane quartics with one fixed ordinary double point and blow it up. A general genus-two curve has this model. A general degree-four line bundle $L$ has three sections and no base points. Two points, counted with multiplicities, fail to be separated exactly when their sum represents $L-K_C$, by Riemann–Roch. For general $L$ this is one reduced pair. The map is birational and its quartic image has arithmetic genus three, leaving precisely one ordinary node.

On the blown-up plane the member class is $4H-2E$ in the pullback line and exceptional classes. Its square is 12. The system is very ample (twice the cubic scroll polarization $2H-E$). A general pencil has only irreducible one-node singular members. To check irreducibility, write the classes as $aH-bE$ and $(4-a)H-(2-b)E$. If one is exceptional, its intersection with the remainder is three. Otherwise for $1\le a\le3$ the intersection is $a(4-a)-b(2-b)\ge2$.

The pencil gives $\ell=2$ and $\delta=4+12+4=20$. Its restriction series on a smooth fiber is complete of degree 12 and projective dimension ten, allowing ten general base marks. Use plane lines away from the blown-up point for ordered moving pairs, with the same costs as for quartics in [the genus-three step](TwoMoreHandles.md#genus-three). Restriction to a line is onto, since a lift of any quartic on the line can be corrected by the line times a cubic prescribing the first jet at the double point.

After four disjoint fusions there are 30 marks. Fix ten, move the nine intact pairs and one pair of surviving marks with collision order at least ten. The upper bound before subtracting $4\cdot20$ is

```math
24+20+9+2+2\cdot180/16=155/2<80.
```

Descend through three, two, one and zero fusions. At each stage every cross collision among intact pairs has order at least three since the next fusion is impossible. With $p=11,11,12,12$ intact moving pairs respectively, the costs $24+2(34-t-2p)+p+2p(p-1)/16$ are $66.75,68.75,70.5,72.5$. Thus $m_{18}\le3$. At order three the last bound would have to be less than 60. This calculation leaves that possibility open.

## The genus-one step

There are now 36 marks. Call the first 17 pairs ordinary and distinguish the last pair. Each ordinary mark has weight two and each distinguished mark has weight at most three.

Take one mark as the origin. On the smooth locus of the universal elliptic curve the cotangent lines identify with the Hodge line by translation. Use the same identification at the smooth points of the nodal cubic by its group law. Divide the coefficient by the modular discriminant to power $m_{19}$. On the product of 35 copies of the smooth part of the universal curve over the compactified one-pointed elliptic stack this gives a meromorphic section of Hodge weight

```math
W=12+2\sum_{i=1}^{18}m_i-12m_{19}\le86-12m_{19}.
```

The only possible poles are on diagonals, including those where a mark meets the chosen origin. The generic nodal fiber with distinct marks has no pole by the definition of $m_{19}$ and the simple zero of the discriminant. The product is smooth with irreducible cusp fiber. Regularity at generic codimension-one points controls extension across higher codimension. For the discriminant and the Hodge line see [Hain, p. 32](https://arxiv.org/pdf/0812.1803#page=32) and [Theorem 5.15 and Proposition 5.16](https://arxiv.org/pdf/0812.1803#page=51). For the cotangent classes see [Arbarello–Cornalba, §1](https://arxiv.org/pdf/math/9803001#page=4).

On a diagonal where two marks of weights $a,b$ coalesce, the order in this product is the stable rational-tail order **minus** $a+b$. Indeed in the stable replacement the two cotangent lines each gain the exceptional divisor, as is also seen by rescaling the separation coordinate on the new tail. Thus the diagonal of each ordinary pair has a zero of order at least eight. Every other diagonal has pole order at most $2+e_i+e_j$, where $e_i$ is one on a distinguished mark and zero otherwise. This uses the vanishing bounds at [the two kinds of collision](Genus19.md#two-kinds-of-collision). They survive the later extractions by independent smoothing parameters.

### Eliminating poles

Whenever there is a pole of order $l>0$ on a diagonal, take its leading coefficient. This merges two marks and lowers the Hodge weight by $l$ since the normal line of the diagonal is the tangent line of the elliptic curve. The result is nonzero and still has no generic cusp pole. Locally cancel the actual power of that diagonal equation and restrict. All other diagonal orders give lower bounds on the restricted orders by addition. More explicitly, in a local trivialization write the section as $h\prod d_{ij}^{\nu_{ij}}$ with $h$ regular and each $d_{ij}$ a local diagonal equation. Remove the factor for the chosen pair, say 1 and 2. On restriction, $d_{1j}$ and $d_{2j}$ induce the same reduced diagonal with multiplicity one, and the other diagonals are unchanged. A new factor from $h$ can only increase a vanishing order. See the Stacks Project on [regular local rings](https://stacks.math.columbia.edu/tag/0AG0) and [the diagonal conormal](https://stacks.math.columbia.edu/tag/08S2).

At termination the section is regular over every smooth elliptic fiber, hence constant on the product of that compact curve with itself. It descends to a nonzero modular form holomorphic at the cusp. For example evaluate at all remaining marks equal to the origin after the poles have been removed. Its weight is nonnegative. No terminal diagonal can have a forced positive order. If there were no poles initially the ordinary pair zeros would already contradict constancy.

Suppose $m_{19}\ge6$. Then $W\le14$. Begin with a pole of maximum order $L$. Each merge costs at least one in weight, so the number $t$ of merges is at most 14, or at most 13 if $L\ge2$.

### Counting the necessary merges

The terminal marks correspond to clusters of original marks. A cluster of size $a$ required $a-1$ merges. For two distinct clusters the final order on their diagonal is at least the sum of the initial orders between them, by the local factorization above. Two endpoints of one ordinary pair can never form a cluster of size two by themselves, since their original diagonal was a zero. It stays a zero until one of them is merged with another mark.

**If $L=1$**, take any ordinary pair with endpoints in distinct clusters of sizes $a,b$. One cross order is at least eight, and the other $ab-1$ are at least $-1$. Thus $9-ab\le0$. For endpoints in the same cluster set $a=b$. Here also $ab\ge9$ since its size is at least three.

Assign each mark in a size-$a$ cluster the cost $1-1/a$. The sum over all marks is exactly $t$. For $a,b\ge1$, the inequality $(a-1)(b-1)\ge0$ gives

```math
(1-1/a)+(1-1/b)\ge1-1/(ab).
```

Each of the 17 ordinary pairs therefore costs at least $8/9$, forcing $t\ge16$, impossible.

**If $L\ge2$**, write $u=a+e_A/2$ for a cluster of size $a$ containing $e_A$ distinguished marks. Define $v=b+e_B/2$ for the other cluster. For an ordinary pair split between these clusters the sum of the cross orders is at least

```math
10-2ab-be_A-ae_B\ \ge\ 10-2uv.
```

This uses the general pole bound above and replaces one possible order $-2$ by the actual order at least eight. Thus $uv\ge5$, also valid when both endpoints are in one cluster of size at least three. Give each ordinary mark in the first cluster cost $1-1/u$, and give distinguished marks zero cost. The total cost of its marks is at most $a-1$. For a cluster with a distinguished mark there are at most $a-1$ ordinary marks, each costing less than one. For an all-ordinary cluster the cost is exactly $a-1$. Each ordinary pair costs at least $4/5$. Hence $t\ge14$, contradicting $t\le13$.

This excludes $m_{19}\ge6$. Together with monotonicity it gives the seven listed possibilities.

## What would make this useful?

A counterexample to any step of the reduction would help narrow the claim. In particular, check the normal-line sign, cusp extension when several marks coincide, and the additivity of lower bounds under a sequence of pole extractions. An independent way to check the new proposal would be to derive the seven identities from lower-genus sewing and weight-two products, or identify the first genuinely independent invariant. The count alone does not decide any of the seven identities.

[Reuse terms](../../LICENSING.md)
