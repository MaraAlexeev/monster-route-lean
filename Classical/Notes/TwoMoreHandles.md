# Two more handles in the genus-19 test

[Previous fifteen orders](Genus19.md) · [Comparison through genus 18](Genus18.md) · [Arithmetic](check_pencils.py)

**Later development.** The [proposed proof in genus 19](Genus19Proof.md) treats all seven identities together and does not require this reduction.

**Further AI-generated argument for review.** This is the most tentative part of the geometric calculation. It is logically separate from the genus-18 result. The goal is to force $m_{16}=m_{17}=2$ in the notation of the [previous argument](Genus19.md). It would leave a genus-two coefficient with 34 marked points. It would still allow a difference in genus 19.

## Changing the number of marks without changing genus

Suppose we have extracted order two at $19-h$ nonseparating nodes. On the remaining space with $n=2(19-h)$ marks the nonzero coefficient is a section of

```math
12\lambda+2\sum_{i=1}^n\psi_i.
```

For this argument we retain the zeros of the section, recording their orders separately. Assume for a contradiction that the next nonseparating order is at least three. A collision of the two ends of one handle has order at least twelve, and a collision between different pairs has order at least two.

If two marks from different intact pairs collide with **exact order two**, extract the leading coefficient on that rational-tail divisor. On the tail the two old cotangent classes are zero since the three-pointed rational curve has no moduli. The conormal line contributes twice the cotangent class at the attaching point on the main curve. Thus we again have a nonzero section of the displayed form, now with **one fewer mark**. Call this a fusion of marks. We only use disjoint pairs of original handles at successive fusions.

The resulting divisor is generically evaluated on a smooth main component. At a general point of its nonseparating boundary, or of a collision between two untouched marks, the smoothing parameter is independent of the parameter divided out. Hence the order at the nonseparating boundary remains at least three, and the bounds for the untouched marks persist. These arguments use ordinary local charts on the stack, or equivalently the separating gluing formulas in [Arbarello–Cornalba, Lemma 1.4](https://arxiv.org/pdf/math/9803001#page=5).

Here is how to use the operation. If no section after $t+1$ such fusions is possible, then **all** cross collisions among intact pairs after $t$ fusions have order at least three. Otherwise one more extraction would be possible. That extra order reduces the cost of each cross collision from two to one in the pencil test.

## Genus four

A general genus-four canonical curve is a $(3,3)$ curve on a smooth quadric. Use a Lefschetz pencil, with at most 14 specified base marks. Restriction of the surface system to a member is the complete $|3K_C|$ of dimension 14, so the previous incidence proof applies. The pencil has Hodge degree four and nonseparating degree $4+18+12=34$. Reducible one-node fibers are impossible by the bidegrees.

Choose a further, unmarked base point. Use $(1,1)$ curves through it, one for each moving pair, as in the [last calculation in the preceding note](Genus19.md#where-this-stops). Blowing up that point gives a plane model by the system of these curves. The strict transforms correspond to lines, and the pencil to plane quintics with two assigned double points. Thus two general marks determine a unique member of the moving system. The general simple branching assertion follows also by restricting $(3,3)$ sections to a smooth $(1,1)$ curve, which gives the full sextic series, then imposing the one base point. The incidence of pencils through a varying base point is a Grassmann bundle over the quadric, so a general marked choice has these open properties.

There are $30-t$ marks after $t$ fusions, including $15-2t$ intact pairs. Move eight intact pairs and fix the rest. Their degrees are $d=5$, normalized cotangent degree $7/5$ before collisions, within-pair collision $2/5$, and cross collision $1/25$. Each moving pair therefore costs at most $4(7/5)-8(2/5)=12/5$. There are $2\cdot8\cdot7=112$ cross choices.

Let $c$ denote the cost per unit cross collision. Read the following table downwards. The right column is an upper bound on the degree of an effective divisor, after subtracting three times the nonseparating boundary. It is $48+2(14-t)+8(12/5)+112c/25-102$.

| Fusions $t$ | Fixed marks | Cost $c$ | Upper bound |
|---|---:|---:|---:|
| 2 | 12 | 2 | −46/25 |
| 1 | 13 | 1 | −108/25 |
| 0 | 14 | 1 | −58/25 |

The first row excludes two fusions. The second then excludes one. The last contradicts the initial hypothesis. This forces $m_{16}=2$.

## A collision with order at least ten

One fusion uses two handles. On the fully glued curve there is now a rational component attached by three edges to the main component. Two edges are the old handles, and the third is the attaching edge $e$ produced by the fusion. Consider the two surviving endpoints of the old edges on the main component. We claim their collision has order at least ten. This particular estimate will be needed once.

At the collision a second rational component appears, attached to the main component by an edge $f$. The two rational components are joined to one another by the two old edges. Draw the three components as follows.

```text
                     old edge
                  +------------+
                  |            |
main ----- e ---- A            B ---- f ----- same main component
                  |            |
                  +------------+
                     old edge
```

Extract the order-two coefficient of $e$ **first** in the original genus-19 section. This is allowed since $e$ is nonseparating. Every node at which we extract a coefficient is nonseparating in the original graph. The node $f$ is also nonseparating at first and becomes separating when we cut $e$. The initial section is divisible by the product of their squared local parameters. The joint degree-two extraction at those nodes can therefore be taken in any order.

After cutting $e$, smooth the two old edges and all other nodes except $f$. The two rational components joined by two edges have arithmetic genus one. The result at $f$ is an elliptic tail containing one of the two marks from $e$. The other is on the main component. The coefficient after cutting $e$ has class $12\lambda+2\psi_1+2\psi_2$ and still vanishes to order at least two on the nonseparating boundary.

Let $a$ be its actual order along this marked elliptic-tail divisor. Divide out the order and restrict. Fix a general other component. On the varying two-pointed elliptic curve we get a generically nonzero coefficient of class $12\lambda+2\psi_{\rm mark}+a\psi_{\rm attach}$ with nonseparating order at least two. A general plane cubic pencil with two base marks has respective degrees $1,1,1$ for these classes and 12 for the nonseparating boundary. Such pencils cover the two-pointed space by taking a plane cubic model and a second cubic through the two points. Thus

```math
0\le12+2+a-2\cdot12,\qquad a\ge10.
```

On the original chart after the $e$ extraction, the factor of order ten in the parameter of $f$ persists at the stratum with the two old nodes. Taking the other degree-two coefficients preserves it. This proves the claimed bound at the collision of the two surviving marks. Extra disjoint fusions leave the argument unchanged. This change of extraction order is a key point for independent review.

## Genus three

Now assume $m_{17}\ge3$. A general genus-three curve is a plane quartic. Use a pencil of quartics with up to 13 fixed marks, since the system restricts to $|4K_C|$ of dimension 13. The Hodge and nonseparating degrees are 3 and $3+16+8=27$. Each independent line carries one ordered pair as in the previous note. The degree is four, the cotangent cost per mark before collisions is $5/4$, the within-pair collision degree is $6/(4\cdot3)=1/2$, and the cross degree is $1/16$.

There are $32-t$ marks after $t$ fusions. With five fusions there remain six intact pairs. Move them and one pair of surviving marks from a fusion. Fix the other thirteen marks. An intact pair costs at most $5-8/2=1$. The surviving pair costs at most $5-(10-4)/2=2$. All 84 cross choices between these seven moving pairs retain order at least two since the marked endpoints used for these collisions are disjoint from those fused. The upper bound before subtracting $3\cdot27$ is

```math
36+26+6+2+2\cdot84/16=161/2<81.
```

This excludes five fusions. Descend as before, moving $p$ intact pairs only. Each cross collision between them has order at least three, since otherwise we could fuse once more. The upper bound before subtracting 81 is now

```math
36+2(32-t-2p)+p+2p(p-1)/16.
```

| Fusions | Moving pairs | Fixed marks | Upper bound |
|---:|---:|---:|---:|
| 4 | 8 | 12 | 75 |
| 3 | 8 | 13 | 77 |
| 2 | 9 | 12 | 78 |
| 1 | 10 | 11 | 317/4 |
| 0 | 12 | 8 | 161/2 |

Every bound is strictly less than 81. This forces $m_{17}=2$.

## What remains

If these steps hold, the product of seventeen squares has a generically nonzero coefficient on the genus-two normalization. This is a restriction on a hypothetical first difference. It gives neither such a difference nor a proof that the coefficient must vanish. The [last two orders](SevenTests.md) can be bounded by a further argument on pointed genus-two and genus-one curves. Smoothing the other nodes in the order-ten argument, the common normalization of coefficients, and coverage of the paired families deserve separate human scrutiny.

[Reuse terms](../../LICENSING.md)
