# What a first difference at genus 19 would have to look like

[The proposed comparison through genus 18](Genus18.md) · [Exact arithmetic](check_pencils.py) · [Classical investigation](../README.md)

**Later development.** The [proposed proof in genus 19](Genus19Proof.md) treats all seven identities together and does not require this reduction.

**A further proposal for independent review.** This note is optional. The genus-18 argument does not use it. The [next note](TwoMoreHandles.md) continues to seventeen orders, and the [last note](SevenTests.md) proposes a list of seven possible first coefficients. The result below does not prove agreement in genus 19.

## The proposed restriction

Let a nonzero section of $12\lambda$ in genus 19 vanish to order at least two on the nonseparating boundary. At a general irreducible curve with fifteen nodes, order the nodes and use local smoothing coordinates $q_1,\ldots,q_{15}$. We propose that the coefficient of

```math
q_1^2q_2^2\cdots q_{15}^2
```

is generically nonzero. A first difference from Moonshine would be such a section, by [Carpi–Codogni, §§8–9](https://arxiv.org/pdf/2605.26972#page=46). The normalization here is a **genus-four curve with thirty marked points**. Thus the test asks about a much lower genus, at the cost of many insertions. In a common sewing frame the term uses fifteen pairs of weight-two states, contracted with the inverse form of each theory separately. One can work near a further degeneration to the full sewing chart in Theorem 8.1, keeping the four other handle parameters variable. The geometric statement about the coefficient does not require an identification of states in the two theories.

## Two kinds of collision

Use the successive orders $m_1\le m_2\le\cdots$ from [the divisor argument](Genus18.md#2-trading-handles-for-marks). Locally these are obtained by dividing by the actual power of the chosen smoothing parameter, restricting to that branch and repeating. The conormal line accounts for the two cotangent powers. On a normal crossings chart the other local factors survive the division. This is also why, if all fifteen orders equal two, the joint coefficient above is generically nonzero. The initial section is divisible by the product of the fifteen squares and its quotient is nonzero at the generic point of the stratum. The two branches of a chosen node will be called a pair.

A collision of two marks creates a rational tail. What happens to its attaching node when all the original pairs are glued?

* For marks from **different pairs**, the node becomes nonseparating. The original vanishing is at least two.
* For **the two marks of one pair**, the tail becomes a nodal genus-one curve attached at one point. The original vanishing there is at least twelve.

For the second assertion, remove the exact order $b_1$ of the elliptic-tail divisor from the zero divisor as well as the initial order $m_1$ of the nonseparating divisor. Test the remainder on a varying elliptic tail attached to a general pointed genus-18 curve. The family avoids containment by the choice of the exact order. In units of its Hodge degree the nonseparating intersection is 12 and the elliptic-tail self-intersection is $-1$. Hence

```math
0\le12-12m_1+b_1,\qquad b_1\ge12m_1-12\ge12.
```

This is the elliptic-tail inequality of [Farkas–Popa, Theorem 1.1(c)](https://arxiv.org/pdf/math/0305112#page=2).

For either collision take a local chart at the generic point of that tail after gluing. Its attaching parameter is distinct from all the parameters being divided out. A factor in that parameter of order two or twelve remains at every step, since these are independent local coordinates. Thus we may subtract the indicated collision divisors from the effective class in the genus-18 argument. They are counted **once**, with the indicated multiplicities. The numerical arguments use the stack before any quotient by permutations of marks.

When both marks have weight two, each collision increases the cotangent part of the degree by four. The net cost is $4-2=2$ for different pairs and $4-12=-8$ within a pair. The second number motivates the choice of moving marks below.

## Step 1. Eight handles, genus 11

Use the genus-11 K3 pencil from [the previous note](Genus18.md#3-genera-13-through-16), fixing ten marks and moving six independently on general hyperplane sections. Each moving curve has degree 20 over the pencil, self-intersection 20 and canonical intersection zero on the K3. Its normalized cotangent degree is $2+5/20$. We can ignore all extra boundary zeros for this step. With $M=m_9$ the upper bound is

```math
0\le144+\left(10+6(2+5/20)-84\right)M.
```

It is negative at $M=3$ and decreasing. Hence the first nine orders equal two.

## Step 2. Use plane lines to carry pairs of marks

For $h=6,5$ a general genus-$h$ curve can be taken in $|{-2K_S}|$ on a del Pezzo surface $S$ of degree $h-1$. In genus six this is the [quintic del Pezzo model](https://msp.org/ant/2014/8-5/ant-v8-n5-p03-s.pdf#page=2). In genus five take a [canonical intersection of three quadrics](https://arxiv.org/pdf/1302.4804#page=1) and let two general members of the net define the surface. Blow down to the plane, with four or five general centers respectively.

Take a general Lefschetz pencil of these curves. General singular members are irreducible. Indeed if $A+B=-2K_S$ were a reducible one-node member, choose $a=(-K_S)A\le h-1$. Then $A^2=2a-1$, contradicting $(h-1)A^2\le a^2$ by Hodge index. The pencil has $4(h-1)$ base points. Counting Euler numbers and using $\ell=\chi(\mathcal O_S)+h-1$ gives

| Genus | Hodge degree | Nonseparating degree | Fixed marks used | Moving pairs |
|---|---:|---:|---:|---:|
| 6 | 6 | 47 | 14 | 6 |
| 5 | 5 | 40 | 10 | 9 |

The fixed marks are general by the same incidence argument as for the K3 pencil. Here restriction to a smooth member is the full bicanonical system by adjunction and regularity of the surface. Its projective dimension is $3h-4$, enough for the indicated marks.

For **each moving pair** use one independent general plane line. Its pullback meets a pencil member in six points. Choose two different points in order on a general fiber and take the normalized closure of this ordered cover, omitting the diagonal component. Its degree is $6\cdot5=30$. Take the fiber product of the covers for the separate pairs. All degrees below are divided by its total degree.

* **Generality.** Two general points of the curve project to distinct points determining a unique plane line. The tuple of lines therefore varies over a parameter space of the same dimension as the moving tuples, and a general tuple of points is obtained. More precisely, on a general fixed smooth fiber the bad tuples in the open set with distinct projected points have strictly smaller dimension, so their images miss general line choices. General lines avoid the exceptional images and fixed marks. This allows degrees to be added over all components of the cover.
* **Transversality.** Restriction to a general plane line gives the full sextic system. Cubics through the centers already restrict to all cubics on the line, since one can correct a lift by the line times a conic with prescribed values at the centers. Products give sextics. Thus a general pencil restricts to a simply branched degree-six map of the line. Choose lines successively, avoiding nodes and base points, with branch values disjoint from the finitely many old exceptional values. At a general intersection with an earlier line both are transverse to the fiber there. Varying a line through that point avoids other tangencies on that fiber. Triple collisions and collisions at ramification values are avoided.
* **Before collisions.** Each moving mark has degree $2-3/6=3/2$ from the relative canonical class. Each fixed mark has degree one.
* **Within one pair.** Riemann–Hurwitz gives ten simple branch points. Locally the two different sheets are $u$ and $-u$ over $t=u^2$. They meet transversely once on the ordered cover. The normalized collision degree is $10/30=1/3$ per pair.
* **Between two pairs.** The lines intersect once. For two specified labels there are five choices of partner on each line. The normalized collision degree is $25/30^2=1/36$ per unordered choice of two labels from different pairs.

The collisions add separating rational tails before gluing. The normalized Hodge and nonseparating degrees of the test pencil are unchanged. While taking degrees we use the entire finite cover, with the usual stable replacement at a collision.

## Step 3. Thirteen handles, genus 6

Now $M=m_{14}$. There are 26 marks. Move the first six pairs, already of weight two, and fix the other seven. Among the fixed marks six have weight two from pairs seven through nine. Each of the remaining eight has weight at most $M$. There are six collisions of pair type to count with degree $1/3$ each and $\binom{12}{2}-6=60$ cross choices of degree $1/36$ each. Thus

```math
0\le 72+12+8M+36-8\cdot6/3+2\cdot60/36-47M.
```

At $M=3$ this is $-29/3$. Hence $m_{14}=2$.

## Step 4. Fourteen handles, genus 5

All 28 marks now have weight two. With ten fixed marks and nine moving pairs the bound is

```math
0\le60+20+54-8\cdot9/3+2\cdot144/36-40m_{15}.
```

At $m_{15}=3$ the right side is $-2$. Thus $m_{15}=2$, which proves the proposed restriction.

## Where this stops

The analogous genus-four pencil does not finish the induction. Take a curve of bidegree $(3,3)$ on the quadric, 14 fixed marks and eight moving pairs. Use independent $(1,1)$ curves through one common unmarked base point. After its blowup they have degree five over the pencil, self-intersection one and canonical intersection $-3$. The same arithmetic at $m_{16}=3$ gives

```math
48+28+32\cdot(7/5)-8\cdot8\cdot(2/5)+2\cdot112/25-34\cdot3
=54/25>0.
```

This is a failed numerical test. It supplies no example of a nonzero difference. The [next calculation](TwoMoreHandles.md) goes further by first changing the number of marked points. The open question is whether a genus-four coefficient with those thirty weight-two insertions can satisfy the sewing identities and still be nonzero. In particular the calculation does not reduce the whole question to an ordinary trivalent graph invariant.

**Review priorities.** Check the order at the elliptic tail on stack charts, the simultaneous generality of the fixed points and line pairs, and the factor of one at each branch collision on the ordered cover. The genus-five margin is small. [Arithmetic only](check_pencils.py) · [Reuse terms](../../LICENSING.md)
