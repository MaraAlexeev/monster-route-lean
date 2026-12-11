# Can two such theories differ before genus 19?

[Classical investigation](../README.md) · [The proposed genus-19 proof](Genus19Proof.md) · [Exact arithmetic](check_pencils.py)

**Proposed proof for human review.** This AI-generated research note uses published results on families of algebraic curves. The arithmetic has been checked exactly. The geometric deductions are independent of the repository’s Lean theorem. No claim of priority or of unrestricted Moonshine uniqueness is made.

## The question

Genus counts the handles of a surface. A holomorphic vertex operator algebra assigns partition functions to surfaces of each genus. Take central charge 24 and suppose there are no states of weight one. How many handles would we need before we could possibly distinguish the theory from Moonshine?

**Proposed conclusion.** In the holomorphic setting of [Carpi and Codogni, §§7–9](https://arxiv.org/pdf/2605.26972#page=48), all their normalized partition functions agree with Moonshine through genus 18. In particular this applies to strongly rational holomorphic complex VOAs of CFT type at central charge 24 with $V_1=0$. The argument uses no unitarity assumption.

The main observation is geometric. Pinching one handle lowers the genus by one and leaves two marked points. At the first genus of disagreement the difference vanishes to order at least two when a handle is pinched. We can extract the first nonzero coefficient and pinch again. Each step adds two marked points, but the vanishing order can only increase. We stop at a genus where explicit families of curves are available.

## 1. The statement an algebraic geometer can check independently

Work on the complex Deligne–Mumford stack of stable curves. Write $\lambda$ for the Hodge determinant, $\psi_i$ for the marked cotangent classes and $\Delta$ for the **nonseparating** boundary divisor. Use additive notation for classes.

For $13\le g\le18$, we propose

```math
H^0(\overline{\mathcal M}_g,\,12\lambda-2\Delta)=0.
```

In fact the argument bounds $k/m$ for any nonzero section of $k\lambda$ with positive order $m$ on $\Delta$. Its smallest lower bound in this range is $1747879/290950>6$ in genus 18. It needs no vanishing hypothesis on separating components.

To see why this answers the partition question, use [Carpi–Codogni, Theorem 8.1 and the proof of Corollary 9.1](https://arxiv.org/pdf/2605.26972#page=46). Their argument gives agreement through genus 12. They also record individual slope information in genera 15 and 16. We need a consecutive range. At a first discrepancy, subtract the two sections in their common normalization. The result has class $12\lambda$. At a nonseparating node the constant term vanishes by agreement one genus lower, and the linear term vanishes because $V_1=0$ on both sides. A discrepancy would thus give the forbidden section. Equality of sections gives equality in the sewing coordinates of the paper.

## 2. Trading handles for marks

Here is a proof with effective divisors. It avoids choosing global smoothing coordinates.

Let $F$ be the zero divisor of a nonzero section of $k\lambda$. Remove the actual multiplicity $m_1$ of $\Delta$ from $F$. The effective remainder has class $k\lambda-m_1\Delta$ and does not contain $\Delta$. Pull it back by the map $\xi$ that glues the last two ordered marks, denoted $+$ and $-$. The pullback is effective because the image is dense in $\Delta$ and the remainder does not contain it.

For each step use the standard formula

```math
\xi^*\Delta=\Delta'-\psi_+-\psi_-+E.
```

Here $\Delta'$ is the nonseparating boundary on the source. The effective divisor $E$ sums the separating boundaries that put the two new marks on opposite components. Such a node becomes nonseparating when the marks are glued. The old cotangent classes and the Hodge class pull back unchanged. See [Arbarello–Cornalba, Lemma 1.3](https://arxiv.org/pdf/math/9803001#page=4) and [Agostini–Barros, (5.1)](https://arxiv.org/pdf/2008.12826#page=19).

Add $m_1 E$ to the pullback and remove the actual multiplicity $a$ of $\Delta'$ in the resulting effective divisor. The next class is

```math
k\lambda+m_1(\psi_++\psi_-)-(m_1+a)\Delta'.
```

In particular $m_2=m_1+a\ge m_1$. The remainder again avoids the boundary to be used at the next step. Iteration gives an effective divisor on $\overline{\mathcal M}_{h,2b}$, with $h=g-b$, of class

```math
k\lambda+\sum_{i=1}^{b}m_i(\psi_{2i-1}+\psi_{2i})-m_{b+1}\Delta,
\qquad 0<m_1\le\cdots\le m_{b+1}.
```

Take a complete family through a general pointed curve. Write $\ell,\delta,p_i$ for the degrees of $\lambda,\Delta,\psi_i$, divided by the same cover degree if necessary. All $p_i$ below are nonnegative. By effectivity and $M=m_{b+1}$,

```math
0\le k\ell+\sum_{i=1}^b m_i(p_{2i-1}+p_{2i})-M\delta
\le k\ell+M\left(\sum_j p_j-\delta\right).
```

The right side is the only bound we need. The rest of the proof constructs families with $\delta-\sum p_j>6\ell$.

## 3. Genera 13 through 16

Reduce to $h=11$. A general genus-11 curve is a hyperplane section of a primitively polarized K3 surface. Use a general Lefschetz pencil through it and take the $2b\le10$ markings among the base points. This family has

```math
\ell=12,\qquad \delta=84,\qquad p_i=1.
```

The pencil has 20 base points. The blown-up surface has Euler number $24+20$, and subtracting twice the Euler number of a smooth fiber gives 84. The Hodge degree is $\chi(\mathcal O_S)+11-1=12$. The marked exceptional curves have self-intersection $-1$. Primitivity on a Picard-rank-one surface rules out reducible fibers. See [Barros on Mukai’s genus-11 theorem](https://arxiv.org/pdf/1705.05290#page=2) and [Farkas–Popa, §2](https://arxiv.org/pdf/math/0305112#page=5).

**Why the marks are general.** On a smooth member $C$, a second hyperplane cuts out a canonical divisor. Up to ten general points impose independent conditions on canonical sections. Over that open configuration space the incident pencils form a projective bundle, since restriction modulo the equation of $C$ gives the full canonical system. The transverse base divisor of a good pencil spans its canonical hyperplane. Indeed the only sections vanishing on the full divisor are multiples of its defining section. Thus some subset of the required size is independent. The good open set in the bundle is nonempty for a general member, hence dominates the configurations.

For $k=12$ and $M\ge2$ the bound is at most $144+2(10-84)=-4$. This proves the first four cases.

## 4. A pencil in genus 15

For genus 17 or 18 reduce to $h=15$. Use the Bruno–Verra construction with two general marked base points. A general such curve $C$ lies on a smooth intersection $S$ of four quadrics in projective six-space. Write $H$ for the hyperplane class. The data are

```math
K_S=H,\quad H^2=16,\quad H C=19,\quad C^2=9,\quad
\ell=22,\quad\delta=145,\quad p_1=p_2=1.
```

The complete system $|C|$ has dimension two. The chosen degree-nine pencil on the curve puts the two marks in one fiber, so they are base points of the surface pencil. The conditioned construction, smoothness, nodal fibers and absence of separating contributions are important here. See [Farkas–Verra, §§1–2, especially the discussion preceding Proposition 8](https://www.mathematik.hu-berlin.de/~farkas/note16.pdf#page=6) and [Agostini–Barros, Lemma 4.6 and §6](https://arxiv.org/pdf/2008.12826#page=18). As a numerical check, $\chi(\mathcal O_S)=8$ and $e(S)=80$, giving $8+14=22$ and $80+9+56=145$.

### A choice of moving curves with room to spare

We claim $3H-C$ is globally generated. Quadrics restrict onto $H^0(C,2H)$ in this model. Indeed the embedding is complete and exactly four independent quadrics contain it, so the image has dimension $28-4=24=h^0(C,2H)$. By the restriction sequence and Kodaira vanishing, $H^1(S,2H-C)=0$. Duality gives $H^1(S,C-H)=0$.

For any point $p$ take a smooth integral hyperplane section $B$ through it. Restriction gives $h^0(B,C)\le h^0(S,C)=3$. But $h^0(B,H-p)\ge5$. A nonzero section of $C-H+p$ on $B$ would inject the latter space into the former by multiplication. Hence there is no such section. As $K_B=2H|_B$, duality now gives $H^1(B,3H-C-p)=0$. A section nonzero at $p$ exists on $B$ and lifts to $S$ by $H^1(S,2H-C)=0$. This proves the claim.

A very ample line bundle tensored with a globally generated one is very ample. We may therefore take the single fixed class

```math
D=H+2(3H-C)=7H-2C,\qquad
H D=74,\quad d=C D=115,\quad D^2=288.
```

### The extra marks

There are $s=2$ or $4$ extra marks. Choose $s$ independent general curves in $|D|$. Each is a multisection of degree $d$ over the pencil line. Take the fiber product to order the choices. Its total degree is $d^s$. Separate colliding marks by blowing up, and divide all resulting degrees by $d^s$.

General choices avoid the base points and singular points of fibers. Choose the curves successively, transverse to the finitely many fibers already carrying ramification, nodes or collisions, and meeting earlier curves transversely away from those fibers and earlier intersections. At a collision both maps can be taken unramified. These are open conditions by very ampleness. Disjoint branch loci make the fiber product smooth, possibly disconnected. The original two marked degrees stay one.

For a moving mark the normalized cotangent degree is

```math
w_s=2+\frac{H D}{d}+(s-1)\frac{D^2}{d^2}.
```

Indeed the relative canonical class on the blown-up surface gives $H D+2d$ before normalization for one multisection, since it misses the exceptional curves. For a specified pair of marks there are $D^2$ transverse intersections and $d^{s-2}$ choices for the others. Each collision adds one to each participating cotangent degree. The new rational tail is separating. It adds nothing to $\delta$. The Hodge degree is unchanged after normalization. This counts collisions directly on the full cover. Compare [Agostini–Barros, §2](https://arxiv.org/pdf/2008.12826#page=6).

For coverage, fix a general twice-pointed smooth fiber. A proper closed set of excluded ordered tuples of additional points on this fiber has dimension at most $s-1$. Each tuple imposes one condition on each of the $s$ independent divisors. Thus general choices avoid all excluded tuples on that fiber, including coincidences and the base marks. Apply this to the support of the effective divisor in §2. Every component of the finite cover maps onto the pencil line and meets the chosen fiber, so summing the degrees on the cover is legitimate.

## 5. The final inequality

At $k=12$ the upper bound from §2 is $264+(2+s w_s-145)M$. It decreases with $M$.

| Original genus | Moving marks | Each moving cotangent degree | Upper bound at M = 2 |
|---|---:|---:|---:|
| 17 | 2 | 35248/13225 | −149958/13225 |
| 18 | 4 | 35824/13225 | −4358/13225 |
| 19 | 6 | 1456/529 | +5834/529 |

The first two numbers are strictly negative. In genus 18 the decisive arithmetic can be written as a single integer comparison

```math
3d^2-4(H D)d-12D^2=2179>0.
```

The genus-19 row is a control. The same family leaves room for a difference there. The [new genus-19 argument](Genus19Proof.md) uses a different family with prescribed double points. An earlier [separate calculation](Genus19.md) followed by [two more handle restrictions](TwoMoreHandles.md) and an [elliptic argument](SevenTests.md) proposes seven possible first coefficients for such a difference.

## What follows and what to test

The proposed equality would also imply equality of closed contractions of the weight-two multiplication tensors on connected trivalent graphs with at most 34 vertices. Cutting to a spanning tree creates $1+v/2$ pairs of leaves for $v$ vertices. Use the weight-two coefficient on each pair and successive double poles to recover the products, as in [the tree calculation](HairFiniteGenus.md#from-partitions-to-cubic-graphs). This is a finite family of invariants. It does not identify the two algebras.

For independent review, please check the repeated effective-divisor pullback, the use of general marks in the genus-15 pencil, and the cotangent contribution from each collision. The [exact arithmetic script](check_pencils.py) tests none of the geometric hypotheses. The proof adapts the earlier [marked-point calculation](HairGravitySums.md). It does not assume that slopes exceed six in every genus. For the asymptotic problem see [Bakker–Grushevsky](https://arxiv.org/abs/2612.02343).

[Reuse terms](../../LICENSING.md)
