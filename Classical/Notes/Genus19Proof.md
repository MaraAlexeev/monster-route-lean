# A proposed proof of agreement in genus 19

[Overview](../GeometryAndSymmetry.md) · [Genus 18](Genus18.md) · [Surface calculation](MarkedPencil.md) · [Exact checks](check_genus19.py)

**Research draft for independent human review · 11 December 2026.** AI-generated classical mathematics. This proposal is separate from the Lean theorem. Its most delicate input is the [family of curves with prescribed double points](MarkedPencil.md). The numerical checks verify the inequalities only. We make no priority claim.

## The question and the result

We wanted to know whether a theory with the same central charge as Moonshine and no states of weight one could first disagree with Moonshine on a surface with 19 handles. An earlier argument reduced the question to [seven possible coefficients](SevenTests.md). There is a way to test them all at once.

**Proposed vanishing theorem.** On the complex stack of stable curves of genus 19, with Hodge determinant $\lambda$ and nonseparating boundary $\Delta$, we claim

```math
H^0\big(\overline{\mathcal M}_{19},12\lambda-2\Delta\big)=0.
```

We use additive notation for line bundles. This is a fixed-weight statement. It needs no condition on the separating boundary.

**Application.** Suppose $V$ is holomorphic in the sense of [Carpi and Codogni](https://arxiv.org/pdf/2605.26972#page=15), has central charge 24 and $V_1=0$. Given agreement through genus 18, a first difference from Moonshine gives a nonzero section of precisely this kind. In the common sewing frame the term of order zero agrees one genus lower, and the term of order one vanishes in each theory. This is the nonseparating part of [Theorem 8.1 and the proof of Corollary 9.1](https://arxiv.org/pdf/2605.26972#page=46). Thus the proposed theorem would settle all seven identities as functions of the marked points. Together with the [previous proposal](Genus18.md) it would give agreement through genus 19. It does not establish agreement in every genus or the uniqueness of Moonshine.

## The idea

Cut a handle at a node. The two ends become a pair of marked points. We keep the first nonzero coefficient in the smoothing parameter and repeat. Its order is the weight assigned to both marks.

The key observation concerns what happens when two points meet.

* The two ends of **one handle** have a high order of vanishing when they collide. After gluing, the collision separates a genus-one piece.
* Ends of **different handles** might have a low order of vanishing. But two disjoint collisions of this kind would place two three-pointed spheres on the same genus-15 curve. A single test family rules out that configuration at low orders.

We can therefore remove one exceptional collision if needed. The remaining pairs can be moved simultaneously without paying a positive degree for collisions between pairs. Three familiar families, plane sextics with four nodes, plane quartics and plane cubics, then give incompatible degree requirements.

## 1. Orders at the boundary

Work with ordered branches on local deformation charts of the stack. The nodes have independent smoothing parameters. A change of chart multiplies each specified parameter by a unit, after the branches have been labelled. Its conormal line on the gluing source is the tensor product of the two branch cotangent lines. Hodge determinants pull back to the product of the determinants on the components, with a constant factor from the ordered graph. See [Arbarello–Cornalba, Lemmas 1.3–1.4](https://arxiv.org/pdf/math/9803001#page=4) and the [description of the deformation space at a nodal curve](https://ems.press/content/serial-article-files/32184#page=21).

Suppose a nonzero section as above exists. View it as a section of $12\lambda$ with order at least two on $\Delta$. Divide by its actual order $m_1$ in a chosen nonseparating parameter and restrict to that branch. Repeat on the resulting nonzero section. After $b$ steps we have a section on $\overline{\mathcal M}_{19-b,2b}$ of class

```math
12\lambda+\sum_{i=1}^b m_i(\psi_{i,+}+\psi_{i,-}),
\qquad 2\le m_1\le\cdots\le m_b\le m_{b+1},
```

where $m_{b+1}$ is its actual order on the next nonseparating boundary. Here $\psi$ denotes the marked cotangent class. Locally, if two nodes are nonseparating, vanishing to order $m$ gives divisibility by the product of their two $m$th powers. Taking the leading coefficient at one preserves the factor at the other. This proves monotonicity. Keeping only the chosen local factor in the division gives a regular coefficient on the entire ordered gluing source. The other boundary factors remain available.

Write $D_{xy}$ for the divisor where precisely two marks $x,y$ are on a rational tail. We will use the following two bounds for the order there.

1. **One pair $i$.** The order is at least $12m_i-12$. Just before cut $i$, consider the separating divisor with an unmarked elliptic tail. Remove its exact order $a$ and restrict at a general point of the other factor. The elliptic restriction has class $12\lambda+a\psi$ and still vanishes to order at least $m_i$ at the cusp. On a plane cubic pencil the degrees of $\lambda,\psi,\Delta$ are $1,1,12$. Thus $12+a\ge12m_i$. Degenerating that elliptic tail to a nodal cubic and cutting its node gives the claimed collision. The attaching factor survives these and all later extractions. Compare [Farkas–Popa, Theorem 1.1(c)](https://arxiv.org/pdf/math/0305112#page=2).
2. **Two pairs $i<j$.** The order is at least $m_j$. Just before cut $j$, gluing its two marks connects the rational tail to the rest by a second edge. Both edges are then nonseparating. Their two factors of order $m_j$ occur simultaneously, and the attaching factor remains after the cut.

The statements concern the section with its boundary zeros still present. We subtract those known zeros only when taking degrees.

## 2. Two three-pointed spheres cannot both occur at low order

Consider a genus-15 component with two rational components attached, each at three distinct nodes. The arithmetic genus is $15+6-3+1=19$. Label the six smoothing coordinates in two triples.

```text
       three nodes                       three nodes
 P¹  =================  genus 15  =================  P¹
        2, 2, a                          2, 2, b
```

**Claim.** In the original section no coefficient of the indicated type can occur for $a,b\in\{2,3\}$. More precisely, in a local frame, factor out the six squares. If $r,s$ are the parameters on the third edges of the respective triples, the remaining germ belongs to $(r^2,s^2)$ after the other four parameters have been set to zero.

First record a bound used to prove the claim. Suppose two specified edges with parameters $u,v$ separate a genus-one component from the other component when both are cut. On that branch the original section belongs to $(u,v)^{12}$. Indeed take its nonzero initial homogeneous term in the two normal directions. On the ordered gluing source the conormal bundle splits, so the term with powers $i,j$ gives a section of $12\lambda+i\psi_1+j\psi_2$ on the elliptic factor after fixing a general complementary factor. Choose a nonzero summand. It retains order at least two on the elliptic nonseparating divisor. A plane cubic pencil with two general base marks gives $12+i+j\ge24$. Consequently every term of total degree below twelve vanishes. This order bound extends to deeper strata on the same gluing source, since the lower symbols vanish identically. No claim about individual higher coefficients being global sections is needed.

To prove the claim, first cut the four handles of weight two, with smoothing parameters $u_1,\ldots,u_4$. Take their simultaneous square coefficient, which exists because all four squares divide the original section. It lies on $\overline{\mathcal M}_{15,8}$. The other two edges are now the attaching nodes of disjoint rational tails. Their divisors are labelled by the pairs of marks on them. Divide the coefficient by $r^2s^2$, since both attaching edges are nonseparating in the original graph. Denote the result by $R$ and the intersection of the two divisors by $Z$. It identifies with $\overline{\mathcal M}_{15,6}$.

We need to show $R\in(r^2,s^2)$. First test the restriction to $Z$. If it vanishes, test the two components of the first normal term. If both vanish, test just the mixed component of the second normal term. These are intrinsic sections in succession because the two labelled conormal lines split on $Z$, including its boundary. See [Graber–Pandharipande, Appendix A.4](https://arxiv.org/pdf/math/0104057#page=17). If the mixed component also vanishes, the pure quadratic terms already belong to the desired ideal, and $(r,s)^3\subset(r^2,s^2)$.

Any first nonzero component among these tests has exponents $(a,b)$ equal to $(2,2)$, $(3,2)$, $(2,3)$ or $(3,3)$ in the original section. It gives a nonzero section on the ordered genus-15 factor of class

```math
12\lambda+2\psi_1+2\psi_2+a\psi_3
             +2\psi_4+2\psi_5+b\psi_6.
```

It has the following vanishing orders.

* On $\Delta$ the order is at least two.
* When marks in opposite triples collide, the new edge is nonseparating after gluing. The order is at least two.
* When two marks in the same triple collide, their new rational tail and the old sphere meet by two edges. Together these two spheres have genus one. Its two exits are the new attaching edge and the unused edge of the triple. If that unused edge has exponent $w$, the bound $(u,v)^{12}$ gives order at least $12-w$ on the collision divisor.

The [marked pencil calculation](MarkedPencil.md) gives an upper bound of $-448/4761$ for the degree after subtracting these zeros, even for $a=b=3$. Its family covers general marked curves. This contradicts effectivity and proves the claim. Equivalently the original section in the labelled chart satisfies

```math
F\in (u_1u_2u_3u_4rs)^2\,(u_1,u_2,u_3,u_4,r^2,s^2).
```

The second ideal involves none of the other node parameters. Multiplication by any of them is injective modulo this ideal, so division by an available power of such a parameter preserves the condition. Setting that parameter to zero also preserves it. This is why the argument applies even after further degenerations.

### How the claim is used

Select some of the original pairs whose orders are two. If every collision between marks of **different** selected pairs has order at least four, retain the section. Otherwise choose one such collision of exact order $a=2$ or $3$. Take its leading coefficient at the rational tail. The two old marks on the three-pointed sphere disappear. The new attaching mark has weight $a$, because the conormal contributes its cotangent power and the three-pointed sphere has no moduli. The two other ends of the selected handles still have weight two. Keep all three of these marks fixed from now on. We call the other selected pairs intact.

**Every collision between different intact pairs now has order at least four.** Otherwise the two chosen collisions together with the four original handles give exactly the two triples excluded above. The other nodes are additional degenerations of the genus-15 component. On an ordered chart the exclusion is a monomial ideal statement in those six parameters. Each successive leading extraction in the other independent parameters preserves it, even when some of those powers exceed two. Taking a coefficient of degree $a\le3$ in the first attaching parameter leaves divisibility by the fourth power of the second. The lower bound on the remaining nonseparating order persists as well.

## 3. Moving pairs with plane lines

We use three Lefschetz pencils. In genus six take the plane model of a general curve as a sextic with four nodes and blow up their centers. Its strict transform is in $|-2K_S|$ on the quintic del Pezzo surface. See [Müller, introduction](https://msp.org/ant/2014/8-5/ant-v8-n5-p03-s.pdf#page=2). In genera three and one use plane quartics and cubics.

| Genus | Degree $d$ of plane model | Hodge degree | Nonseparating degree | Maximum fixed marks needed |
|---:|---:|---:|---:|---:|
| 6 | 6 | 6 | 47 | 14 |
| 3 | 4 | 3 | 27 | 7 |
| 1 | 3 | 1 | 12 | 5 |

Each surface is rational, so the Hodge degree is the genus. The nonseparating degree is $e(S)+C^2+4h-4$ for the genus-$h$ member $C$. The singular members have one node and are irreducible. For the plane pencils this follows from the degrees of components. For the del Pezzo pencil a decomposition $A+B=-2K_S$ with $AB=1$ would give $A^2=2a-1$ for $a=(-K_S)A\le5$ after interchanging components. Hodge index would require $5(2a-1)\le a^2$, impossible for $1\le a\le5$.

For fixed marks take general base points. The restriction of the system to a smooth member is complete by regularity of the surface. Its projective dimensions in the three cases are 14, 13 and 8. In genus six it is the bicanonical system. The incidence of pencils through independent marked points is a projective bundle over the open set of such points. A transverse base divisor spans the hyperplane it defines in the restricted system, so an independent subset of the needed size occurs in a good pencil. Hence the open conditions on the pencil still allow general fixed marks.

For each moving pair take an independent general line in the plane. It cuts a degree-$d$ multisection. Choose two distinct points of the intersection in order, take the normalized closure of this cover off the diagonal, and take the normalized fiber product over the pencil for all pairs. Divide all degrees by the total cover degree. Two general projected points determine a unique line. This proves coverage for moving pairs. More precisely, on a general fixed fiber the exceptional tuples form a lower-dimensional set in the space of line choices, since the map sending pairs to lines is generically finite and the pairs projecting to the same point are avoided. All components of the finite cover meet that fiber.

The lines can be taken away from base points and nodes with simple branching. For the sextics, cubics through the four centers restrict onto the full cubic system on a general line. Correct a lift by the line times a conic prescribing values at the centers. Products then give all sextics on that line. For the other two models restriction is immediate. Successive general lines avoid previous exceptional fibers as branch values and meet each other transversely away from the special points.

A fixed mark has cotangent degree one. A moving mark before collisions has degree $2-3/d$ by the relative canonical class. Riemann–Hurwitz gives $2d-2$ simple branch values, each a collision on the ordered pair cover of degree $d(d-1)$. Locally the two sheets are $u,-u$ over $t=u^2$, giving one transverse collision. Thus the normalized collision degree within a pair is $2/d$. For marks from different lines it is $1/d^2$, since the lines meet once and the partners have $(d-1)^2$ choices.

A collision of marks of weights $u,v$ adds $u+v$ to the weighted cotangent degree and permits subtraction of the known collision order. The new rational tail is separating. Thus for a pair of common weight $m$ its own contribution, before interaction with other pairs, is at most

```math
2m(2-3/d)+(2m-12m+12)\,2/d.
```

This uses the stronger bound from §1 even when $m>2$.

## 4. Three degree tests

**Genus six.** Cut thirteen handles and put $M=m_{14}$. Fix fourteen marks and move six pairs. A pair costs at most $4-m_i/3\le10/3$. For a cross collision between pairs $i<j$ the net cost is at most $m_i\le M$ by §1. There are 60 choices of marks on different lines. The resulting effective degree satisfies

```math
0\le72+20+14M+60M/36-47M.
```

The right side is $-2$ at $M=3$ and decreases thereafter. Thus the first fourteen orders are two.

**Genus three.** Cut sixteen handles in the original sequence and put $M=m_{17}$. The last two pairs give four fixed marks of weights at most $M$. Apply §2 to the first fourteen pairs. Move all fourteen if no exceptional collision occurs. Otherwise fix the three marks it produces and move the twelve intact pairs. An ordinary pair costs one. Cross collisions cost at most zero. Thus

```math
0\le36+4M+\max(14,\,7+12)-27M.
```

At $M=3$ the bound is $-14$. The first seventeen orders are two.

**Genus one.** Return to the original sequence and cut eighteen handles. Put $M=m_{19}$. Fix the last pair of weights at most $M$, and apply §2 to the other seventeen pairs. The alternatives move seventeen or fifteen intact pairs. Each now contributes at most $-4/3$. Hence

```math
0\le12+2M+\max(-68/3,\,7-60/3)-12M=-1-10M.
```

This is impossible. The original section cannot exist.

## What to check

The proof uses only the nonseparating double zero at the start. We would especially welcome a check of the simultaneous six-node coefficient in §2, the coverage and exceptional-section intersections in the [genus-15 calculation](MarkedPencil.md), and the survival of the two different collision bounds in §1. The [reproduction script](check_genus19.py) includes the near misses when the double points are weakened. Its arithmetic cannot certify these geometric steps.

## What this says about multiplication

There is a concrete consequence at weight two. At each vertex of a trivalent graph put the symmetric tensor $B(u_{(1)}v,w)$ of the multiplication and invariant form. Contract along every edge with the inverse form. Subject to the genus comparisons, the resulting number agrees with Moonshine for **every connected trivalent graph with at most 36 vertices**. Indeed a graph on $v$ vertices has $3v/2$ edges. Cutting down to a spanning tree requires $1+v/2$ cuts. Each cut supplies a pair of marks in the all-weight-two coefficient. Successive double-pole extractions evaluate the tree, as in [the detailed calculation](HairFiniteGenus.md#from-partitions-to-cubic-graphs).

### Can multiplication pick out a direction?

Here is one way to turn the numerical agreement into an identity. Work on the $196883$-dimensional space $P=\omega^\perp$ in weight two, with $\omega$ the conformal vector. At each vertex use the restriction of the cubic to $P$.

The closed comparisons still hold. Indeed split every contraction into its full weight-two term minus its component on the unit vector $u=\omega/\sqrt{12}$. Each appearance of $u$ at a vertex replaces the cubic there by $B/\sqrt 3$, since $\omega_{(1)}$ acts by two. After joining the remaining edges, each term is a product of smaller closed diagrams and universal scalars. A circle without vertices gives the dimension, the same on both sides.

**Now assume in addition** that each weight-two algebra has a real form containing $\omega$ on which $B$ is positive definite. Take any diagram made from at most 18 copies of the restricted cubic, leaving just two ends free. Use $B$ to view its output as a matrix $A$ on $P$. Then the proposed comparison implies that **$A$ is a scalar matrix** in the competing theory.

In Moonshine each such $A$ commutes with the Monster. The action on the complexification of $P$ is irreducible, since it is nontrivial and already has the [smallest nontrivial representation dimension](https://arxiv.org/pdf/1003.2925#page=17). Hence $A$ is scalar there. To transfer this to the competitor, compute in a real orthonormal basis, writing $n=196883$.

```math
\left\| A-\frac{\operatorname{tr} A}{n}I\right\|^2
=\operatorname{tr}(A^{\mathsf T}A)-\frac{(\operatorname{tr} A)^2}{n}.
```

Both terms on the right are closed contractions with at most 36 vertices, allowing disconnected graphs. Thus the right side is zero for the competitor too. Positivity gives the conclusion. With a complex bilinear form alone the vanishing of this expression need not force a scalar matrix.

This gives a precise limitation on what multiplication can distinguish without a choice of input vector. Every two-ended test up to this size treats all directions in $P$ alike. It does **not** prove that the competitor has an irreducible symmetry group. To use [the earlier approach via invariant matrices](FirstOrbit.md) one would need to control much larger diagrams or find a way to reduce them. Whether the starting assumptions alone force Moonshine and hence the Monster remains open.

[Reuse terms](../../LICENSING.md)
