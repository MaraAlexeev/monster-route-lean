# Six marks on a genus-15 curve

[Genus-19 argument, §2](Genus19Proof.md#2-two-three-pointed-spheres-cannot-both-occur-at-low-order) · [Exact arithmetic](check_genus19.py) · [Overview](../GeometryAndSymmetry.md)

**Proposed geometric lemma for human review · 11 December 2026.** This AI-generated argument is independent of the Lean project. The numerical margin is small. The important checks concern generality, tangents on the exceptional curves and the multiplicities on the ordered covers.

## Statement

Work on the complex stack $\overline{\mathcal M}_{15,6}$. Divide the marks into triples $(x_1,x_2,y)$ and $(x_3,x_4,z)$, with weights $(2,2,a)$ and $(2,2,b)$, where $a,b\in\{2,3\}$. Write $w_i$ for the weight of a mark $i$. Consider a section of

```math
12\lambda+\sum_i w_i\psi_i.
```

Suppose it vanishes to order at least two on the nonseparating boundary and on each rational-tail divisor for two marks in different triples. For a pair in the same triple require order at least $12-w_k$, where $k$ is the third mark in that triple. We propose that the section must be zero.

**Idea.** Keep $y,z$ fixed and use one moving curve for each pair $x_1,x_2$ and $x_3,x_4$. When two marks from one triple meet, the prescribed zero outweighs the increase in the cotangent degrees. We need enough such collisions to obtain a negative degree. Passing each moving curve twice through its own fixed point suffices. Passing through just once gives a positive bound.

## 1. The surface and the pencil

Use the genus-15 construction of Bruno and Verra, in the twice-pointed form of [Farkas–Verra, §§1–2 and Propositions 8–9](https://www.mathematik.hu-berlin.de/~farkas/note16.pdf#page=6). See also [Agostini–Barros, Lemma 4.6](https://arxiv.org/pdf/2008.12826#page=18) and [§6, equation (6.1)](https://arxiv.org/pdf/2008.12826#page=21). These references supply the initial pencil. We give the argument for the four additional marks below.

A general curve $C$ in the construction lies on a smooth intersection $S$ of four quadrics in $\mathbb P^6$. Write $H$ for the hyperplane class. We have

```math
K_S=H,\quad H^2=16,\quad HC=19,\quad C^2=9.
```

The free net $|C|$ defines a degree-nine map to the plane. Take the inverse images of the lines through a general point of the plane. Two of the nine base points are our $y,z$. Varying the data gives a general twice-pointed genus-15 curve. On a given general surface the two points are constrained to the same fiber of the net map. Each separately avoids any given proper closed subset of that surface, since the center of the plane pencil is general. We will only require one-point open conditions on $S$.

More explicitly, fix the surface and the net and vary the flag $t\in\ell\subset\mathbb P^2$ of a center and a line through it. The smooth member over $\ell$ has the pencil cut out by the net through $t$. The initial good conditions hold on an open set of flags. The flag space dominates the plane, and the finite map to the plane sends the proper closed exceptional sets for the one-point conditions below to proper closed subsets. A general center therefore works for all nine points in its fiber. After choosing the two points, the pencil covers the surface. A general member meets both open sets where the two birational maps below are isomorphisms, so both restrictions are birational on the same member. This argument only varies the member in a general twice-pointed pencil. See the [separate review of the generality issue](../AxisMoments/Genus19Review.md).

Blow up the nine base points to get $\pi:X\to\mathbb P^1$. Denote the exceptional sections by $E_i$, the fiber class by $F$ and pullbacks from $S$ by their old names. Thus $F=C-\sum E_i$ and $K_X=H+\sum E_i$. The pencil has integral nodal singular fibers, with degrees

```math
\deg\lambda=8+14=22,\qquad
\deg\Delta_{\rm irr}=80+9+56=145,\qquad
\deg\psi_y=\deg\psi_z=1.
```

Here $8=\chi(\mathcal O_S)$, $80=e(S)$ and the cotangent degrees are before any collisions.

## 2. Moving curves through a double point

Put $D=3H-C$. We have $HD=29$, $CD=48$ and $D^2=39$. We claim that on the blowup at a general point $y$ the complete system $|D-2E_y|$ is free, defines a birational map and is immersive at a general point of $E_y$.

### Separating three conditions

The restriction of quadrics to $C$ is onto. Indeed exactly four independent quadrics contain the embedded curve, and $28-4=24=h^0(C,2H)$. The restriction sequence, Kodaira vanishing and duality give

```math
H^1(S,2H-C)=H^1(S,C-H)=0.
```

Choose $y$ off the lines and conics on $S$. Each integral line or conic is rigid by adjunction and negative self-intersection, and the corresponding Hilbert schemes are of finite type.

Let $Z$ be **any** length-three subscheme of $S$ containing a length-two tangent vector at $y$. This includes the first infinitesimal neighborhood of $y$, the second-order part of a smooth arc, and a tangent vector together with a different point. We show that sections of $D$ restrict onto $Z$.

First there is an integral hyperplane section $B$ containing $Z$. The span of $Z$ must be a plane. A line containing it would lie in every defining quadric and hence in $S$. The plane meets $S$ in a finite scheme. Indeed a common curve of the restricted quadrics would contain a line or an integral conic. A conic missing $y$ would force all restrictions to vanish identically. For a common line missing $y$, each nonzero restriction is the product of that line with the unique line containing the specified tangent vector. This would give a common line through $y$. A whole plane in $S$ is impossible.

The hyperplanes through the span therefore have no fixed curve. Projection from the plane has nondegenerate image in $\mathbb P^3$. If the image were a curve of degree $k$, resolving the base points and pushing a general hyperplane divisor back to $S$ would give $H\equiv kA$ numerically, for the class $A$ of a general fiber. This is impossible since $k\ge3$ and $\gcd(H^2,HC)=1$. Bertini irreducibility now gives an integral $B$, possibly singular.

On $B$ a nonzero map

```math
\mathcal I_{Z/B}(H)\longrightarrow\mathcal O_B(C)
```

would be injective, since the source is torsion free of rank one on an integral curve. The source has at least $6-3=3$ sections. The target has at most three by $H^1(S,C-H)=0$, and is generated by sections because $|C|$ is free. Thus an injection would be onto on sections and hence onto as a sheaf. The degrees are 13 and 19, a contradiction. Since $B$ is Gorenstein with $\omega_B=\mathcal O_B(2H)$, duality gives $H^1(B,\mathcal I_{Z/B}(D))=0$. Sections lift from $B$ by $H^1(S,D-H)=0$. This proves the asserted separation.

### Freeness on the blowup

In local coordinates and a local frame write a section as $s(u)=c_s+\ell_s(u)+Q_s(u)+\cdots$. Sections with $c_s=\ell_s=0$ give the system on the blowup. If a point $p\ne y$ were fixed, evaluation there would be a linear combination of $c_s$ and one directional derivative $\ell_s(w)$. This contradicts separation of a tangent vector at $y$ together with $p$.

If a direction $v$ on $E_y$ were fixed, we would have $Q_s(v)=A c_s+\ell_s(w)$ for some $A,w$ and all sections. On the arc $u=tv-t^2w$ modulo $t^3$, the quadratic coefficient would then be $A c_s$. This contradicts separation on that length-three scheme. Thus the system is free.

### Degree and the derivative at the exceptional section

Riemann–Roch gives $h^0(D)\ge8+(39-29)/2=13$, since $K_S-D$ has negative $H$-degree. Imposing a double point costs three conditions. The free system has square 35, so it maps onto a surface spanning at least $\mathbb P^9$. The image has degree at least eight by the degree bound for nondegenerate surfaces. The mapping degree divides 35. Any divisor larger than one is at least five and would give image degree at most seven. Hence the map is birational. Its restriction to a general fiber of the pencil is also birational, since the pencil covers the surface.

At a general $y$ some section of $D$ vanishes to order exactly three. To see this, write the values of a basis in a local frame as a vector. The vector and its derivatives through order two span a subspace of dimension at most six. If the third derivatives added no dimension generically, this subspace on the open set of constant rank would be preserved by both coordinate derivatives. Its map to the Grassmannian would have zero differential, hence be constant in characteristic zero. The image of the complete system would be contained in a proper linear subspace, contradicting linear independence.

After dividing by the square of an exceptional equation this section vanishes on $E_y$ and has nonzero normal derivative at a general point of $E_y$, given by its initial cubic. The free restriction of degree two to $E_y$ has nonzero tangential derivative generically. This proves immersion there. In particular the derivative in the direction of a pencil fiber is nonzero, since $E_y$ is a section. That last condition prevents a ramified moving pair from colliding with its fixed mark.

## 3. Coverage and collisions

On $X$ choose independently general smooth curves

```math
\Gamma_y\in |D-2E_y|,\qquad \Gamma_z\in |D-2E_z|.
```

They are integral by Bertini, meet their own exceptional sections transversely twice and avoid all other exceptional sections. Both have degree $d=46$ over the pencil. For each curve choose two distinct points in order over the same pencil value. Take the normalized closure of these choices off the diagonal, then the normalized fiber product of the two covers. Use all components, dividing degrees by $[d(d-1)]^2$.

**Why this tests a general six-pointed curve.** Pick a general twice-pointed fiber as in §1. The bad set of additional ordered quadruples where a given nonzero section vanishes is proper on it. The maps in §2 on this smooth fiber are birational onto their images. Only finitely many pairs of distinct points have the same image, and general hyperplanes avoid those images. Elsewhere each prescribed distinct pair imposes two independent conditions on its own hyperplane. Bad quadruples have dimension at most three and impose four conditions, so general choices avoid them all. We may avoid repeated points and the base marks as well. Every component of the cover dominates the pencil and meets this fiber. This proves the needed coverage without assuming connectedness.

**Why only two marks meet at a point.** The curves avoid the nodes and are transverse to the finitely many singular fibers. A general member is unramified over its own exceptional intersections. Indeed, at a general point of the exceptional section, passing through that point and containing the fiber tangent impose two independent conditions by §2. These points range in dimension one. The finitely many exceptional directions where this argument fails can be avoided.

Choose $\Gamma_z$ second. It can avoid the points of $\Gamma_y$ over every branch value of $\Gamma_y$. The map for the second system is immersive away from a proper closed subset, which the general first curve meets only finitely often. Avoid those points. At each remaining point of $\Gamma_y$, requiring the second curve to pass through it with the fiber tangent imposes two conditions. Requiring it to pass through with the tangent to $\Gamma_y$ also imposes two. Each incidence ranges over a curve, so a general second member avoids both. Thus the mixed intersections are transverse and unramified for both curves. A triple collision would require ramification at an exceptional or mixed intersection, or a moving curve meeting the other exceptional section. These possibilities have been excluded. Simultaneous collisions at distinct points are harmless.

**Counts.** For either moving curve $\Gamma$ we have

```math
\Gamma^2=35,\qquad K_X\Gamma=31,\qquad
\Gamma_y\Gamma_z=39,\qquad R=35+31+2d=158.
```

The mixed product stays 39 because the double points are different. Here $R$ is total ramification by adjunction and Riemann–Hurwitz. A moving mark before stabilization has normalized cotangent degree $(K_X+2F)\Gamma/d=2+31/d$.

| Collision | Number of choices of labels | Normalized degree for each choice |
|---|---:|---:|
| Two marks from the same moving curve | 2 | $158/(46\cdot45)$ |
| Moving mark with its own fixed mark | 4 | $2/46$ |
| Marks from different moving curves | 4 | $39/46^2$ |

For the first row, at ramification of index $e$ use the local form $t=u^e$. The normalized ordered cover has $e-1$ branches $v=\zeta u$ with $\zeta^e=1$ and $\zeta\ne1$ at coincidence. Each contributes order one since the smooth embedded curve is tangent to the fiber there. For the second row the partner has $d-1$ choices at a specified intersection. For the third row the two partners have $(d-1)^2$ choices. Here choices mean degrees counted with multiplicity. Another sheet in the same fiber may ramify, in which case the pulled-back collision has the corresponding contact order.

## 4. Degree after subtracting the forced zeros

Separating a collision of contact order $r$ increases each participating cotangent degree by $r$ and creates a separating tail with boundary multiplicity $r$. This follows by blowing up the two sections until disjoint and contracting unstable components. The change in the weighted degree after subtracting the required zeros is therefore $r$ times the sum of the two weights minus $r$ times the required order.

The largest possible bound occurs at $a=b=3$. In either triple the net change per simple collision is $2+2+3-12=-5$. Across triples only moving marks collide, at cost $2+2-2=2$. A nonzero section would require

```math
\begin{aligned}
0 &\le 12\cdot22-2\cdot145+6+8(2+31/46)\\
  &\qquad -10\frac{158}{46\cdot45}
           -20\frac{2}{46}
           +8\frac{39}{46^2}\\
  &=-\frac{448}{4761}.
\end{aligned}
```

This contradiction proves the proposed lemma subject to the geometric steps above.

For comparison the same arithmetic with no imposed point gives $1091/4512$, and with one simple point on each curve gives $3698/50807$. Both are positive. The [script](check_genus19.py) checks all four weight choices and the three multiplicities. The result depends on actual curves realizing the double-point calculation.

[Return to the genus-19 argument](Genus19Proof.md) · [Reuse terms](../../LICENSING.md)
