# Testing genera 17 and 18 with hyperplane sections

[Research plan](../ResearchPlan.md) · [Earlier proof](Genus18.md) · [Six-mark pencil](MarkedPencil.md) · [Exact calculations](check_boundary.py)

**Independent AI research note for human review, 11 December 2026.** The elliptic-tail divisor lets us use ordinary hyperplanes for both genera. The same test stops short in genus 19. An apparently successful variant there fails to cover general marked curves.

## Keep one separating divisor

On the complex stack of stable curves, suppose a nonzero section of $k\lambda$ has order $m>0$ on the nonseparating boundary $\Delta$. Let $a$ be its order on the boundary $T$ of curves with an **unmarked elliptic tail**. Removing both actual orders gives an effective divisor of class $k\lambda-m\Delta-aT$ containing neither divisor.

Attach a pencil of plane cubics by one base point to a fixed general pointed curve of genus $g-1$. The family sweeps the elliptic modulus, so for a general complementary factor it escapes the remainder. Its degrees on $\lambda,\Delta,T$ are $1,12,-1$. The blown-up plane has Euler number 12, the exceptional section has square $-1$, and the normal line at the attaching node is the tensor product of the branch tangents. Thus $a\ge12m-k$, as in [Farkas–Popa, Theorem 1.1(c)](https://arxiv.org/pdf/math/0305112#page=2).

Let $\xi$ glue two new labels $+,-$. Write $D_i$ for the rational tail carrying precisely the two labels of pair $i$. On cutting pair $j$ we use

```math
\xi^*\Delta=\Delta'-\psi_+-\psi_-+E,\qquad
\xi^*T=T'+D_j,\qquad
\xi^*D_i=D_i'\quad(i<j).
```

Here $E$ is the effective sum of separating divisors splitting the two new labels. See [Arbarello–Cornalba, Lemma 1.3(ii–iv)](https://arxiv.org/pdf/math/9803001#page=4). For $T$ the new node lies either on the large component or inside the elliptic tail. Cutting in the latter case leaves a three-pointed rational component. Both multiplicities are one because the attaching node keeps its own smoothing equation on the ordered stack chart. There is no coarse-space factor of two. An old two-label rational tail cannot contain a nonseparating node. The Hodge class and old cotangent classes pull back unchanged.

Pull back the effective remainder, which is possible because it misses the generic point of $\Delta$. Add back the current coefficient of $-\Delta$ times $E$ and remove the actual residual multiplicity along $\Delta'$. This only increases the coefficient of $-\Delta'$. Iterating $b=g-15$ times yields an effective class

```math
k\lambda+\sum_{i=1}^b m_i(\psi_{i,+}+\psi_{i,-})
-M\Delta-a\Big(T+\sum_{i=1}^bD_i\Big),
\qquad m=m_1\le\cdots\le m_b\le M.
```

This verifies the repeated restriction in [the earlier argument](Genus18.md#2-trading-handles-for-marks) and retains a useful zero at every collision of partners. We need only the original $a$.

## Test partners together

Use the pencil through a general twice-pointed genus-15 curve on the smooth intersection $S$ of four quadrics in $\mathbf P^6$. [Farkas–Verra, pp. 6–10, including the proof of Proposition 9 and Proposition 10](https://www.mathematik.hu-berlin.de/~farkas/note16.pdf#page=6) and [Agostini–Barros, Lemma 4.6 and (6.1)](https://arxiv.org/pdf/2008.12826#page=18) give the initial family with integral nodal singular fibers and degrees $(\lambda,\Delta,\psi_1,\psi_2)=(22,145,1,1)$. The two fixed points form one pair. For each of the $r=g-16$ other pairs choose a separate general hyperplane section. On the nine-point blowup its degree over the pencil is $d=19$, its square is 16 and its canonical intersection is 16.

Take two distinct ordered sheets of each multisection and normalize the closure of their joint cover. Divide all degrees by $[d(d-1)]^r$. Every component dominates the pencil. On a general twice-pointed fiber, the bad tuples where the effective remainder is supported have dimension at most $2r-1$ among distinct additional marks. Each prescribed tuple costs **two independent linear conditions per hyperplane**, since the curve is embedded. General choices avoid every bad tuple on that fiber. They also give disjoint transverse cuts there away from the base points. This tests every component of the cover without a monodromy assumption.

Choose the hyperplanes successively. They can avoid the base points and nodes, cut singular fibers and earlier branch fibers transversely, and miss earlier intersections. On any earlier multisection, prescribing an intersection and a specified tangent at that point costs two conditions over a one-dimensional parameter. Exclude the tangent to the earlier curve and the tangent to the fiber. Also avoid the finitely many points above earlier branch values on the earlier curves. Mixed intersections are then transverse and unramified on both sides. No three chosen marks meet at one point.

* Before collisions, one moving mark costs $p=2+16/19$ in cotangent degree by the relative canonical class.
* Partners collide with normalized degree $q=70/(19\cdot18)$. Adjunction and Riemann–Hurwitz give total ramification $16+16+38=70$. At index $e$ the local equation $u^e=v^e$ has $e-1$ branches off the diagonal, each with contact one since the multisection is smooth and embedded.
* Two specified marks from different hyperplanes meet with degree $c=16/19^2$. Each intersection has $(d-1)^2$ partner choices counted with multiplicity.

Each unit of contact adds one to each participating cotangent degree by separating the sections on the surface. The resulting tail is separating. For partners it also contributes one to $D_i$. No other collision zero is used. These counts include pullback multiplicity if a partner elsewhere ramifies.

## The inequality

Bound every marked weight by $M$. There are $4\binom{r}{2}$ cross-pair choices. The effective degree requires

```math
0\le 22k-143M+r\big(2Mp+(2M-a)q\big)
       +8\binom{r}{2} Mc.
```

For $r\le3$ the coefficient of $M$ is negative. Substitute $M=m$ and $a=12m-k$ for an upper bound.

| Genus | Necessary lower bound on $k/m$ | Upper bound at $(k,m)=(12,2)$ |
|---|---:|---:|
| 17 | $23831/3797$ | $-2098/171$ |
| 18 | $439819/72808$ | $-5942/3249$ |
| 19 | $141899/24491$ | $10094/1083$ |

Thus $H^0(\overline{\mathcal M}_g,12\lambda-2\Delta)=0$ for $g=17,18$ by this argument. No generation result for $3H-C$ is needed. The passage from these vanishings to partition functions still uses [the earlier comparison and sewing inputs](Genus18.md#1-the-statement-an-algebraic-geometer-can-check-independently).

## A false shortcut in genus 19

First keep the *stronger vanishing assumptions* of the [six-mark test](MarkedPencil.md#statement), with two marked triples of weights $(2,2,a)$ and $(2,2,b)$. Ordinary hyperplanes, one per moving pair, give the upper bound

```math
-26+a+b+8(2+16/19)+(a+b-16)\frac{70}{19\cdot18}+\frac{128}{19^2}.
```

For $(2,2),(2,3),(3,3)$ this is $-1478/1083,-520/3249,3394/3249$, respectively. Thus in [the proposed genus-19 argument](Genus19Proof.md#2-two-three-pointed-spheres-cannot-both-occur-at-low-order), only the mixed term needs the larger linear system. The constant term and both linear terms can already be excluded with ordinary hyperplanes, subject to the stated collision zeros.

Try improving the [six-mark test](MarkedPencil.md#4-degree-after-subtracting-the-forced-zeros) by imposing multiplicity $t$ at each moving pair's own fixed point. For weights $(2,2,3)$ in each triple put $d=19-t$, $K=16+t$, $R=16-t^2+K+2d$. Assuming smooth strict transforms and the required coverage and collisions, the predicted degree is

```math
-4+\frac{8K}{d}-10\frac{R}{d(d-1)}-\frac{20t}{d}+\frac{128}{d^2}.
```

For $t=0,1,2,3$ this gives $3394/3249,\ 50/81,\ 60/289,\ -1/6$. Even allowing unequal multiplicities at most two gives a positive bound. **Triple contact gives a negative number but loses coverage.**

Indeed hyperplanes containing the projective tangent plane at $y$ form a vector space of equations of dimension four. In affine coordinates at $y$, the four defining quadrics have independent linear parts by smoothness. Restricted to the tangent plane their quadratic parts span at least two dimensions. Otherwise they have a common zero direction over $\mathbf C$, and the entire corresponding line through $y$ lies on $S$. The [flag argument](MarkedPencil.md#1-the-surface-and-the-pencil) lets each base point separately avoid the locus of lines. A general $y$ avoids lines, since each line has square $-3$ by adjunction and is isolated in the projective scheme of lines. Even at a point on a line, tangent hyperplanes would have that line as a fixed component.

On $S$ the linear parts equal the negatives of the quadratic parts. Triple contact therefore imposes at least two further conditions, leaving projective dimension at most one. Each hyperplane cuts only finitely many pairs on the given nondegenerate curve. [Farkas–Verra, p. 6](https://www.mathematik.hu-berlin.de/~farkas/note16.pdf#page=6) give only finitely many pencil choices for general twice-pointed data. The available pairs have dimension at most one in a two-dimensional configuration space. This rules out this hyperplane shortcut. The [proposed genus-19 proof](Genus19Proof.md) uses a larger linear system and requires separate review.

### Why taking a higher multiple of the hyperplane does not help here

For the $(3,3)$ case take a moving integral curve of class $hH-tE$ on each side, with $E$ the exceptional curve at its own fixed point, $h$ a positive integer and $t\ge0$. Assume the same smoothness, coverage and intersection counts as in the multisection test. Write $r=4h-t$. A moving curve has nonnegative square $16h^2-t^2$, so $r\ge0$. Put $d=15h+r$, $K=16h+t$ and $R=16h^2-t^2+K+2d$. Splitting the constant term equally, the contribution from one side is

```math
-2+\frac{4K-10t}{d}-\frac{5R}{d(d-1)}
=\frac{150h^2-260h+30hr+9r(r-1)}{d(d-1)} .
```

For $h\ge2$ this is positive. For $h=1$ coverage requires $t\le2$, giving at least $-2/17$. The mixed intersection term $128h_1h_2/(d_1d_2)$ is at least $128/361>4/17$. Thus even allowing different multiples gives a positive upper bound. This rules out a contradiction from this particular estimate. It explains why introducing the fiber class in $3H-C$ can matter.

Run `python3 check_boundary.py` in this directory to reproduce the numerical bounds. The script checks arithmetic only.

[Reuse terms](../../LICENSING.md)
