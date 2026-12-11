# Can multiplication force the existence of Ising axes?

**Classical research note for review, 11 December 2026.** AI-generated calculation in known Moonshine. No claim of novelty or independent human verification. The argument for a competing algebra is open.

## Why this is worth trying

An Ising axis is a special weight-two vector that generates a copy of the Ising conformal theory. In Moonshine it supplies a symmetry of order two. There are almost $10^{20}$ such axes. Can we deduce the presence of even one without assuming the Monster? A particularly useful target is a **pair of commuting Ising factors**, since the [earlier reconstruction argument](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/Two-Ising-vectors.md) would then recover the Leech lattice.

Instead of prescribing an axis, consider the averages of powers of the projections onto all axes. The first calculation shows why a finite number of these averages might suffice. The second shows how to compute the first six from multiplication in the reference example. The gap is to show such formulas define a genuine distribution of axes in a candidate algebra.

## 1. Why degree five is a natural stopping point for interpolation

Use the compact real Griess algebra with product $u_{(1)}v$, vacuum norm one and stress vector $\omega$. Put $P=\omega^\perp$, $d=196883$. For each Ising axis $a$ let $x_a=a-\omega/48$ be its component in $P$. There are $N=97239461142009186000$ axes. Use the [suborbit counts, Table 1](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/doc/ctblm.pdf#page=5) and [the pair table in the project](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/GlobalGeometry.md#6-which-axes-can-exchange-a-perpendicular-pair), based on the [two-axis theorem](https://arxiv.org/pdf/2101.10315#page=39).

Fix an axis $e$ and let $\tau_e$ be its Ising involution. Evaluate

```math
p=1024(e,a),\qquad r=1024(a,\tau_e a).
```

On the nine pair types $(p,r)$ takes the values

```math
(256,256),(32,256),(0,256),(13,13),(4,4),
(8,0),(4,32),(6,6),(5,13).
```

Define

```math
L_e(a)=
\frac{p(p-4)\big[13(p-8)(p^2+12p-192)-(43p+106)r\big]}
     {14046068736000}.
```

Direct substitution gives one for $a=e$ and zero for every other axis. For fixed $e$, the two inputs have degrees one and two in $a$. Hence degree five suffices to interpolate **every** function on the axes. Degree four cannot do that, since even before restriction there are only

```math
\binom{196883+4}{4}=62609997985855425495<N
```

independent polynomials of degree at most four. This is a statement about the whole interpolation space. It does not say that every interesting statistic has degree five.

Consequently the equations of degree at most six vanishing on the centered axes cut out exactly those points. Indeed the list includes $\sum_e L_e-1$ and every component of $(x-x_e)L_e$, interpreting $a=x+\omega/48$. At any common zero one of the $L_e$ is nonzero, forcing $x=x_e$.

The latter observation gives a way to recover the points **without using their names** if the moments through degree twelve are available. For the uniform distribution the kernel of the Gram matrix of polynomials through degree six is exactly the space of these vanishing polynomials. Each entry uses moments of degree at most twelve. Both the degree-five and degree-six matrices have rank $N$.

## 2. What is already computable from short multiplication diagrams?

Write $u*v$ for projection of the weight-two product to $P$, $f(u,v,w)=(u*v,w)$ and $F_u(v)=u*v$. The centered axes satisfy

```math
(x_a,x_a)=n=47/192,\qquad x_a*x_a=b x_a,\qquad b=23/12.
```

Let $M_k$ be the mean of $x_a^{\otimes k}$. For a polynomial expression of degree $k$ we identify its tensor by symmetric polarization, so evaluation on $y$ repeated $k$ times gives the polynomial. The first moment is zero by irreducibility. At degree five we find

```math
M_5(y,\ldots,y)=
\frac{15}{2365173384863744}(y,y) f(y,y,y)
+\frac{401}{624405773604028416}f(y*y,y,y*y).
```

For degree six put $w=y*y$. The five loop-free polynomials in the test are

```math
(y,y)^3,\quad (y,y)(w,w),\quad f(y,y,y)^2,\quad
(y*w,y*w),\quad f(w,w,w).
```

These exhaust the forests built from the cubic and the metric at six leaves. The squared residual after orthogonal projection of $M_6$ onto their span is

```math
\frac{20893043122659}{40358415600486612684781391970304},
```

or about 7% of $\|M_6\|^2$. Appending just **one hexagon**, the polynomial $\operatorname{tr}(F_y^6)$, gives residual zero in exact arithmetic. Its coefficient is $2221/83920135972381419110400$. The accompanying [script](check_axes.py) prints all six coefficients in the order above, followed by the hexagon. This shows sufficiency in this span. Other possible formulas have not been excluded.

### How to check the calculation

For the squared norm use transitivity and the published suborbit sizes $N_j$ with the pair values $p_j$.

```math
\|M_k\|^2=\frac1N\sum_j N_j(p_j/1024-1/192)^k.
```

For each candidate polynomial $T_i$, its tensor pairing with $M_k$ equals its value at any one centered axis. A tree with $t$ leaves gives $nb^{t-2}$. For the hexagon use the [axis spectrum](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/GlobalGeometry.md#5-the-orbit-moments-now-follow) of $F_{x_a}$.

To compute the Gram matrix $G$ of the $T_i$, join the leaves of two diagrams in all orders and average. Evaluate the closed graphs using the [primary trace formulas](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/Local-algebra-next.md#the-equations-on-the-traceless-space) from [Matsuo’s trace calculations](https://arxiv.org/pdf/math/0007169#page=16). For the pentagon, add the trace with two inputs interchanged to cancel the alternating term. The script only uses this sum. The result does not depend on the disputed alternating coefficient in the [sphere note](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/Sphere.md).

These reductions suffice through twelve cubic vertices. After eliminating shorter cycles, a simple cubic graph of girth at least six would need at least fourteen vertices by growing two levels from the ends of an edge. Thus a pentagon exists. Its five outside neighbors are distinct. Some two of them are adjacent, since otherwise their ten remaining incidences would have to fit on at most two more vertices. They come from nonconsecutive vertices of the pentagon. Swapping two attachments makes these consecutive and creates a square. All terms now reduce to smaller graphs.

Finally set $v_i=T_i(x_a)$ and solve $Gc=v$. The squared residual is $\|M_k\|^2-v^t c$. Positivity of the compact real form makes a zero residual an equality of tensors. Run `python3 check_axes.py --cross-check` to repeat the calculation with a different order of graph reduction. The program tests arithmetic conditional on the input tables and trace identities.

## 3. Where this leads

The [next calculation](Fourth.md) and [degree-seven check](LocalSupport.md#character-and-degree-seven-checks) obtain the seventh and eighth moments and prove positivity through degree four assuming equality of closed diagrams through 32 vertices and a positive real form. [An example with no axis](Counterexample.md) explains why some familiar positivity conditions alone are insufficient. [The commutator argument](AxisConstruction.md) would give real points from stronger transfer hypotheses.

The selector in §1 uses an existing axis. It explains the target degrees in the reference algebra. Using an axis to build the proposed distribution in a competitor would assume the very thing we seek to prove.
