# Check of the single-coefficient reduction

**Scope.** This report concerns the earlier bounds of 30 and 25. The [single-trace calculation](Anchor.md) lowers the independence bound to 14. The large genus in the recognition argument serves a separate purpose.

I checked the Chebyshev estimate, graph costs and fourth-pole method independently. The calculation tests the **full rational function** multiplying $\prod_i q_i^2$ with freely varying marked points. Equality at a single configuration would not justify any collision. I use the normalized invariant bilinear pairing of [Carpi and Codogni, equations (14)–(17) and Definitions 3.1–3.2](https://arxiv.org/pdf/2605.26972#page=12). Their [Theorem 3.5](https://arxiv.org/pdf/2605.26972#page=18) allows the ordered Laurent operations on rational functions. No interchange of multiple residues at coincident poles is needed.

## Fourth poles and current signs

Write $D=196884$, $t=\dim V_1$, $\partial=L_{-1}$ and $B(a,b)\mathbf1=a_{(1)}b$ for currents. With vacuum norm one, $(a,b)=-B(a,b)$. Currents are quasiprimary by vacuum translation. Since $L_1\partial a=2a$, weight two splits orthogonally as $\ker L_1\oplus\partial V_1$. In particular $(\partial a,\partial b)=-2B(a,b)$. Differentiating $B(a,b)/(z-w)^2$ in both arguments gives the fourth pole **$-6B(a,b)$**. The other summand has fourth pole the invariant form by quasiprimary adjunction, and mixed fourth poles vanish. Thus the fourth-pole operator relative to the sewing metric is $K=1\oplus3$.

An open chain of $r$ sewn pairs uses $r-1$ fourth poles and leaves the inverse pairing with $K^{r-1}$ on one end. Closing it gives $D+(3^r-1)t$. With 30 reserved pairs, a cycle of length $k$ and $30-k$ singletons supply
$$
p_k(t)=(D+(3^k-1)t)(D+2t)^{30-k},\qquad 1\le k\le30 .
$$
The degrees run from 30 down to 1. Their span is the hyperplane $p(D)=3^{30}p(0)$ inside degree at most 30. The 30 distinct dimensions including zero can be prescribed arbitrarily by adding $D$ to the interpolation nodes and specifying that last value. I independently computed $\det(p_k(t))=645859782\bmod 1000000007$ in increasing dimension and increasing $k$ order, using the [dimension list](../free-points/currents.txt).

For open chains of lengths two and one, subtract and divide by two to isolate the inverse metric on $\partial V_1$. The stronger **genus 30** argument passes. At every term of the tensor expansion, there are at least two spare handles since $30-2\cdot14=2$. At any spare count $m\ge2$, the analogous basis spans the polynomials of degree at most $m$ with $R(D)=3^m R(0)$. Thus $t(D-t)$ is always available. This gives exactly the same factor across the tensor expansion and all rows, with no preliminary projection to one dimension. Each isolated bilocal is one half of the mixed derivative of its current counterpart in the sewing normalization. The full mixed derivative loses no information. A current correlator decays at least as $z^{-2}$ in any variable separately by quasiprimary adjunction. Differentiations in other variables preserve this property. Recover the rational primitive in one variable at a time by setting its limit at infinity to zero. This also proves injectivity on linear combinations. Thus 30 pairs in total recover the genus-14 current tests up to this common column multiplier. The signs are consistent with the negative current metric in the [independent prism calculation](GenusReferee.md).

## Chebyshev estimate

Use $d=D-2$ and the notation $x=c x_0+s z$, $x_0=(p-q)/\sqrt2$, $y_0=(p+q)/\sqrt2$, $A=2\sqrt2$ for perpendicular normalized Ising directions $p,q$. Here $z$ is uniform on the unit sphere in $W=\{\omega,x_0\}^\perp$, $s^2+c^2=1$. The identities $x_0^2=Ay_0$, $x_0y_0=Ax_0$, $\|\operatorname{proj}_W y_0\|^2=23/24$ yield the exact formula
$$
\frac{\mathbb E(x^2-Q(x)x,y_0)}{A}
=c^2+s^2\frac{D-25}{24d}
-3c^2s^2\frac{23}{24d}+s^4\frac{3\cdot23}{24d(d+2)} .
$$
Indeed the full trace of $L_{y_0}$ is $D(\omega,y_0)/6$, and deleting the $\omega$ and $x_0$ directions subtracts $(\omega,y_0)/3+A$. The last term uses the fourth spherical moment with $y'=\operatorname{proj}_W y_0$. The contraction is $3\operatorname{tr}_W L_{y'}/(d(d+2))=-3A(23/24)/(d(d+2))$, since the full trace and $\omega$ entry vanish. This confirms the weaker stated lower bound $1-.9584/576$ for $s\le1/24$.

On the primary sphere $a^2\ge1/3$ by the fixed stress projection. On $[-1,\infty)$ extend $T_N(t)-1$ from $t\ge1$ by zero below 1. This gives a convex nondecreasing function bounded by $1+T_N(t)$. Convexity follows immediately by expanding $T_N(1+h)=\cosh(N\operatorname{arcosh}(1+h))$ using the even powers of $\sinh$ in the multiple-angle formula. The conditional lower bound for $a^2$ follows by Cauchy–Schwarz before applying Jensen to that convex extension. Integrating at angles $0\le\theta\le\arcsin(1/24)$ gives mass at least $24^{-d}/(\pi d)$, since $d\theta\ge d(\sin\theta)$ there.

With $N=G-31$, $L=8(1-.9584/576)^2$, I recomputed
$$
 N\operatorname{arcosh}\left(1+\frac{2(L-H)}{H-1/3}\right)-d\log24-\log(16d)
$$
as $87.31695\ldots$ for $G=2952000,H=1270/161$ and $31.43234\ldots$ for $G=3100000,H=2.81^2$. These exceed the needed logarithms. The [rational checks](check_global.py) also pass. The stronger threshold depends on [my local argument](Local.md). The second estimate uses the older bound independently.

## What is determined

Each term in $a^2=\|x^2\|^2-Q(x)^2$ costs two cubic vertices. Spherical moments contract primary indices. Projecting off the stress direction can only reduce this cost since $(\omega,uv)=2(u,v)$ and $\omega^2=2\omega$. For a connected graph with $2m$ trivalent vertices, cutting the complement of a spanning tree leaves $m+1$ pairs. Double poles combine siblings and a fourth pole contracts the last edge. Dimension loops are known. Disconnected components may be multiplied **after** equality of individual connected measurements is obtained. This determines the scalar from the rational function, without claiming that the scalar itself depends linearly on the function. A linear relation against the 71 standard examples must first be reduced to equality against Moonshine by the current-dimension selector and vacuum normalization. Only then can those products be taken.

The implication is conditional. To deduce existence, one still needs to force the tested coefficient into the stated span, or provide a strong enough direct lower bound on the polynomial average.


## Improving the rank bound to genus 25

There is no need to spend two handles on every power of the current dimension. For a product $P$ of prisms, let $k$ be the number of current pairs in its construction. In the open-chain expansion spend at most $2k$ handles on that part. For each $r\ge0$ with $r+2+2k\le g$ use the remaining handles to realize
$$
 R(t)=t^{r+1}(D-t).
$$
This is available at every spare count by the same interpolation. Hence the linear measurement $t^{r+1}(D-t)P$ is available on $B_g$. The empty prism product uses only closed pads. Use the following 70 rows.

| $P$ | $1$ | $p_4$ | $p_6$ | $p_7$ | $p_8$ | $p_9$ | $p_4^2$ | $p_{10}$ |
|---|---|---|---|---|---|---|---|---|
| $k$ | 0 | 5 | 7 | 8 | 9 | 10 | 10 | 11 |
| Largest $r$, starting at zero | 23 | 13 | 9 | 7 | 4 | 2 | 3 | 1 |

Here $p_j$ denotes the prism in [Free.md](../free-points/Free.md). The [independent check](check_rank25.py) uses only the [audited entries](GenusReferee.md). Ordering rows by cost $r+2+2k$, then lexicographically by the script labels, its determinant on entries 1 through 70 is $365535384\pmod{1000000007}$. Every row vanishes on Moonshine. Closing all handles on Moonshine gives $D^g\ne0$. Therefore all 71 rational functions are independent for **every $g\ge25$**. This is a sufficient bound. No lower bound on the necessary genus follows.
