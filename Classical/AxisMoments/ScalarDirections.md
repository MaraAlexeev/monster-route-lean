# What if the two sides act only by scalars?

[How to count directions](EqualDivisions.md) · [Checks](check_moving.py)

**Classical draft · 12 December 2026.** AI-generated argument for review. The [73-direction theorem](EqualDivisions.md) counts the directions in $D$. What could go wrong with counting the entire tangent space? Use the same setting and notation. When both endpoint actions are scalar on $T$, $D=0$. In this case we can still constrain how the products must distribute across the intermediate energies.

In the scalar case, take $U=T$ and let $p,q$ be the components of $e,f$ in the active ideals. Each ideal is a line by the lifting in §1 there. More generally the calculation applies to a rectangular block $U\subseteq T$ on which stresses $p\in A$, $q\in B$ act as identity, with the projections of $U^2$ to $A,B$ lying in $\mathbb Rp,\mathbb Rq$ respectively. For example, take a common range of a primitive projection on each side of the two Jordan images. The compression of each image to its own primitive projection is scalar. Indeed if $P$ is such a projection, then $PYP$ is in the Jordan image by twice taking anticommutators and subtracting the single anticommutator. Spectral interpolation inside this corner excludes nonscalar compressions. Also $PYP$ corresponds on the active ideal to the orthogonal projection to the primitive stress line, since the operator $Y\mapsto PYP$ is a polynomial in the self-adjoint operator $Y\mapsto PY+YP$. The kernel ideals contribute nothing.

Let $c=2(p,p)$, $d=2(q,q)$ and take an orthonormal basis $x_i$ of $U$, of size $m>0$. Then $1\le c,d\le12$. The upper bound follows from orthogonality and total charge on each side. For the lower bound, each $x_i$ is primary of energy one for $p$ and $q$. For an energy-one unit primary the Gram matrix at level three on $D^3,L_{-2}D,L_{-3}$, where $D=L_{-1}$, is

$$
\begin{pmatrix}144&48&24\\48&16+c&10\\24&10&6+2c\end{pmatrix}.
$$

Thus $(D^3-4L_{-2}D+2L_{-3})x_i$ has squared norm $24(c-1)$.

Write

$$
x_i x_j=\delta_{ij}(2p/c+2q/d)+B_{ij},\qquad
 \lambda=2/c+2/d,\qquad S=\sum_i B_{ii},\qquad V=\sum_{ij}\|B_{ij}\|^2 .
$$

Here the $B_{ij}$ are the interior terms. Put $W=\sum_i(x_i)_{-1}x_i$. The [weight-four Gram formula](RankIdentity.md#why-a-voa-gives-these-bounds) gives

$$
\|W\|^2=\lambda m^2+(2+\lambda)m+\|S\|^2+V.
$$

Project $W$ onto the vacuum descendants $L_{-4}\mathbf1,L_{-2}^2\mathbf1$ of $p$. Their Gram matrix and pairing vector are

$$
\begin{pmatrix}5c&3c\\3c&c(c+8)/2\end{pmatrix},\qquad m(3,3).
$$

Indeed $L_n^p (x_i)_j x_i=(L_0^p+n-1)(x_i)_{n+j}x_i$ for $n>0$ by the weight-one primary commutator for $p$ and the $L_0^p$ commutator. This gives the first entry immediately and the second by applying $L_2^p$ twice. The projection has norm squared $m^2 g(c)$ for $g(c)=9/(5c)+72/[5c(5c+22)]$. The same holds for $q$ with $d$. Another orthogonal projection to $p_{-1}q$ has norm squared $4m^2/(cd)$ from pairing $m$ and squared norm $cd/4$.

Finally $S$ is an ambient primary of grade two perpendicular to $p,q$. Its ambient descendants $L_{-2}S,L_{-1}^2 S$ are orthogonal to all previous states by adjunction, since the ambient positive modes in question reduce those states into the two stress lines or zero. Their Gram matrix and pairings are

$$
\|S\|^2\begin{pmatrix}20&12\\12&40\end{pmatrix},\qquad \|S\|^2(4,6).
$$

The projection contributes $49\|S\|^2/41$, also valid if $S=0$. In total, writing $D(c,d)=g(c)+g(d)+4/(cd)-\lambda$,

$$
V\ge D(c,d)m^2-(2+\lambda)m+\tfrac8{41}\|S\|^2.
$$

In the scalar endpoint case with $m\ge144$ this implies $V\ge6384/41+(8/41)\|S\|^2$. Indeed for $r=1/c,s=1/d$ the coefficient $D$ is the sum of $(10r^2-r)/(5+22r)$, its counterpart in $s$, and $4rs$. The right side is increasing in both variables for $m\ge6$ and $r,s\ge1/12$. At $c=d=12$ it is increasing with $m\ge144$.

## Pure products and equality

For a pure block, $c=d$. To see this, take a curve with $e'=x$ a unit vector in that block. Twice differentiating $e^2=2e$ gives $(1-H)e''=x^2$. Differentiating once more and pairing with $x$ gives $(x^2,e'')=0$. Its endpoint contributions are $-2/c+2/d$ and there is no interior term. Thus the preceding inequality gives

$$
m\le \frac{c(5c+22)}{22-c}
$$

where the last expression is strictly below two on $[1,\sqrt2]$, and strictly below $c^2$ on $[\sqrt2,12]$ by $c^2-17c+22<0$ there. Hence $m\le c^2$ with equality only at $m=c=1$.

Decompose the two identities into orthogonal primitive projections successively by spectral interpolation. The common ranges give orthogonal blocks, and empty blocks use no dimension. Summing $m_{ij}\le c_i d_j$ gives $\dim T\le144$ whenever $T^2\subseteq A+B$. Equality requires both active charges to total twelve, all pairs occupied, and every primitive charge and every block dimension to be one.

In the oscillator control the blocks are precisely the matrix entries and attain equality. In the generic mixed control the tangent splits and has smaller dimension. Neither the argument nor these tests force a real point. The remaining obstruction to the general bound is the scalar endpoint case with nonzero interior products. The lower bound on their total squared size has no matching upper bound here. In particular the estimate does not show that even one direction belongs to $D$.
