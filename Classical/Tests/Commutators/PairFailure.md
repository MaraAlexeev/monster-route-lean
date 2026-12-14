# Why the simplest construction loses every axis

The [plane theorem](Circle.md) starts with matrices and asks how far they are from commuting. Can we actually make the matrices? Yes, in order two, using only the multiplication table. But this natural choice has **no common eigenvector at all**, even in the known Moonshine example.

We use the fourth and fifth tensors in [the earlier calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/SixthFromRanks.md), returning to the original primary product. Here is a check using the short trace formulas and [axis spectrum](AxisCubic.md). Write $N=196883$, $A=13858/3$, $n=47/192$, $b=23/12$. In this normalization an axis gives $a=e-\omega/48$, so $a*a=ba$, $(a,a)=n$.

## Two tensors that give the right identities

For $q=(x,x)$ and $v=x*x$ take the symmetric polarizations of
$$
 M_4(x^4)=\alpha q^2+\beta(v,v),\qquad
 M_5(x^5)=c q f(x,x,x)+d f(v,x,v),
$$
where tensor powers are abbreviated and
$$
\begin{aligned}
 \alpha&=269/58275800174592,& \beta&=367/796435935719424,\\
 c&=15/2365173384863744,& d&=401/624405773604028416 .
\end{aligned}
$$
View $M_4$ as a matrix on $W=\operatorname{Sym}^2 P$ and $M_5$ as mapping $W$ to symmetric triples. For $K(H)=\sum_i F_i H F_i$, polarization gives
$$
 3M_4(H)=\alpha(2H+\operatorname{tr}(H)I)+\beta(2K(H)+F_{mH}).
$$
The [pair decomposition](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SignRank.md#1-basic-spectral-estimates) splits $W$ into the metric line, the slice space and the two remaining eigenspaces of $K$ at $h=155/3$ and $\ell=-7/3$. Thus $M_4$ has strictly positive eigenvalues
$$
 E_0=\frac{(N+2)\alpha+2A\beta}3,\quad
 E_1=\frac{2\alpha+(1798+A)\beta}3,\quad
 E_j=\frac{2\alpha+2j\beta}3\quad(j=h,\ell).
$$

The two contractions of $M_5$ needed here are
$$
 mM_5=b M_4,\qquad \operatorname{tr}_{12}M_5=(n/b)m M_4 .
$$
For the first take the Hessian of the fifth polynomial, contract with each $F_y$, and divide by 20. With $V=F_x$, the Hessian of $f(v,x,v)$ is
$$
 4F_{Vv}+4V F_v+4F_v V+8V^3 .
$$
The first four trace formulas give coefficients of $q x$ and $Vv$ in the contracted vector respectively
$$
 \frac{6A c+8(2050/9)d}{20}=b\alpha,\qquad
 \frac{12c+(4A+8\cdot899+8\cdot644/3)d}{20}=b\beta.
$$
For the second contraction take the ordinary Hessian trace. The coefficient of $f(x,x,x)$ after division by 20 is $[(2N+12)c+8(A+899)d]/20=n E_1/b$. This proves both equations by polarization.

Set $Y=M_5 M_4^{-1}$. Inserting a vector into one output slot gives endomorphisms of $W$ self-adjoint for the inner product defined by $M_4^{-1}$. The output of $Y$ is fully symmetric, $mY=bI$ and $\operatorname{tr}_{12}Y=(n/b)m$. Multiplying $Y$ by 48 gives exactly the hypotheses of the plane argument at order two, before the condition on commutators.

## Failure on every possible axis

A common eigenvector would give $a$ with $a*a=ba$, $(a,a)=n$ and $Y(a^2)=a^3$ by the first part of the plane argument. Thus we would have
$$
 S=(a^3,M_5 M_4^{-1}a^2)=n^3.
$$
But the [exact calculation](pair_obstruction.py) gives
$$
 \frac S{n^3}=\frac{966662554589}{56223891608885}<0.018 .
$$

To reproduce it, take an orthonormal eigenbasis for $F_a$ with multiplicities $1,96255,4371,96256$ at $b,-1/24,11/24,1/48$. For a unit eigenvector $u$ of eigenvalue $t$, put $r=n$ on the radial line and $r=0$ otherwise. The components of $aa^t$ on the four pair spaces are diagonal in this basis. Their entries at $u$ are
$$
 d_0=n/N,\quad d_1=bt/A,\quad
 d_h=\frac{t^2-A d_0-899d_1-\ell(r-d_0-d_1)}{h-\ell},
 \qquad d_\ell=r-d_0-d_1-d_h.
$$
Indeed $K(aa^t)=F_a^2$. The eigenvalue of $M_4^{-1}a^2$ as a matrix is therefore $\sum_j d_j/E_j$ with $j=0,1,h,\ell$. Multiply it by $M_5(a,a,a,u,u)$ and sum with those multiplicities. On the radial line the latter is $c b n+d b^3$. Elsewhere it is
$$
 \big[c n(b+3t)+d(4t^3+4bt^2+2b^2t)\big]/10 ,
$$
obtained from the quadratic coefficient in $M_5((a+\varepsilon u)^5)$.

By [the two-form theorem](TwoForms.md) the commutators span at least three dimensions. In Moonshine these low moments are genuine averages over the axes. Using them to represent multiplication on just the quadratic functions loses information about individual axes. This is why the construction using [fifth powers](VectorSelector.md) deserves a separate test.
