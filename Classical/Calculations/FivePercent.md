# An approximate test for a first charge-half axis

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research draft. Assume the four mixed trace laws and the positive real hypotheses of [GlobalPI](GlobalPI.md). Add **one gap in the stationary values of the cubic**. Every positive stationary value on the full unit sphere greater than $\sqrt{80/7}$ is four. This extra input comes from unitarity and Virasoro theory in the [VOA problem](../AxisMoments/RealDegree.md). I am not assuming it follows from four traces alone.

**Proposed result.** Fix any nonzero real primary input $x$. Let $W_x$ be the map taking $y$ to the alternating weight-three output, or its metric realization from the four laws. If **95 percent of its squared norm lies in some 100,627 output dimensions**, the algebra has a charge-half axis. In fact the same is true at rank 115,000 with a smaller tolerance. The axis need not be centered on the original line.

Precisely, normalize $x$ to unit length. Let $\eta_k(x)$ be the sum of squares of all but the top $k$ singular values of $W_x$, with zeros included. Without an axis,
$$
      \boxed{\quad k+5\eta_k(x)>116141\quad}
$$
for $0\le k\le196882$. In particular every such row has rank at least 116,142. Its tail after 100,627 exceeds 3,102.8 out of 61,008. Conversely a centered axis has tail zero there by the sharp theorem. Thus the **global** minimum tail is zero or above 3,102.8. This does not exclude arbitrarily small positive tails on other rows once an axis exists.

## 1. Tilt by the new cubic ceiling

Suppose there is no axis. By compactness and the extra hypothesis the real full cubic is bounded above by $m=\sqrt{80/7}$. The two-plane calculation in [SectionalGaps](SectionalGaps.md) scales with the cubic ceiling. For any real unit $u$ it gives
$$
                 \|u^2\|^2\le m^2/2+f(u)^2/2 .
$$
Use $j=\omega/2$ for the unit. Write $x^2=x*x+j/3$, $b=\|x*x\|^2$, $p=f(x)\ge0$ by orientation, $v=p^2$. Put
$$
 \delta=\frac1{3m},\qquad a^2=1-3\delta^2=233/240,\qquad
 u=ax+\delta j,\qquad B=\frac{m-2\delta}{a}.
$$
Then $u$ is unit, $u^2=a^2(x*x)+2\delta a x+j/3$, so
$$
 f(u)=a^3p+\delta(2a^2+1),\quad
 \|u^2\|^2=a^4 b+4\delta a^3 p+4\delta^2 a^2+1/3.
$$
At the formal values $p=B,b=B^2$ these expressions give $m,m^2$. The bound on $f$ yields $p\le B$, $B^2=51076/4893$. The two-plane inequality yields
$$
 b\le B^2-\frac{a^2}2(B^2-v)+\frac{\delta(3-2a^2)}a(B-p)
 \le B^2-\frac9{20}(B^2-v) .
$$
Indeed $B-p\le (B^2-v)/B$ and $a^2/2-\delta(3-2a^2)/(a B)=24551/54240>9/20$.

## 2. A shifted square on the input side

Use the notation of [GlobalPI §3](GlobalPI.md). Put $X=F_x$, $R=W_x^*W_x$, $S=I-xx^t$, and
$$
 U=I+6(X+pI/32)^2-\tfrac52R,\qquad T=SUS.
$$
For the projection $D$ on $196882-k$ trailing singular directions inside $x^\perp$, the same completion gives
$$
 196882-k-5\eta_k(x)\ \le\ 2\langle D,T\rangle-\|D\|^2
 \ \le\ \|T\|^2\le\|U\|^2-(x,Ux)^2 .
$$
The traces in GlobalPI expand the last bound to
$$
 H(b,v)=35014+6171b-36b^2-585bv/128+866961v^2/131072-183807v/128 .
$$
On $0\le b,v\le B^2<11$, $H_b>5300$ and $H_v>-1490$. First increase $b$ to the affine bound of §1. Along that line the derivative in $v$ is positive. Hence
$$
          H(b,v)\le H(B^2,B^2)<80741 .
$$
This gives the claimed strict estimate. At $k=100627$ the sufficient tail of $61008/20=3050.4$ fits with room to spare. If a rank-100,627 orthogonal projection on the output side captures at least 95 percent of the squared Frobenius norm, the top $k$ singular directions capture at least as much, by diagonalizing $W_x W_x^*$.

## Limits and next question

A random projection does not suffice. For a fixed row the expected fraction captured by a Haar-random rank-100,627 output projection is $100627/21296876$, less than half of one percent. Optimizing the output projection for a given row is elementary. Selecting the input is the actual question. The estimate gives a target for global information about a single primary direction and makes no claim that such a direction must exist. One axis supplies a sign under the earlier fusion argument. A perpendicular pair, or a different extension step, would still be needed for the full reconstruction by that route.

[Arithmetic checks](sectional_checks.py) · [Sharp row theorem](GlobalPI.md) · [Independent audit of that theorem](RowReview.md)
