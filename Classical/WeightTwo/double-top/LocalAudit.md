# Independent check of the slope bound

**Verdict.** I find the local argument for $a>\sqrt{1270/161}$ sound under the [stated unitary VOA hypotheses](Global.md). This is an AI calculation for human review. The sharpness example is a five-dimensional algebra. It makes no assertion concerning a second holomorphic VOA.

## Stationarity and contractions

Since $a>0$, the normalized transverse component of $x^2$ depends smoothly on $x$. A critical value of the maximum over the second unit vector therefore gives a stationary pair. Rotating $x,y$ to first order by $y,-x$ gives $2(xy,y)=(x^2,x)$. The remaining components give the two equations in [Local.md](Local.md). Expanding the cubic difference after rescaling gives $5\lambda/4$.

The cap estimate applies to the **sum** of both losses. First trap each point in a radius $.156$ cap. Then use the lower quadratic coefficient at $.156$ on both caps. Their combined loss below $.0572$ yields $\|l\|^2+\|m\|^2<.156^2$. One has
$$
(A+B-I)^2+(A-B)^2=I+2(A^2-A+B^2-B)\le I
$$
without a joint eigenbasis. Squaring the two bounds on $T\sqrt{T^2+4Z^2}$ and subtracting $T^4+4T^2 Z^2$ gives positive quadratic forms in $T^2,Z^2$. I reran [the rational check](check_local.py). The smallest excluded lower bound was $890379/15441920>.0576$. The $4B$ row gives $154007/2895360<.057$, so discarding that row here would be incorrect.

## Projection into the exceptional algebra

Write $O,E$ only for the odd and even spaces of the involution **on the 4B subalgebra**. Take orthogonal projections in the whole weight-two space. Then $(X_oY_e,i)=0$ and $(X_o^2,j)=0$ follow from $OE\subset O$ and $OO\subset E$. There is no need to know where $ij$, $i^2$ or $j^2$ lie. In particular the residual $i$ can have an even component in the subalgebra. Likewise $j$ can have an odd one.

Since $(X,Y)=0$ and $(X_o,Y_e)=0$, we have
$$
(Y,i)+(X,j)=(i,j),\qquad
(R,i)+(P,j)=-(z,i)-(X_o-P,j).
$$
The first identity gives the factor $-\lambda/2$ in the tested equations. The second controls the two rank-one corrections together. The estimate for $X_o+3i/4-P$ follows by Pythagoras. Also $-I\le A-B\le I$ as a difference of positive contractions. At the worst bounds $k=3.97$, $Z=.17$, $T=.1$, the two diagonal coefficients are $24933/20000,197/100$ and the mixed right-hand coefficient is $1437/500$. Four times the determinant is $781863/500000>0$. This forces $i=j=0$.

## Verifying the table by substitution

Let $S_i$ and $D_i$ denote half the sum and half the difference of the two axes in pair $i$, in norm-one coordinates. Read [Castillo-Ramírez, Table 1 and Proposition 2.3](https://www.degruyterbrill.com/document/doi/10.1515/jgt-2012-0048/pdf#page=5) with products multiplied by four. Each of the two triples containing $r$ is $2A$. Its relations give
$$
rS_i=r/2,\quad rD_i=D_i,\quad
S_i^2=(5/2)S_i-r/4,\quad
D_i^2=(3/2)S_i+r/4,\quad S_iD_i=2D_i.
$$
Across the two pairs the products are $S_1 S_2=r/16$, $D_1D_2=0$, $S_iD_j=D_j/8$ when $i\ne j$. Consequently $S_i-r/8$ has zero product with $S_j-r/8,D_j$ for $i\ne j$. Its squared norm is $35/64$, while that of $D_i$ is $7/16$. Normalization gives the stated table. On the odd circle the squared slope is $59/14+13h-(23/2)h^2$, with interior maximum $1270/161$. The endpoint values fall below the cutoff. [Proposition 3.11](https://www.degruyterbrill.com/document/doi/10.1515/jgt-2012-0048/pdf#page=16) lists just the five norm-one idempotents before product rescaling.

This check concerns the slope proof. The additional observation on parity involutions is unnecessary for it.
