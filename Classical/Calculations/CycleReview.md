# The cycle can be lowered, with a different perturbation

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research second review of [Frame](Frame.md) §§1, 3, 5 and [ReviewerTwo](ReviewerTwo.md) §4. The first error is a sign in the second variation. The advertised lift exists but goes uphill. A one-slot curve repairs the conclusion. The last section gives an independent spectral obstruction for a minimum in an unmarked table.

## What passes

The commuting criterion passes. The bound on the Rayleigh quotient factors as $(t^2-8)(t^2+16)\le0$. In the equality argument $x^2=L_x^2j$ gives the fourth moment even without associativity. Saturation forces each active character to have length $\sqrt8$, with parallel or orthogonal active pairs. The two signs have weight $1/16$ each. The final cubic average is correct. The product of 48 orthogonal unit lines with basis squares $4e_i$ realizes all these equalities.

The edge signs, first nonzero 24-leaf obstruction and generic rotation argument pass. Here “rotate” means conjugate by an orthogonal transformation of the underlying 24 coordinates. In §5 the cross contraction is $\sum_{ij}\operatorname{tr}((A_iA_j^t)^2)$. Expanding the Frobenius squares gives exactly the claimed coefficient. I reran [block_check.py](block_check.py) and got $24,632/25,0$ for the three examples.

## The sign and the lift

Write $Y$ for a unit momentum with $Y^2=vv^t$, $\|v\|=2$, $AY=(v^tAv/2)Y$ on the matrix algebra. These are the [reference products](MixedSplit.md). Put $a_i=v_i v_{i+1}$ and $b_{ij}=(E_i E_j,Y^2)$. The stationary gradient $4E_i$ is correct. In the gap for $E_i+t r_iY,E_j+t r_jY$, the two squares contribute **$+4r_i r_j a_i a_j$** at order two. The squared product subtracts $2r_i r_j(a_i a_j+b_{ij})$. Thus after orthonormalization the coefficient is
$$
(6-\|a\|^2)\|r\|^2+(a\cdot r)^2-r^t b r.
$$
For the proposed half-sum and three equal speeds it is $9+9-10=8$. Evaluating the product directly at $t=10^{-3}$ with inverse-square-root Gram normalization gave $(D-24)/t^2=7.9999760$.

The support argument for the implicit lift is valid. The two cross monomials times linear forms supply five distinct cubics. The two sums of squares times linear forms supply the remaining five modulo those. Corrections start in order two and the stationary gradient on orthonormal lists makes them irrelevant to this coefficient.

**Every ordering of a shortest-vector frame resists this test.** Split $v=(l,h)$ by bipartition, with $L=\|l\|^2\ge R=\|h\|^2$, $L+R=4$. For unit $r$, write $B$ for the off-diagonal block of $\sum r_i E_i$, with Frobenius norm one. Then
$$
r^t(b-aa^t)r=\|Bh\|^2+\|B^tl\|^2-(l^tBh)^2\le\max(L,R,4-LR)=L.
$$
Indeed use orthogonal bases starting along $l,h$ to obtain the three displayed coefficients and zero on the remaining entries. The case $R=0$ is immediate. For a shortest line distinct from the frame lines, $v_i^2\le1$ since its inner product with $2u_i$ has absolute value at most two by minimum length. Thus $\|a\|^2\le2R$ by summing over the two neighbors of each coordinate of $h$. Since $2R+L\le6$, the variation is nonnegative. A frame line itself has $a=0$. Different momentum lines decouple at order two because the matrix algebra acts diagonally on them.

Even the twisted part gives a strictly positive second variation, using only [the reference action (4)](../Reconstruction/Recovery.md). For twisted velocities $y_i$, write $A_i=L_{E_i}$ on this part, so $\sum A_i^2=I/2$. Expansion of the same gap sum, including Gram normalization, gives
$$
\tfrac{11}2\sum_i\|y_i\|^2+2\|\sum_i A_i y_i\|^2
-\sum_{ij}(A_i y_j,A_j y_i)-\sum_{ij}(L_{E_i E_j}y_i,y_j).
$$
Here $11/2=8-1/2-2$. Cauchy bounds the first subtracted sum by $\sum_i\|y_i\|^2/2$. The last operator matrix has diagonal block norm $5/4$ and only two other nonzero blocks per row of norm $1/2$. This leaves at least $11/4$ times the squared speed. The orthogonal summands of the matrix action decouple in this formula. Neither calculation controls higher orders in null directions.

## An exact replacement

Rotate the coordinates so that one fixed shortest momentum has
$v=(0,\sqrt{5/2},\sqrt{3/2},0,\ldots,0)$. This merely chooses the cycle. Let $F$ be the edge joining vertices 1 and 3. Keep every edge except $E_1$ and replace that edge by
$$
z=\frac{E_1+tY+cF}{\sqrt{1+t^2+c^2}},\qquad c=-\frac{\sqrt{15}}4t^2.
$$
The numerator is orthogonal to the other edges and to all their products. Indeed among two-step paths joining 1 to 3 the only one uses the deleted edge. The matrix part is a star and kills $Y$, so the numerator has zero cubic. Its square pairs only with $E_2$ among the retained edges, giving $2c+t^2\sqrt{15}/2=0$. This proves liftability exactly.

The sums of incident gaps against the retained edges are $2,7/4,3$ for $E_1,Y,F$ respectively. For $Y$ the value is $8-5/2-15/4$. The three cross terms vanish by the momentum decomposition and diagonal edge action of each gap operator. Hence
$$
 D-24=\frac{-t^2/4+15t^4/16}{1+t^2+15t^4/16}<0
 \quad(0<t^2<4/15).
$$
At $t^2=1/8$ this is $-17/1167$. Direct multiplication gave $D=23.9854327335$ and maximum absolute cubic entry below $10^{-15}$. The constant-value rotation path in Frame §5 now works from every cycle. This does not assert local descent at every orientation.

## A necessary spectral test without a marked subalgebra

Let $U$ minimize $D$ over cubic-zero 24-planes, choose any unit $x\in U$, put $W=U\cap x^\perp$, $m=23$, and set
$$
 H=(W+\operatorname{span}\{uv:u,v\in W\})^\perp,\qquad
 K=\sum_{i=1}^m(L_{w_i^2}-L_{w_i}^2),\qquad \alpha=(Kx,x)
$$
for an orthonormal basis of $W$. If primary planes are required, intersect $H$ with $j^\perp$. All spectra below are compressions to $H$, in increasing order. No smoothness of the plane locus is assumed.

**Claim.** For some $(w,s)\in W\times[0,\infty)$ with $\|w\|^2+s^2=1$,
$$
 \lambda_{25}\big(L_w+s(K-\alpha I)\big)\ge0.
$$
If $W$ is primary and the four trace laws hold, $s>0$. In particular some $u\in W$ satisfies $\lambda_{25}(K+L_u)\ge\alpha$.

For $t<\alpha$ define on the sphere of $H$
$$
 q(z)=\operatorname{proj}_W z^2,\quad g(z)=((K-tI)z,z),\quad
 B(z)=\|q(z)\|^2+\tfrac23\max(g(z),0)^3.
$$
A zero of $B$ with $f(z)=0$ gives an admissible replacement for $x$ costing at most $t$. Suppose every normalized combination in the claim with $t$ in place of $\alpha$ has at least $m+2$ strictly negative eigenvalues. At a positive critical point of this $C^2$ function put $w=q(z), s=\max(g(z),0)^2$ and $A=L_w+s(K-tI)$ compressed to $H$. Then $Az=\rho z$ with $\rho=\|w\|^2+s g(z)>0$. On the tangent space the Hessian is
$$
 4(A-\rho I)+2(Dq)^t Dq+4\max(g,0)(Dg)^tDg .
$$
The last two terms together have rank at most $m$, since $w\cdot Dq+s Dg=0$ there. All the negative eigendirections of $A$ are tangent. Thus every positive critical point has at least two negative Hessian directions.

For completeness, this forces the zero set to be nonempty and connected. The minimum has value zero. For any $\epsilon>0$, sufficiently close Morse approximations in $C^2$ have no critical point of index zero or one above $\epsilon$ by compactness and the strict Hessian conclusion. Choose a regular level between $\epsilon$ and $2\epsilon$ and uniform error below $\epsilon/2$. Its sublevel contains the zero set and is connected, since attaching handles of index at least two cannot merge components and the final sphere is connected. These sublevels lie in $\{B\le3\epsilon\}$. A separation of the compact zero set into two nonempty closed pieces would contradict this for small $\epsilon$. Oddness of $f$ and evenness of $B$ now yield the forbidden replacement. Taking $t\uparrow\alpha$ and a convergent subsequence of normalized certificates proves the claim.

Finally for a primary unit $w$, [the full traces](../OneDirection/PairRoute.md) give zero trace, second trace 4620 and fourth trace at most $216(8-1/3)+228=1884$ by the cubic-zero slope bound. Hölder gives $\operatorname{Tr}|L_w|\ge4620^{3/2}/\sqrt{1884}$. The negative eigenvalues contribute half that mass and each has magnitude at most $\sqrt8$. There are more than 1600 of them. Compression loses at most $23+276+1=300$, excluding $s=0$. The test supplies a restriction on every deleted slot, without assuming that initial tangent directions lift. Whether it forces a zero remains open.
