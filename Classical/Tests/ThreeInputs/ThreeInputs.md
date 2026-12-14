# When one missing direction forces 96,256

**Classical argument for expert review, 13 December 2026.** This AI-generated proposal assumes the [positive primary table](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md) of dimension 196,883 and its [mixed trace identities](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/Local-algebra-next.md#the-equations-on-the-traceless-space) through four, together with the fifth trace when an input repeats. No group action is assumed.

Pick **any** real unit vector $u$ and any real number $x$. Write $F_a b=a*b$. Delete the eigenspace of multiplication by $u$ at $x$ and call the remaining space $D$. Form

$$
 D=\operatorname{im}(F_u-xI),\qquad
 D_2=D+D*D,\qquad D_3=D_2+D*D_2.
$$

Products of subspaces mean their linear span. In $D_3$ every product uses at most three inputs from $D$.

**Claim.** If $D_3$ misses even one direction, then

$$
 x^2=1/564,\qquad u*u=92x\,u.
$$

Conversely these equalities imply $D=D_2=D_3$ with dimension 100,627. The other 96,256 directions are exactly the deleted eigenspace. Reversing all of them and fixing $D$ preserves multiplication. The projector onto the deleted space gives a third solution of the [original quadratic equation](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/ThirdSolution.md).

The [earlier argument](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/OneMissing.md) started with a stationary direction and used two inputs. Here the direction is arbitrary. The fifth trace supplies the extra information needed to prove stationarity. This tests for the Ising type of sign. **We do not yet know whether every table has a pair $u,x$ that passes the test.**

## How the missing direction constrains multiplication

Write

$$
V=F_u,\quad T=V-xI,\quad v=u*u,\quad w=u*v,\quad
\beta=(u,v),\quad b=(v,v).
$$

Let $y\perp D_2$ and $Y=F_y$. Then $Vy=xy$ and $TYT=0$ by symmetry of the cubic. Taking the trace against each slice gives

$$
116 F_v y=(40/3+3152x^2)y+\tfrac{1930}{9}(u,y)u .
$$

The left side is killed by $T$ since $F_v y=YVu$ and $Yu=xy$. If $Tu\ne0$, this gives $(u,y)=0$. If $Tu=0$, then $F_v=xV$ and pairing with $y$ forces $y=0$. In particular $y$ is perpendicular to $u,v,w$.

Set $c=10/87$, $d=788/29$ and $m=c+dx^2$. We have $F_v y=my$. The fifth trace gives a further scalar action. For every $p$,

$$
0=\operatorname{tr}(T Y T F_p V)
=(10\beta/3-26mx+568x^3-280x/3)(y,p)-14(F_w y,p).
$$

To expand this trace, a term pairing $y,p$ together in one product contributes $(F_w y,p)$. In the other trees the path between them has copies of $u$ or $v$ attached, acting on $y$ by $x$ or $m$. A metric pairing of $p$ with $u$ leaves $(y,v)=0$. The three copies of $u$ remove the alternating ambiguity. Thus $F_w$ is scalar on the entire space perpendicular to $D_2$.

Now choose a unit $z\perp D_3$ and write $Z=F_z$. For $a=u,v,w$ denote the scalars by $p_a$ and put $S_a=F_a-p_a I$. We have $p_u=x$, $p_v=m$. The image of each $S_a$ lies in $D_2$ by symmetry. Therefore

$$
 T Z S_a=0,\qquad S_a Z T=0 .
$$

This is the only use of products with three inputs. We have made no assumption about products of two elements of $D_2$.

Tracing $T Z S_a$ against each slice gives

$$
 F_{u*a}z=(c(u,a)+dxp_a)z.
$$

Indeed the coefficient of $F_{u*a}z$ is $-116$. The coefficient of $xp_a z$ is $992/3-1798+13858/3=3152$, and the surviving metric coefficient is $40/3$. In particular

$$
 p_w=n=c\beta+dxm,\qquad F_{u*w}z=h z,\qquad h=cb+dxn.
$$

We leave $j=(z*z,v*v)$ unknown. No scalar action of $v*v$ on $z$ has been established or used.

## The cancellation

Define $P(q)=(z*z,q)$ and $L(a,r,t)=\operatorname{tr}(S_a Z S_r Z F_t)$. For $a,r,t$ among $u,v,w$ each trace used below is zero because $a$ or $r$ is $u$. Parentheses specify every product.

$$
\begin{aligned}
L(a,r,t)={}&568 p_a p_r p_t
 +4P(a*(r*t))-22P(r*(a*t))+4P(t*(a*r))\\
&+98p_a P(r*t)-106p_rP(a*t)-18p_t P(a*r)\\
&+\tfrac{10}3(a*r,t)+\tfrac{10}3p_t(a,r)
 -10p_a(r,t)-\tfrac{260}3p_r(a,t).
\end{aligned}
$$

This is the cyclic fifth trace with the two scalar shifts expanded. A product with both $z$ slots together gives $P$ of a bracketed triple. With $z$ in the middle it gives $p$ of one leaf times $P$ of the other pair. With $z$ on two distinct outside pairs it gives the product of three scalars. The two copies of $z$ remove the alternating ambiguity.

Write $L_{art}=L(a,r,t)$. The three equations $L_{uuu}=L_{uuv}=L_{uvu}=0$ are linear in $\beta,b,j$ after the above substitutions, with determinant $-65000/841$. Their solution is

$$
\begin{aligned}
\beta&=6x(146828x^2+1963)/145,\\
b&=2(662047452x^4+7452657x^2+1025)/2175,\\
j&=2(2505484044x^4+25250349x^2-6325)/37845.
\end{aligned}
$$

The next four traces involve four new entries. Set $G=(v,w)$, $D'=P(u*(u*w))$, $E=P(v*w)$ and $L'=P(u*(v*v))$. Their coefficients are

| Trace | $G$ | $D'$ | $E$ | $L'$ |
|---|---:|---:|---:|---:|
| $L_{uuw}$ | $10/3$ | $-18$ | $4$ | $0$ |
| $L_{uwu}$ | $10/3$ | $8$ | $-22$ | $0$ |
| $L_{uvv}$ | $10/3$ | $0$ | $-18$ | $4$ |
| $L_{vuv}$ | $10/3$ | $0$ | $8$ | $-22$ |

The rows are dependent. Eliminating all four unknowns and substituting the first three answers gives

$$
0=-4L_{uuw}-9L_{uwu}+11L_{uvv}+2L_{vuv}
=-\frac{84456}{4205}x(564x^2-1)(2343x^2+25).
$$

At $x=0$ the formulas give $j-m^2+b/3=-28/841$. This is impossible by [Norton's inequality](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md#2-why-all-the-energies-are-nonnegative) on the full algebra applied to $v,z$. Indeed $(v,z)=0$, $v*z=mz$, and the energy terms in the product of their squares contribute $b/3$.

For real $x$ the remaining possibility is $x^2=1/564$. Substitution gives $\beta=92x$ and $b=\beta^2$. The latter means $\|v-\beta u\|^2=0$, proving stationarity directly. The [sharp equality calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md#4-the-mixed-products-at-equality) supplies the sign, its two spaces and the converse. In that normalization $u/x=48e-\omega$ for a charge-$1/2$ axis $e$.

## How to check the calculation

The [independent expansion](check_three.py) uses SymPy 1.14.0 to expand the original trace terms over the rationals. The [second check](check_cancellation.py) starts from the displayed formula for $L$ and uses only the Python standard library. Neither script searches for the initial direction. The [two-round proof](TwoRounds.md) uses a slightly larger span and a different elimination.


## A single matrix to test

One may fix $x=1$ and allow $u$ to vary without a length constraint. Indeed the zero vector gives the whole space, and for $u\ne0$ dividing $u$ and $x$ by $\|u\|$ preserves $D$. Conversely both permitted unit-vector cases have $x\ne0$ and can be rescaled to $1$.

Let $M$ send $a\otimes b$ to $a*b$. Use the real adjoint $M^t$ and set

$$
\begin{aligned}
 C_1&=(F_u-I)^2,\\
 C_2&=C_1+M(C_1\otimes C_1)M^t,\\
 C_3&=C_2+M(C_1\otimes C_2)M^t .
\end{aligned}
$$

The range of $C_i$ is exactly $D_i$ with $D_1=D$. In fact if the columns of $B$ span a space, $BB^t$ has the same range, and concatenating two column families adds their Gram operators. The tensor products in the display take all possible products of columns.

Thus $C_3$ is a positive semidefinite matrix polynomial of degree at most six. Its nullity is always **zero or 96,256**. It is singular precisely at the real centered Ising vectors $u=48e-\omega$. The change of scale here explains why the search can be made with one unconstrained real vector. The displayed expression is symbolic and does not require materializing the enormous tensor-product matrices.
