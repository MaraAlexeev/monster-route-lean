# Two rounds from an arbitrary real slice

Classical calculation for review. Assume the Euclidean primary table, the mixed traces through four and the fifth trace with a repeated slot, in the normalization of [SharpSign](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md). Write $F_u x=u*x$.

For a unit real vector $u$ and a real number $x$, start with $D_1=\operatorname{im}(F_u-xI)$. Take two rounds of products, retaining the starting space at each round.

$$
D_2=D_1+D_1*D_1,\qquad D_4=D_2+D_2*D_2 .
$$

**Claim.** If $D_4$ is proper then $x^2=1/564$, $u*u=92x u$ and $D_1=D_4$ is the fixed primary space of an Ising sign. Conversely those numerical equalities give this outcome. No stationarity condition or closure assumption is needed. The starting space need not include $u$.

There is also a test with only two vector unknowns and equations of degree at most five, given below. Existence remains open.

## Propagating a scalar action

Put $V=F_u$, $v=u*u$, $w=u*v$, $T=V-xI$, $c=10/87$ and $d=788/29$. For any $z\perp D_2$ put $Z=F_z$. Then $Vz=xz$ and $TZT=0$. Tracing the latter against $F_y$ for arbitrary $y$ gives

$$
116 F_v z=(40/3+3152x^2)z+\tfrac{1930}9(u,z)u.
$$

Apply $T$. Since $F_v z=ZVu$ and $Zu=xz$, the left side vanishes. If $Tu=0$ then $F_v=xV$, and pairing the displayed equation with $z$ forces $z=0$. Thus in every case $(u,z)=0$. In particular $z$ is perpendicular to $v,w$ also, by self-adjointness of $V$.

Here is the polarized rule. Suppose $z\perp a,b$, $F_a z=p z$, $F_b z=q z$, and

$$
(F_a-pI)Z(F_b-qI)=0.
$$

Taking the trace against arbitrary $F_y$ gives
$$
F_{a*b}z=\big(c(a,b)+d p q\big) z. \tag{1}
$$
Indeed the two adjacent trees give $992pq/3$, the third traces subtract $1798pq$, the second adds $(13858/3)pq$ and the surviving metric term is $40(a,b)/3$. The opposite tree carries coefficient $-116$.

Set $\beta=(u,v)$, $b=(v,v)$. Define
$$
m=c+d x^2,\quad n=c\beta+d x m,\quad
h=cb+d x n,\quad j=cb+d m^2.
$$

The first display shows that $T_2=F_v-mI$ maps into $D_2$, since it annihilates $D_2^\perp$. We also need a uniform scalar action for $w$. For arbitrary $y\perp D_2$ and $p\in P$ the first fifth-trace calculation below, with the two $z$ slots replaced in order by $y,p$, gives
$$
0=\operatorname{tr}(T F_y T F_p V)
=(10\beta/3-26mx+568x^3-280x/3)(y,p)-14(F_w y,p).
$$
Indeed a tree with $y,p$ paired together gives $(F_w y,p)$. In every other tree the path from $y$ to $p$ has only copies of $u$ or $v$ attached, acting by $x,m$ on $y$. Metric terms pairing $p$ with $u$ leave a factor $(y,v)=0$. Hence $F_w$ acts on $D_2^\perp$ by one scalar.

Take a unit $z\perp D_4$. Since $D_1\subseteq D_2$ and $T_2$ maps into $D_2$, both $TZT_2$ and $T_2ZT_2$ vanish. Applying (1) to $u,v$ identifies the scalar for $F_w$ as $n$. Consequently $T_3=F_w-nI$ maps into $D_2$, so $TZT_3=0$ as well. By (1) the two bracketings have scalar actions
$$
 F_{u*w}z=h z,\qquad F_{v*v}z=j z.
$$
The equality $(u,w)=(v,v)$ accounts for the common term $cb$.

## Two orders in the fifth trace

Put $S_u=T$ and $S_v=T_2$. For $a,r,t\in\{u,v\}$ write
$$
L(a,r,t)=\operatorname{tr}(S_a Z S_r Z F_t).
$$

The three entries below vanish by $TZT=TZT_2=0$. Direct expansion gives
$$
\begin{aligned}
L(u,u,u)&=10\beta/3-26mx-14n+568x^3-280x/3,\\
L(u,u,v)&=10b/3-290\beta x/3-18h-18m^2+568mx^2+10m/3-8nx+4j,\\
L(u,v,u)&=10b/3-20\beta x/3+8h-106m^2+568mx^2-260m/3+80nx-22j.
\end{aligned}
$$

A tree with the two $z$ slots paired together takes the scalar action of the product of the other three leaves, retaining the tree's bracketing. If one $z$ is the middle leaf the result is the product of the scalar actions of one leaf and a pair. With the two $z$ slots in different outer pairs the result is the product of the three scalar actions. The alternating term is absent. The accompanying script evaluates every cyclic order.

Subtract the last two equations. The $b$ terms disappear. Use $h-j=d(xn-m^2)$ and $xn-m^2=c(x\beta-m)$. This gives
$$
0=90(m-x\beta)-26(h-j)-88(xn-m^2)
=\tfrac{152490}{841}(m-x\beta).
$$

Hence $x\beta=m$ and $n=\beta m$. Multiplying the first equation by $9x$ and substituting gives
$$
0=30m-234mx^2-126m^2+5112x^4-840x^2
=\tfrac{60}{841}(1-564x^2)(25+2343x^2).
$$

Thus $x^2=1/564$ and $\beta=92x$. This attains the sharp bound on the absolute primary cubic. Stationarity now follows by differentiation on the sphere, so $v=\beta u$. Alternatively either remaining equation gives $b=\beta^2$, with the same conclusion by positivity. The spectrum and sign at equality in [SharpSign](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md) give all the statements about $D_1$ and the converse.

## A small polynomial test

Only $u,z$ and $x$ are needed, with both vectors real and of norm one. Impose
$$
 Tz=0,\qquad TZT=0,\qquad TZT_2=0,\qquad
 TZT_3=0,\qquad T_2ZT_2=0.
$$

The same proof applies directly to this one $z$, using (1) successively. Every Ising direction passes with any unit $z$ in its negative space. All degrees are at most five.

For a rank test with one vector unknown, replace $u$ by $u/x$ and fix $x=1$ while leaving $z$ unchanged. Use $m=c(u,u)+d$ and $n=c(u,u*u)+dm$ in the formulas. Stack the five maps linear in $z$ in the preceding display. A nontrivial kernel is now equivalent to $u=48e-\omega$ for a real Ising axis $e$. Indeed $u=0$ gives no kernel and normalizing any other $u$ recovers the unit version. This test uses a bounded number of products, independently of dimension. It gives no reason yet for the kernel to be nontrivial somewhere.
