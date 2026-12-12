# Four high directions suffice after one Ising vector

[Overview](README.md) · [The quartic](BabyMoments.md) · [The two charges](TwoCharges.md) · [Arithmetic checks](baby_moments.py)

**Proposed classical argument for human review · 12 December 2026.** Let $V$ be a strongly rational holomorphic vertex operator algebra of CFT type at central charge 24, with $V_1=0$ and a compact real form with positive invariant form. Normalize the vacuum to norm one. In the real weight-two space $B$ write $xy=x_{(1)}y$.

Assume one real Ising vector $e$. In the 4,371-dimensional space $X$ where $ex=x/2$, put

$$
 u(x)=\|x^2\|^2-\|x\|^4 .
$$

**Any one of the following tests on the unit sphere of $X$ would identify $V$ as Moonshine.**

1. A stationary value of $u$ strictly between $189/55$ and $45/7$.
2. Four distinct lines attaining the ceiling $45/7$.
3. Four orthogonal unit vectors each with $u>26/5$.

The point of the third test is that it involves only strict inequalities on an orthonormal frame. The first Ising vector and the existence of such a frame remain open. This argument uses the [two-charge criterion](TwoCharges.md) and [the quartic calculation](BabyMoments.md). These are also proposed proofs for review.

## Stationary points give two small Virasoro vectors

Use $c(x,y)=xy-2(x,y)e$, $c_x=c(x,x)$ and $C_x$ for multiplication by $c_x$ on $X$. The full symmetry of $U(x,y,z,w)=(c(x,y),c(z,w))$ gives $\nabla u(x)=4C_x x$. A unit stationary point $r$ of value $\lambda$ therefore satisfies $C_r r=\lambda r$. By [equation (3)](BabyMoments.md#a-consequence-for-every-square), $c_r^2=(4\lambda/3)c_r$. Thus with $f=3c_r/(2\lambda)$ and $c=9/(2\lambda)$,

$$
 f^2=2f,\quad 2(f,f)=c,\quad ef=0,\quad fr=3r/2,\quad r^2=2e+3f/c .
$$

For $c<3/2$ write $c=3/2-12/[m(m+2)]$ with $m>2$. Set

$$
 a_\pm=\tfrac12(1\pm3/(m+1)),\qquad b_\pm=(2-a_\pm)/3,\qquad d^2=4c/(27-2c).
$$

Then $p_\pm=a_\pm e+b_\pm f\pm dr$ square to twice themselves. Indeed $d^2=a(1-a)=(2c/3)b(1-b)$ and $a+3b=2$. Their charges $a/2+cb$ are respectively

$$
 2(p_-,p_-)=1-\frac6{m(m+1)},\qquad
 2(p_+,p_+)=1-\frac6{(m+1)(m+2)}.
$$

The ordinary [unitary Virasoro list](TriangleAlgebra.md#1-from-critical-values-to-small-central-charges) forces integral $m\ge3$. The interval in test 1 is exactly $3<m<7$. For $m=4,5,6$ the stationary values are $9/2,35/9,18/5$. In each case one of the two charges is $4/5$ or $6/7$, so the [two-charge criterion](TwoCharges.md) applies.

## Why four peaks suffice

Assume $V$ is not Moonshine. We show how four peak lines would give two different traces for the same operator.

For a unit peak $r_i$, write

$$
 f_i=7c_{r_i}/30,\qquad
 a_i^\pm=(e+5f_i\pm\sqrt7\, r_i)/8,\qquad
 z=\tau_e,\qquad t_i=\tau_{a_i^+}.
$$

Here $f_i$ has charge $7/10$, the $a_i^\pm$ are Ising vectors and $\tau$ denotes the Ising sign. Each $t_i$ fixes $e$. By [Lam–Yamauchi, (2.7) and Theorem 2.9(5)](https://arxiv.org/pdf/1604.04989#page=11), $a_i^-=e+a_i^+-4ea_i^+$ and $\tau_{a_i^-}=zt_i$.

For any two different peak lines use the [angle table](BabyMoments.md#the-ceiling-and-the-angles), orienting them to have nonnegative inner product. The entries are the two overlaps with the other pair of axes multiplied by 1024.

* The row $(32,0)$ gives perpendicular Ising vectors, sufficient by [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10).
* In row $(8,8)$ the second peak $s$ has $(s,t_i s)=-1/7$. The two peaks $s,-t_i s$ therefore give row $(32,0)$.
* In row $(13,5)$ the first overlap gives a real charge-$4/5$ stress by [Lam–Yamauchi, (2.8) and Theorem 2.11](https://arxiv.org/pdf/1604.04989#page=11). Test 1's two-charge argument applies directly to that stress.

Only $(4,4)$ remains. Thus $r_i\perp r_j$ and $(c_{r_i},c_{r_j})=\|c(r_i,r_j)\|^2=0$. In particular $r_i r_j=0$. The $f_i$ are orthogonal and their Virasoro actions commute. Indeed $(f_i f_j,f_j)=0$ and nonnegative energy give $L^{f_i}_0 f_j=0$. Unitarity then gives $L^{f_i}_{-1}f_j=0$ as well.

On $X$, multiplication $H_i$ by $f_i$ has eigenvalues $3/2$ on $r_i$, $1/10$ on 1,938 directions and zero elsewhere. By [equation (4)](BabyMoments.md#the-ceiling-and-the-angles), $t_i|_X=2P_i-I$ for the support projection $P_i$ of $H_i$. For $j\ne i$, $H_i r_j=0$ by positivity, so $t_i$ negates $r_j$ and fixes $f_j$. Thus

$$
 t_i t_j t_i=\tau_{a_j^-}=zt_j.
$$

### The fourth sign produces a fifth

With four lines put $b=t_1t_2t_3t_4$. Then $b^2=z^6=1$ and $t_i b t_i=zb$ for every $i$. Since $z\ne1$, $b$ is distinct from $1,z,t_i,zt_i$. It commutes with $z$.

We need two facts about signs.

1. In this case every real involution is a real Ising sign. By the [involution calculation](../Notes/Three-involutions.md#first-fact-an-involution-gives-currents-or-one-half-weight-state) trace 276 already identifies Moonshine. At trace 4,372 the one-dimensional half-weight space in the twist supplies a free fermion. Its Ising stress in the fixed algebra has precisely the given sign on $V$. See [Höhn–Möller, discussion following Proposition 3.7](https://arxiv.org/pdf/2303.17190#page=20). Equivalently, the fixed algebra has only Ising labels $0,1/2$ and its odd partner in $V$ only label $1/16$. The [real-form argument](TwoCharges.md#how-the-half-weight-line-exchanges-the-two-modules) shows why this stress is real.
2. The sign determines its real Ising vector $a$. On $B$ the sign is a polynomial of degree at most three in $L_a$ by interpolation on the four energies. Thus $\operatorname{tr}_B(\tau_a L_y)$ is a universal linear combination of $(a,y)$ and $(\omega,y)$ by [Matsuo's traces through degree four](https://arxiv.org/pdf/math/0007169#page=16), using $a^2=2a$. The coefficient of $(a,y)$ is nonzero. The trace at $y=\omega$ is $2\cdot4372>0$, while at $y=a$ it is $2+4371/2-96256/16<0$ and $(\omega,a)>0$.

It follows that the Ising vector of $b$ is fixed by $z$. By [Lam–Yamauchi, Theorem 2.7(6)](https://arxiv.org/pdf/1604.04989#page=10), it is perpendicular to $e$ or has overlap $1/32$. The former case identifies Moonshine. The latter gives a fifth peak line by the [converse construction](BabyMoments.md#the-ceiling-and-the-angles), oriented so that $t_5=b$.

### The two traces

For the sum $g$ of any of these mutually orthogonal stresses $f_i$ of total charge $c$, let $A_g$ be its multiplication on $X$. The [three traces on the complement of the stress](BabyMoments.md#two-contractions) give

$$
 \operatorname{tr} A_g^2=19c+17c^2,\qquad
 \operatorname{tr} A_g^3=5c+3c^2+c^3.
$$

Indeed subtract $(2c/47)(\omega-e)$ from $g$ to get the primary input, and use $g^2=2g$. In products for distinct indices we may replace each $P_i$ by $10H_i$ because the correction on $r_i$ is killed by the other factors. Taking mixed differences at step $7/10$ gives

$$
 \operatorname{tr}P_i=1939,\qquad
 \operatorname{tr}P_iP_j=17\cdot7^2=833,\qquad
 \operatorname{tr}P_iP_jP_k=7^3=343.
$$

Now expand the products of signs.

$$
 \begin{aligned}
 \operatorname{tr}_X t_4t_5 &=4(833)-4(1939)+4371=-53,\\
 \operatorname{tr}_X t_1t_2t_3 &=8(343)-12(833)+6(1939)-4371=11.
 \end{aligned}
$$

But the signs commute on $X$ since $z$ is trivial there. With $t_5=b$ these are the same operator. This contradiction proves test 2.

## From strict inequalities to peaks

Continue to assume $V$ is not Moonshine. Every point with $u>26/5$ lies in a connected component of that open set containing a peak. Indeed maximize $u$ on the closure of the component. The maximum is interior and stationary, so test 1 and the ceiling leave only $M=45/7$.

Each component stays within angle $\pi/4$ of its peak. To prove this, take a peak $p$ and a perpendicular unit vector $y$. Write $W=U/M$, $A=W(p,p,y,y)$, $B'=W(p,y,y,y)$ and $Y=u(y)/M$. The peak spectrum gives $0\le A\le1/15$. Cauchy gives $(B')^2\le AY$. The ceiling applied to $p+ty$ gives another bound after removing the double root at $t=0$ and taking the discriminant,

$$
 4(B')^2\le(2-6A)(1-Y).
$$

At angle $\pi/4$ the normalized value is

$$
 4u((p+y)/\sqrt2)/M=1+6A+4B'+Y.
$$

For $Y\le6/7$ this is at most $1+2/5+6/7+4\sqrt{2/35}$ by Cauchy. Otherwise put $h=2-6A\ge8/5$ and $v=1-Y\le1/7$. The discriminant bound gives at most $4-(\sqrt h-\sqrt v)^2$, hence the same upper bound. It is strictly less than $4(26/5)/M$. This proves the angular claim. Two orthogonal points cannot lie within that angle of the same peak line, even after changing signs. Test 2 now proves test 3.

**Check in Moonshine.** Take any four distinct peak lines from the [reference count](BabyMoments.md#orthogonality-for-the-inverse-metric). Their absolute inner products are at most $1/7$. In Gram–Schmidt the squared projection of the next unit peak $p$ onto the previous $k\le3$ is at most $(k/49)/(1-(k-1)/7)\le3/35$ by the smallest eigenvalue bound on the Gram matrix. The normalized residual $v$ satisfies

$$
 u(v)\ge (c_p,c_v)^2/M\ge M(p,v)^4\ge (45/7)(32/35)^2>26/5
$$

by positivity of $C_p$ and its eigenvalue $M$ on $p$. Thus the inequality test really is met in the example. Forcing it in an arbitrary candidate is the remaining problem on this approach.

[Licenses and reuse](../../LICENSING.md)
