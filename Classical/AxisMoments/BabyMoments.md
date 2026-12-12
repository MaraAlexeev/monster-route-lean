# From one Ising vector to a sixth moment

[Overview](README.md) · [How a higher moment would give actual lines](BabyLift.md) · [A test using just four peaks](FourPeaks.md) · [Exact arithmetic](baby_moments.py)

**Proposed classical argument for human review · 12 December 2026.** Let $V$ be a strongly rational holomorphic vertex operator algebra of CFT type at central charge 24 with $V_1=0$, a compact real form and positive invariant metric. Normalize the vacuum to norm one. Write $B$ for the real weight-two space with $xy=x_{(1)}y$. Assume one real Ising vector $e$.

The question is how one Ising vector might force many more. Keep the 4,371 directions on which multiplication by $e$ is one half. On their span $X$ record just the quartic

$$
 u(x)=\|x^2\|^2-\|x\|^4 .
$$

On the unit sphere $u\le45/7$. Call a line **a peak line** if equality holds on it. Each line gives two more Ising vectors. We obtain the following results without assuming an action of the Baby Monster.

* There is a positive semidefinite sixth-order tensor of rank **13,571,955,000** when viewed as a matrix on cubics. Taking one unit vector on each peak line, their cubes are orthonormal for the inverse metric on its image.
* That rank bounds the number of peak lines. If the bound is attained, the tensor is exactly the sum of their sixth powers. This happens in Moonshine.
* A [single extension condition](BabyLift.md) would force attainment. The simplest proposed formulas for this extension fail even in Moonshine.

This is a calculation of a candidate moment. Positivity on squares of cubics alone gives no proof that even one peak exists. The existence of the original Ising vector is also open.

## The quartic and its normalization

Put $H=L_e$ for multiplication by $e$, $f=\omega-e$, $C=\ker H$ and $P=C\cap f^\perp$. The [Ising spectrum](Pair.md#2-a-positive-average-forces-that-row) is

| Energy | $2$ | $0$ | $1/2$ | $1/16$ |
|---|---:|---:|---:|---:|
| Space | $\mathbb R e$ | $C$ | $X$ | $Y$ |
| Dimension | 1 | 96,256 | 4,371 | 96,256 |

Here $(e,e)=1/4$ and $(f,f)=47/4$. By [Virasoro fusion](TriangleSpectra.md#virasoro-fusion-on-the-transverse-space), for $x,y\in X$,

$$
 xy=2(x,y)e+c(x,y),\qquad c(x,y)\in C.
$$

Elements of $C$ have zero $e$-translation, so their modes commute with the Ising action. In particular $C$ is closed and its multiplication on $X$ gives symmetric matrices $A_a=L_a|_X$. We have $A_f=3I/2$ and $(c(x,y),a)=(A_a x,y)$. Set

$$
 U(x,y,z,w)=(c(x,y),c(z,w)),\qquad c_x=c(x,x),\quad C_x=A_{c_x}.
$$

**The four slots of $U$ are interchangeable.** Here is a direct check in the original VOA, with integer mode subscripts. Take unit $x,y$ and write $a=(c_x,c_y)$, $b=\|c(x,y)\|^2$, $j=(x,y)^2$. Put $D=e_0$ and extend $H=e_1$ to all grades. As in the [mixed commutator argument](PottsCubic.md#the-mixed-identity), consider

$$
 R(k)=\big(y,[x_{1+k},(Dx)_{2-k}+x_{1-k}]y\big).
$$

The energy commutator gives $R(k)=(H z_k,z_k)-((1-H)z_{-k},z_{-k})$ for $z_k=x_{1-k}y$. Now $z_{-1}=0$, $z_0=xy$ and $\|z_1\|^2=(x^2,y^2)=1+a$ by adjunction and $[x_2,x_0]=(x^2)_1$. Fusion to the Ising vacuum allows only energies zero and three in $z_1$. Energy two would require a highest vector at total weight one. At energy three its component is $(x,y)L^e_{-1} e$, of squared norm $j$, by $L^e_1 z_1=H(xy)$. Thus

$$
 R(1)=3j,\qquad R(0)=3j-b,\qquad R(-1)=3j-1-a .
$$

Taking the second difference in the mode commutator selects the coefficient of $\binom{1+k}{2}$, since higher binomial terms vanish at all three indices. Since $x_2Dx=(1-H)x^2$ and $x_2x=0$, this gives $R(1)-2R(0)+R(-1)=a-1$. Hence $a=b$. Polarization gives the asserted symmetry and $C_x$ is positive semidefinite.

### Two contractions

For $a,b,d\in P$ use [Matsuo, Corollary 4.1 and Remark 4.3](https://arxiv.org/pdf/math/0007169#page=16). The first three traces on $X$ are

$$
 \operatorname{tr}A_a=0,\quad
 \operatorname{tr}A_a A_b=38(a,b),\quad
 \operatorname{tr}A_a A_b A_d=5(ab,d).
$$

Indeed on a nonempty word of these multiplications insert $(32/7)(H^2-H/16)$ in the full trace. The word kills $e$. For lengths two and three the coefficients of the metric and cubic with insertions $H,H^2$ are respectively $(155,18)$ and $(57/2,23/8)$, by $eP=0$ and $(e,\omega)=1/4$. Repeated $e$ kills the alternating term. One can also expand on repeated primary inputs and polarize since a trace of three symmetric matrices is symmetric.

View $U$ as an operator on matrices using all ordered pairs. For an orthonormal basis of all $C$,

$$
 U(Z)=\sum_a\operatorname{tr}(A_a Z) A_a
     =\sum_a A_a Z A_a .
$$

The second equality uses full symmetry. Thus its eigenvalues are 38 on $A(P)$, $4371\cdot9/47=837$ on scalars and zero on the rest. In particular

$$
 U(I)=837I,\qquad U^2(Z)=38 U(Z)+153\operatorname{tr}(Z) I . \tag{1}
$$

## A cubic equation for an operator

The key is to use the trace with an Ising insertion to remove the entire 96,256-dimensional spin space $Y$. On $P\otimes X$, with indices $a,b$ in an orthonormal basis of $P$, define block matrices

$$
 S_{ab}=A_{ab},\qquad T_{ab}=A_b A_a,\qquad J_{ab}=A_a A_b .
$$

The product $ab$ in $S$ includes its $f$ component. All three operators are self-adjoint. We will show

$$
 (T+19I)(T-6I)(T+I)=0\qquad\text{on }\ker J. \tag{2}
$$

First put $v=9/47$ and $d=837-v$. Removing the normalized $f$ in (1) gives $\sum_{a\in P} A_a^2=dI$. Hence $J$ has rank 4,371 and $J^2=dJ$. Moreover

$$
 TJ=(38-v)J,\qquad T^2=5S+6I-vJ .
$$

Indeed the first uses $U(A_a)=38A_a$. For the second, $U(A_a A_b)=5A_{ab}+6(a,b)I$. The corresponding element of $C$ is $5ab+4(a,b)f$, as seen by pairing with $P$ and with $f$. This also proves $ST=TS$.

For $x,y\in X$ evaluate each block $D_{ab}$ against $(x,D_{ab}y)$. In this convention Matsuo's ordered traces give

$$
 \begin{aligned}
 \operatorname{tr}_B(L_a L_x L_b L_y)&=166(J+T)-116S+52I,\\
 \operatorname{tr}_B(H L_a L_x L_b L_y)&=\tfrac{35}{2}(J+T)-\tfrac{25}{2}S+\tfrac{11}{2}I .
 \end{aligned}
$$

In the second formula average the orders with $H$ immediately before and after $L_a$. They commute, so the alternating term cancels. The three cyclic tree sums with coefficients $30,4,-22$ together contribute $(25/2)(J+T)-9S$. The one-stress contractions add $5(J+T)-7S/2$ and the metric terms add $11I/2$.

Subtract $1/16$ of the first trace from the second. The $Y$ block cancels because $X$ times $Y$ lies in $Y$. The $e$ block vanishes. The $C$ and $X$ blocks of the first trace are equal. For example, the $C$ block sums

$$
 \sum_{c,d\in C}(ac,d)\,(x,A_d A_b A_c y)
$$

over orthonormal basis vectors. This gives $ST+(12/47)J$, since the normalized $f$ index in the $c$ sum adds $(4/\sqrt{47})(3/\sqrt{47})J$. The $X$ block is its transpose as a block operator by cycling the trace. Since $S,T$ commute, this is the same operator. Thus the subtraction gives

$$
 \tfrac38(ST+\tfrac{12}{47}J)
 =\tfrac{57}8(J+T)-\tfrac{21}4 S+\tfrac94 I .
$$

Substituting $5S=T^2-6I+vJ$ proves (2). The dimensions follow from the traces of $I,T,T^2$, which are $96255\cdot4371$, $38\cdot96255$, $4371d^2$. For the last, sum $\operatorname{tr}(A_b A_a^2 A_b)$.

| $T$ | $1777/47$ on $\operatorname{im}J$ | $-19$ | $-1$ | $6$ |
|---|---:|---:|---:|---:|
| Dimension | 4,371 | 1,139,374 | 356,054,375 | 63,532,485 |

### A consequence for every square

Let $L:P\otimes X\to\operatorname{Sym}^3X$ send $a\otimes x$ to $\operatorname{sym}(A_a\otimes x)$, with symmetrization by averaging. Contracting the three positions gives $L^*L=(38I+2T)/3$. By the table and the formulas for $S,J$,

$$
 S-T-J/3=90\operatorname{pr}_{\ker L}.
$$

Now $L^*x^{\otimes3}=\operatorname{pr}_P(c_x)\otimes x$ is killed by this projector. In the block equation we can restore the $f$ component of $c_x$ since $af=2a$ and $A_f=3I/2$. Taking the inner product with $a\otimes x$ gives $(a,c_x^2)=(4/3)(a,c(x,C_x x))$. This holds also for $a=f$ by direct calculation. Thus

$$
 c_x^2=\tfrac43 c(x,C_x x),\qquad
 (c_x^2,c_x)=\tfrac43\|C_x x\|^2. \tag{3}
$$

No stationarity is required.

## The moment on cubics

Write $q=(x,x)$, $u=U(x,x,x,x)$ and $w=\|C_x x\|^2$. The proposed sixth moment is the fully symmetric tensor specified by

$$
 M_6(x^{\otimes6})=\frac{540q^3+360qu+260w}{343}.
$$

Here is how to find and verify the coefficients. Use the full tensor metric on symmetric powers. Set

$$
 \begin{aligned}
 t(z)&=\operatorname{sym}(I\otimes z),& h(z)&=U(z,-,-,-),\\
 E&=\operatorname{sym}(U\otimes I)\operatorname{sym}=LL^*+\tfrac9{47}tt^*.
 \end{aligned}
$$

Here $U$ acts on the first two slots. Equation (1) yields

$$
 \begin{aligned}
 t^*t&=(4373/3)I,&t^*h&=837I,&h^*h&=31959I,\\
 Et&=279t+2h/3,&Eh&=153t+38h .
 \end{aligned}
$$

In particular the two copies $tX,hX$ are independent. The image under $L$ of $\operatorname{im}J$ is $(h-(9/47)t)X$, by expanding the sum over $P$. The other nonzero images of the $T$ eigenspaces are perpendicular to both copies. Indeed contraction with $t^*$ on $L$ gives a multiple of the map $a\otimes x\mapsto A_a x$, whose Gram matrix is $J$. Thus on the orthogonal complement of $tX+hX$ the eigenvalues of $E$ are $50/3,12,0$ with the multiplicities below.

Pairing three indices against three, the matrices for $q^3,qu,w$ are respectively

$$
 \frac{2I+3tt^*}5,\qquad
 \frac{3E+th^*+ht^*}5,\qquad
 \frac{hh^*+\frac92(3E^2-38E-153tt^*)}{10}.
$$

For $q^3$ count the six all-crossing metric pairings out of fifteen. For $qu$ the metric crosses in nine of fifteen. For $w$ one of the ten partitions into two triples gives $hh^*$. The other nine join two different pairs of slots. In $E^2$ a third of the terms use the same pair twice and reduce by (1). The remaining two thirds give exactly the joined expression.

If unit peak directions $r$ were used in an actual sum of sixth powers, then $C_r r=\lambda r$ for $\lambda=45/7$ by stationarity, once the ceiling below is established. Thus we want $M_6h=\lambda M_6t$. Requiring this identity in the displayed three-term span and normalizing the coefficient of $q^3$ to $540/343$ gives the stated formula. The normalization gives each peak cube squared length one in the inverse metric, as proved below. Direct substitution gives

$$
 M_6t=\alpha t+\beta h,\qquad M_6 h=\lambda M_6 t,\qquad
 (\alpha,\beta)=(88128,28296)/49 .
$$

Its contraction in two slots is therefore $M_4(x^{\otimes4})=\alpha q^2+\beta u$. One more contraction gives $M_2=3105000 I$.

| Subspace | Dimension | $M_6$ eigenvalue |
|---|---:|---:|
| $(\alpha t+\beta h)X$ | 4,371 | $1890216/343$ |
| $(h-\lambda t)X$ | 4,371 | 0 |
| $E=50/3$ off the two copies | 63,532,485 | $3888/49$ |
| $E=12$ off the two copies | 356,054,375 | 0 |
| $E=0$ off the two copies | 13,508,418,144 | $216/343$ |

For example on the last three rows substitute the eigenvalue $z$ in $(216+216z+117(3z^2-38z))/343$. The trace and rank are both

$$
 N=4371+63532485+13508418144=13571955000 .
$$

## The ceiling and the angles

Take a unit $r$ and write $l=u(r)>0$. Indeed $(f,c_r)=3/2$. Test

$$
 a=\frac18 e+b c_r+\frac{\sqrt7}8 r,\qquad b=\frac{\sqrt{35}}{16\sqrt l}.
$$

Its norm is $1/2$. By (3) and $\|C_r r\|^2\ge l^2$,

$$
 (a^2,a)\ \ge\ \frac1{1024}+\frac43 b^3 l^2+
 \frac{21}{64}\left(\frac1{16}+b l\right).
$$

The right side increases with $\sqrt l$ and equals $1/2$ at $l=45/7$. But the [unitary cubic bound](Slope.md#the-sharp-bound) gives $(a^2,a)\le1/2$. This proves the ceiling. At equality $2a$ is a global maximum of the ambient cubic, so $a^2=2a$. The two signs of $r$ give Ising vectors

$$
 a_r^\pm=e/8+7c_r/48\ \pm\sqrt7\,r/8 .
$$

Conversely every Ising vector $a$ with $(a,e)=1/32$ arises this way. By [Lam–Yamauchi, Theorems 2.6–2.7](https://arxiv.org/pdf/1604.04989#page=10) this is the 2A pair and the two Ising signs fix each other's axes. Thus $a=e/8+z+y$ with $z\in C$, $y\in X$. The equation $a^2=2a$ and norm give $\|y\|^2=7/64$, $\|z\|^2=35/256$ and $zy=15y/16$. Put $r=y/\|y\|$. Then $(z,c_r)=15/16$ forces $u(r)\ge45/7$ by Cauchy. Equality gives the displayed formula.

To obtain the angles, let $a=a_r^+$ and use the Miyamoto sign $\tau_a$, negative on energy $1/16$. It fixes $e$, hence preserves $X$ and fixes $r$ by the formula for $a$. For $s\in X$ perpendicular to $r$,

$$
 as=\frac{s}{16}+\frac7{48}C_r s+\frac{\sqrt7}8 c(r,s).
$$

On $a^\perp$ the sign is $I-(512/7)L_a(I/2-L_a)$. Using the preceding formula for $(as,s)$ and $\|as\|^2$, the restriction to $X\cap r^\perp$ is $-I+4C_r+(14/9)C_r^2$. Since $C_r$ is positive semidefinite and the sign squares to one, the only transverse eigenvalues of $C_r$ are $0,3/7$. Its trace is 837, so the positive one has multiplicity 1,938. Restoring $r$,

$$
 \tau_a|_X=-I+\tfrac{14}3 C_r-28rr^t . \tag{4}
$$

Take two distinct peak lines with unit vectors $r,s$ chosen so $d=(r,s)\ge0$. Put $y=U(r,r,s,s)$ and $i,j=1024(a_r^+,a_s^\pm)$ in sign order. The [Sakuma list](https://arxiv.org/pdf/1604.04989#page=10) puts both integers in $\mathcal S=\{0,4,5,6,8,13,32\}$. Direct expansion gives

$$
 d=(i-j)/224,\qquad y=9(i+j-8)/392,\qquad
 p=(s,\tau_a s)=14y/3-28d^2-1.
$$

The reflected vector is a peak since $\tau_a$ fixes $e$. Thus $p=\pm1$ or $224p\in\mathcal S-\mathcal S$. Filtering the 28 pairs with $i\ge j$ by this condition and $y\ge0$ gives

| $(i,j)$ | $d$ | $y$ | $p$ |
|---|---:|---:|---:|
| $(4,4)$ | 0 | 0 | $-1$ |
| $(8,8)$ | 0 | $9/49$ | $-1/7$ |
| $(13,5)$ | $1/28$ | $45/196$ | $1/28$ |
| $(32,0)$ | $1/7$ | $27/49$ | 1 |

## Orthogonality for the inverse metric

Write $r^3$ here for the tensor cube. Its orthogonal projection to $tX+hX$ is $(\alpha t+\beta h)r/3105000$ since $t^*r^3=r$ and $h^*r^3=\lambda r$. Its component in the $E=12$ row vanishes. Indeed the expectations of $I,E,E^2$ on the cube are

$$
 1,\qquad \lambda,\qquad (38\lambda+153+2\lambda^2)/3 .
$$

The last follows by separating same-pair and different-pair contributions to $E^2$. Subtract the expectations on the projection, namely $8751/4930625,1341/5635,64017/1127$. On the remainder the expectation of $E^2-(50/3)E$ is zero. The only strictly negative eigenvalue there belongs to the $E=12$ row. This proves $r^3\in\operatorname{im}M_6$.

Let $M_6^+$ be the inverse on the image and zero on the kernel. On the remainder just described, interpolate the inverse eigenvalues linearly in $E$ at $0,50/3$. Since $(r^3,E s^3)=dy$, adding the projection term gives

$$
 (r^3,M_6^+ s^3)=
 d\left(\frac{343}{216}d^2+\frac{17}{864}-\frac{245}{2592}y\right).
$$

This equals one on the diagonal and zero on every row of the angle table. Hence there are at most $N$ lines. In case of equality their cubes form an orthonormal basis in this metric and $M_6=\sum_r r^{\otimes6}$, taking one unit representative per line.

In the reference Moonshine algebra there are [27,143,910,000 axes at overlap $1/32$](HexagonReview.md#counting-and-interpolation) with a given axis. They give $N$ lines by the two-to-one formula. The same count holds on transporting to any compact real form by [reality of the axes](Quadratic.md#an-algebraic-way-to-attack-the-open-condition). This is a check on the bound. The calculation of $M_6$ itself uses no orbit count.

The [arithmetic script](baby_moments.py) checks the spectra, peak constants, four rows and inverse pairing. The [next calculation](BabyLift.md) tests whether this positive sixth moment can be extended one step.

[Licenses and reuse](../../LICENSING.md)
