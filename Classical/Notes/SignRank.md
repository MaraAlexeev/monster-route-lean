# A sharp lower bound and a gap for the rank of a sign

[Overview](../FirstGap.md) · [The quadratic equation](ThirdSolution.md) · [The sharp cubic bound](SharpSign.md) · [Exact arithmetic](check_sign_rank.py)

**13 December 2026 · Proposed classical argument for review**

Assume the positive real primary table and mixed traces of [SharpSign §1](SharpSign.md#1-statement). The nonalternating fifth trace enters through the earlier sharp bound and scalar-action result. The [sum of squares for the fifth trace](../AxisMoments/FifthFromRanks.md) would supply that trace from the first four.

Let an orthogonal involution preserving multiplication have negative space $W$ of dimension $r>0$, positive space $D$ and negative projector $Q$. For an orthonormal basis of $W$ put

$$
s=\sum_{w\in\mathcal B_W} w*w,\qquad t=\frac{\|s\|}{r}.
$$

This sum is independent of the basis since $(s,y)=\operatorname{tr}(QF_y)$, where $F_y x=y*x$.

**Claim.** Exactly one of the following alternatives holds.

* The involution is an Ising sign, $r=96\,256$ and $t=1/\sqrt{564}$.
* $97\,328\le r\le98\,491$ and $t<0.016$.

In both cases $r\equiv0,1\pmod 3$. If $s=0$, the only remaining possibilities are **97,740 and 98,304**. The first alternative occurs in the Moonshine table. A [fifth-trace calculation](SignBias.md) improves $0.016$ to $1/120$ in the second case. These restrictions leave open whether every table satisfying the hypotheses has a nonidentity sign.

The proof compares the negative projector with the projector onto the line of its mean square $s/r$. If that mean has length at least $1/30$, two spectral estimates force multiplication by it to be scalar on $W$. For smaller means a variance bound excludes the intermediate ranks.

## 1. Basic spectral estimates

Write $N=196883$, $A=13858/3$, $\ell=-7/3$, $h=155/3$. Use the Frobenius inner product on matrices. The [mixed trace identities](../AxisMoments/RankIdentity.md#recovering-the-two-traces) give

$$
K(M)=\sum_i F_{e_i}M F_{e_i},\qquad
 K(I)=AI,\quad K(F_y)=899F_y,\quad
 \langle F_x,F_y\rangle=A(x,y)
$$

in an orthonormal basis of the primary space. On symmetric matrices perpendicular to $I$ and all $F_y$, the only possible eigenvalues of $K$ are $\ell,h$. Denote projection onto this last space by $\Pi$.

An even slice is block diagonal for $D\oplus W$ and an odd slice is off diagonal. Thus $K(Q)$ is block diagonal and

$$
QK(Q)=\frac A2 Q.
$$

Indeed for $w\in W$ the squared norm of the columns of $F_w$ on $W$ is half the total squared norm $A\|w\|^2$. The same column sum is $(w,K(Q)w)$ by symmetry of the cubic.

Put $g=t^2$. The squared norms of the scalar and slice projections of $Q$ are $r^2/N$ and $r^2g/A$. Therefore, with

$$
C_k=\frac{899-k}{A},\qquad D_k=\frac{A-k}{N},
$$

we have

$$
\ell+r(D_\ell+C_\ell g)\le A/2\le h+r(D_h+C_h g).\qquad(1)
$$

The upper eigenvalue $899$ on the entire scalar complement also gives

$$
r\ge\frac{N(A/2-899)}{A-899}>74000.
$$

The left inequality of (1) gives $r\le N(A/2-\ell)/(A-\ell)=492456/5$. If $s=0$, the right one gives $r\ge N(A/2-h)/(A-h)=18784302/193>97327$. For the next three sections suppose $s\ne0$.

## 2. The variance on the negative space

Since odd squares are even, $u=s/\|s\|$ is a unit vector in $D$. Set

$$
U=F_u,\quad Z=Q(U-tI),\quad v=\|Z\|_F^2/r,\quad
 p=t(u*u,u),\quad b=\|u*u\|^2 .
$$

The matrix $Z$ is symmetric and traceless since $\operatorname{tr}(QU)=rt$. We have $\operatorname{tr}(QU^2)=r(g+v)$.

Write $B=92/\sqrt{564}$. The [sharp primary cubic bound](SharpSign.md#3-one-nonnegative-polynomial) gives $b\le B^2$ and $\|U\|_{\mathrm{op}}\le B$. Here is a verification of the passage to the square norm. Maximize $L=\|x*x\|$ on the unit sphere, breaking ties by maximizing $(x,y)$ for $y=(x*x)/L$. Changing the sign of $x$ gives $(x,y)\ge0$. Differentiation gives $x*y=Lx$. For $z=(x+y)/\|x+y\|$ we then have $x*z=Lz$. Consequently $(x,z*z)=L$ and $z*z=Lx$. The new optimizer has overlap $(z,x)=\sqrt{(1+(x,y))/2}$, strictly larger unless $x=y$. Thus $L\le B$. Also $|(Ux,x)|=|(u,x*x)|\le B$ on unit vectors.

The key estimate from the fourth trace is

$$
0\le\frac{\langle Z,(K-\ell I)Z\rangle}{r}
 =736v-1576g+58p-20/3.\qquad(2)
$$

For the calculation use $K(U)=899U$. The cross term between its two diagonal blocks is

$$
\langle QU,K((I-Q)U)\rangle
 =\frac12\sum_{w\in\mathcal B_W}\operatorname{tr}(F_w U F_w U)
 =\frac r2\left(\frac{992}3(g+v)-116p+\frac{40}3\right).
$$

Only the off-diagonal slices enter the first equality, with two equal trace contributions. The second uses $\sum_w(u*u,w*w)=rp$. Subtract this cross term from $899r(g+v)$ to obtain $\langle QU,K(QU)\rangle$. Centering at $tQ$ subtracts $(A/2)rg$. Subtracting $\ell rv$ and dividing by $r$ gives (2).

For $g_*=1/564$, the inequalities $p\le Bt\le46(g+g_*)$ and (2) yield

$$
p\ge(1576g+20/3-736v)/58,\qquad g\ge g_*-\frac{736}{1092}v.\qquad(3)
$$

## 3. Two comparisons with the line of $u$

Let $P=uu^t$, $L_k=(K-kI)\Pi$. The operators $L_\ell$ and $-L_h$ are 54 times orthogonal projectors with mutually perpendicular images. For a symmetric matrix $M$ write $s(M)=\sum_i e_i*(Me_i)$. Removing the scalar and slice components gives

$$
L_k M=K(M)-kM-D_k\operatorname{tr}(M)I-C_k F_{s(M)}.
$$

Compare $Q/r$ with a multiple of $P$ in each image. Use

$$
a_\ell=-5/1344,\qquad a_h=1/768,\qquad
 R_k=Q/r-a_kP,\qquad \phi_k=\langle R_k,L_k R_k\rangle .
$$

These coefficients make both quadratic forms zero at the Ising data $r=96256$, $g=g_*$, $p=92g_*$, $b=B^2$, $v=0$. Direct expansion gives

$$
\begin{aligned}
 \phi_k={}&(A/2-k)/r-D_k-C_k g\\
 &-2a_k(g+v-D_k-C_kp)
 +a_k^2((1-C_k)b-D_k-k).
\end{aligned}\qquad(4)
$$

Indeed $K(P)=U^2$, $s(Q/r)=tu$, $s(P)=u*u$, and $QP=0$.

Take $w_0=1156/1129=(A/2-\ell)/(A/2-h)$ to eliminate $1/r$. Then $\Phi=\phi_\ell-w_0\phi_h\ge0$. In (4) its coefficient of $b$ is positive and its coefficient of $p$ is negative. Substituting $b\le B^2$ and (3) gives

$$
\Phi\le -\frac{420687}{8424598}(g-g_*)+\frac{15217299}{438079096}v
 \le\frac{393489}{5753384}v<0.07v\qquad(v>0).\qquad(5)
$$

For a bound in the other direction put

$$
\lambda=27040/8897,\qquad Y=L_\ell R_\ell+\lambda L_h R_h.
$$

Orthogonality of the two images gives

$$
\|Y\|_F^2=54(\phi_\ell-\lambda^2\phi_h)\le540\Phi
$$

since $\lambda^2<10w_0$. The choice of $\lambda$ makes $a_\ell C_\ell+\lambda a_h C_h=0$. Hence the terms involving $F_{u*u}$ cancel in

$$
\frac{\langle Z,Y\rangle}{r}
 =-\frac{216}{287}t v-\frac{135}{569408}\frac{\operatorname{tr}(ZU^2)}{r}.\qquad(6)
$$

Here $Z$ is perpendicular to $I,Q,P,K(Q)$, and $\langle Z,F_u\rangle=rv$. The remaining coefficients in (6) are $C_\ell+\lambda C_h$ and $a_\ell+\lambda a_h$ with a minus sign.

On $W$, each eigenvalue $x$ of $U$ satisfies $|x+t|\le2B<8$, since $t$ is their mean. Subtracting $t^2I$ inside the trace gives $\operatorname{tr}(ZU^2)=\sum_x(x-t)^2(x+t)$ with multiplicities. Its absolute value is at most $8rv$. If $t\ge1/30$ and $v>0$, Cauchy–Schwarz in (6) now gives

$$
540\Phi\ge r(0.75t-0.002)^2v\ge r(0.023)^2v>540(0.07)v,
$$

contrary to (5). Thus $v=0$ whenever $t\ge1/30$.

In that case $F_u$ acts by the single scalar $t$ on $W$. The [real scalar-action result](OneMissing.md#5-a-consequence-for-arbitrary-subalgebras) applied to the proper subalgebra $D$ gives the Ising sign and $r=96256$. The [contraction at an axis](ThirdSolution.md#2-which-solutions-detect-the-sharp-bound) gives $t=1/\sqrt{564}$.

## 4. Small mean squares

Suppose $0<t<1/30$. Then (1) gives $r>96480$. Set

$$
k=74/3=(\ell+h)/2,\qquad c=C_k,\qquad
 z=A/2-k-r(D_k+cg).
$$

The matrix $(K-kI)\Pi Q$ has squared norm $729\|\Pi Q\|_F^2$ and trace zero. On $W$ it equals $zI_W-crtZ|_W$, so its trace on $D$ is $-rz$. Bounding the squared norm on $D$ below by the squared trace divided by $N-r$ gives

$$
729(1-r/N-rg/A)\ge \frac N{N-r}z^2+c^2r^2gv.\qquad(7)
$$

We first exclude $0.016\le t\le1/30$. By (2) and $B<3.874$,

$$
736gv\ge t^2(1576t^2+20/3-58\cdot3.874t).
$$

The polynomial on the right has its minimum on this interval at an endpoint. Its derivative divided by $t$ is an upward quadratic, positive at the left endpoint and negative at the right. At both endpoints the lower bound for $c^2r^2gv$ exceeds 400 even with $r=96256$. The left side of (7) is less than 373, a contradiction.

For $0<t<0.016$, (2) gives $crv>54$ by the same quadratic lower bound for $736v$ evaluated at $0.016$, where it is still decreasing. If $r\le N(A/2-h)/(A-h)$, then

$$
z\ge27(1-r/N)-crg>0 .
$$

Squaring this lower bound and discarding its last positive term gives

$$
\frac N{N-r}z^2+c^2r^2gv
 \ge729(1-r/N)+crg(crv-54),
$$

which contradicts (7). Thus $r\ge97328$, as already proved for $s=0$.

## 5. Two integrality conditions

Let $d=N-r$. On both the symmetric and alternating tensor squares the negative space of the induced involution consists of the mixed pairs with one vector in $D$ and one in $W$. Both spaces have dimension $rd$ and are invariant under $K$. The traces of $K$ on them are

$$
-\|s\|^2+Ar/2\quad\text{and}\quad -\|s\|^2-Ar/2,
$$

respectively. Indeed each normalized mixed pair contributes $(x*x,w*w)\pm\|x*w\|^2$ for basis vectors $x\in D,w\in W$. The sum of all primary basis squares is zero by the first trace, so the sum on $D$ is $-s$. The mixed norm sum is $Ar/2$.

On the alternating space the eigenvalues are $-1/3,845/3$. On the symmetric space the scalar line is absent and the slice space contributes $r$ copies of 899. Thus the multiplicities of $845/3$ and $155/3$ on the respective mixed spaces are

$$
m_- =\frac{rd/3-\|s\|^2-Ar/2}{282},\qquad
 m_+ =\frac{7rd/3-\|s\|^2+Ar/2-(899+7/3)r}{54}.
$$

In particular $54m_+-282m_-=2r(d+1859)$ is divisible by six. This gives $r\equiv0,1\pmod3$. At $s=0$, testing both integer conditions on $97328\le r\le98491$ leaves exactly $97740,98304$.

Run `python3 -B check_sign_rank.py` beside this note. The [rational checks](check_sign_rank.py) verify the scalar coefficients, inequalities and finite divisibility test. The argument supplies necessary conditions on a sign if one exists.
