# A cubic relation rules out points at infinity

Classical argument for review. Assume the table, positivity and mixed traces of [SharpSign](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md) and the three identities of [Circle](Circle.md), with its positive definite form on the tensor space. No moment comparison with a reference table is assumed.

We use the notation and first two sections of [Moments](Moments.md).

## 3. A cubic tensor with no common direction at infinity

We need a relation of degree at most three. It must vanish in brackets, and its highest-degree terms must eliminate all surviving complex directions at infinity. A weighted sum of squares supplies both facts.

Put $T(a,b,c)=17-a-(b+c-5)^2$. Let $T f$ mean $T(H_1,H_2,H_3)f$ with $H_i$ acting on the indicated slot of the primary cubic. Form the quadratic interpolation polynomials
$$
A_1(t)=(3t-2)R T(R,t,t),\qquad
B_1(t)=(3t-2)t T(t,R,t)\qquad\text{at }t=0,1,8
$$
and set $d_1=(rR T(R,R,R)-A_1(R)-2B_1(R))/n^2$. In the following notation $x_1 A(H)$ means the tensor $(x,a)(A(H)b,c)$ on $a,b,c$, and similarly for the other singled-out slots. Write
$$
C_1=\frac{x_1 A_1(H)+x_2 B_1(H)+x_3 B_1(H)}{n}+d_1 x^{\otimes3},
\qquad
D=H_1 T f-C_1.
$$
The [rational check](check.py) gives
$$
A_1(t)=22184/9-5828t/3-3760t^2/3,\quad
B_1(t)=25568t/9-3572t^2,\quad d_1=-1148/243.
$$

Contracting $D$ against $x$ in any one slot gives zero at cost four. For the first slot, contracting $H_1 T f$ gives $R T(R,H,H)V$. Its difference from $A_1(H)$ is a multiple of $h(H)$ because of the three interpolation values. Replacing that multiple as above leaves the radial term, exactly accounted for by $2B_1(R)xx^t/n+d_1 n xx^t$. For the second slot the matrix is $H T(H,R,H)V$. Subtract $B_1(H)$ and use a linear polynomial times $h(H)$, then $Hx\equiv Rx$. The remaining term is $(A_1(R)+B_1(R))xx^t/n+d_1 n xx^t$. The third slot is identical.

Put $B_*(t)=B_1(t)/t$, a linear polynomial. Define a tensor of degree at most two and a matrix of degree at most two by
$$
Z=T f-\frac{x_2 B_*(H)+x_3 B_*(H)}n,\qquad
C=A_1(H)/n+d_1xx^t .
$$
Exactly $H_1Z=D+x_1C$. Consequently, at cost at most six,
$$
\langle Z,D\rangle\equiv
\langle T f,D\rangle
=\langle T f,H_1 T f\rangle-\langle T f,C_1\rangle\equiv0 .
$$

For completeness both contractions in the difference equal $65420944293872/729$. Here is how to reproduce the last congruence at cost five. In $\langle T f,C_1\rangle$ use
$$
\frac1n\operatorname{tr}\left[V\{A_1(H)T(R,H,H)+2B_1(H)T(H,R,H)\}\right]
+d_1 rnT(R,R,R).
$$
For the other contraction expand $H=(V+2I)/3$ in $aT(a,b,c)^2$. For each monomial in the $V_i$, sort exponents $i\ge j\ge k$, so $i+j+k\le5$ and $j+k\le3$. The contraction $\langle f,V_1^i V_2^j V_3^k f\rangle$ is $\operatorname{tr}(V^i M_{jk})$ with
$$
(y,M_{jk}y)=\operatorname{tr}(F_y V^j F_y V^k).
$$
The mixed trace formulas reduce $M_{jk}$ to $P_{jk}(V)+b_{jk}xx^t$, for a polynomial of degree at most $j+k$ and a scalar. Indeed after multiplying any two adjacent $x$ leaves, each tree either joins the two $y$ leaves by a path with single $x$ branches or separates the two into metric pairings with $x$. The same reduction works for the metric terms. The script's function `row` evaluates $P_{jk}(z)$ by discarding $(x,y)$ terms and replacing $(y,V^a y)$ by $z^a$. Determine the radial entry by $(x,M_{jk}x)=\operatorname{tr}V^{j+k+2}$. Thus the required scalar is
$$
\frac{r^i}n\operatorname{tr}V^{j+k+2}
+\sum_{t=0,1,8}m_t(3t-2)^i P_{jk}(3t-2).
$$
Here $b_{jk}$ is a scalar, zero if $j+k<2$. First reduce the contraction to $\operatorname{tr}(V^iP_{jk}(V))+b_{jk}r^i n$ at cost $i+j+k$. Only then substitute $b_{jk}n\equiv\operatorname{tr}(V^{j+k+2})/n-P_{jk}(r)$ at cost at most five. The first trace in the display has degree at most five. Applying $V^i$ to the radial term uses only $Vx\equiv rx$ and $x\cdot x\equiv n$. The script uses the mixed formulas directly, including the cyclic fifth with repeated $x$. This computation never presumes actual axes.

Apply §2's sum of squares to the first slot of $Z$. The stress correction in $32H-H^2$ is exactly $xx^t/27$ because $16\operatorname{pr}_{\mathbb R\omega} L_e u=(x,u)\omega/18$. Contracting $H_1 Z=D+x_1C$ against $x$ gives $R\partial_x Z\equiv nC$ at cost four, where the contraction is in the first slot. Thus
$$
32\langle Z,H_1 Z\rangle-\|H_1 Z\|^2-\|\partial_x Z\|^2/27
\equiv 32\langle Z,D\rangle-\|D\|^2.
$$
Indeed in the first term $\langle Z,x_1C\rangle\equiv n\|C\|^2/R$. The cross term $\langle D,x_1C\rangle$ vanishes. In the last term reduce the squared contraction by first replacing **one** factor, then the other. The cost is at most seven and the coefficient of $\|C\|^2$ vanishes by $R(32-R)=n/27$. The left side is a sum of Norton squares with factors of degree at most three. Taking moments proves $[D]=0$ entrywise for $s\ge3$.

Suppose now that a nonzero complex vector $z$ solves
$$
z\cdot z=0,\quad z*z=0,\quad D_{\mathrm{top}}(z)=0
$$
with $D_{\mathrm{top}}$ the homogeneous degree-three part. Normalize $z\cdot\bar z=1$ and write $z=(a+ib)/\sqrt2$ for orthonormal real $a,b$. Then $g=z*\bar z=a*a=b*b$ and $a*b=0$, so $g\perp a,b$. Put $q=\|g\|^2$ and $M=r/\sqrt n$. Evaluating $D_{\mathrm{top}}$ on three copies of $\bar z$ gives
$$
\frac2{27}\left(\|z*g\|^2+f(g,g,g)\right)
=\frac{134}{81}q+\frac{1148}{243}.
$$
Here the norm of a complex vector is Hermitian. Indeed the highest term of $H_1 T f$ is $-V_1(V_2+V_3)^2 f/27$ and the quadratic coefficients of $A_1+2B_1$ sum to $-25192/3$.

The sharp primary trilinear bound gives $q\le M^2$ and $\|z*g\|^2\le M^2 q$. For $q>0$, apply the cubic bound to the two unit vectors $(g/\sqrt q\pm a)/\sqrt2$ and average. This gives
$$
f(g,g,g)\le q^{3/2}(2\sqrt2 M-3\sqrt q)\le (2/3) M^2 q.
$$
The last inequality maximizes a quadratic in $\sqrt q$. The left side of the preceding equality is at most $(10/81)M^2 q$. Since
$$
\left(\frac{10}{81} M^2-\frac{134}{81}\right) M^2<\frac{1148}{243},
$$
this is impossible, also for $q=0$. Thus the three families of top forms have no common complex projective zero.
