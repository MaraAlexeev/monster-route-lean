# The largest sectional gap and the concentration of an alternating output

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research exploratory argument for review. Use the full real metric product and a unitary VOA with zero weight one in the mode calculation. In the finite-dimensional estimates only the stated cubic ceiling, Norton and the primary trace laws are used.

For an orthonormal pair $x,y$ let
$$
 z=(x+iy)/\sqrt2,\quad Z=\bar z,\quad w=zZ,\quad u=zz,\quad
 N=\|w\|^2,\quad s=\|u\|^2,\quad
 g=(x^2,y^2)-\|xy\|^2=N-s.
$$
Products mean the full weight-two product unless a mode index is shown. Hermitian pairings on complex vectors are conjugate linear first. Use the complex bilinear pairing for modes in commutator formulas. At a global maximum of $g$, choose $x,y$ primary since the unit direction gives no gap. Stationarity in the plane Grassmannian gives
$$
 K=[L_Z,L_z],\qquad K z=-g z,\qquad
 a=wz,\quad b=uZ,\quad a-b=gz.
$$
Indeed for $C=[L_x,L_y]$ we have $Cy=gx,Cx=-gy,K=iC$. Furthermore $\|K\|_{\rm op}\le g$ by Cauchy in the positive Gram operator on exterior pairs. Set
$$
 A=(w,w^2),\quad P=\|a\|^2,\quad Q=\|b\|^2,\quad J=(b,a)=gs+Q,\quad
 C_0=(w,u\bar u),\quad H=\|uz\|^2,\quad h=|(z,w)|^2.
$$
Put $j=|(Z,u)|^2$. Then $h+j$ is the squared norm of the projection of $u$ onto the complexified plane. Indeed $(z,u)=(w,z)$ by invariance and the Hermitian convention.

Thus $P=g^2+2gs+Q$. Put $e=A-P,\ c=C_0-J,\ t=gs+Q-H$. The Gram matrix of $w(z,w)$ and $w(Z,u)$ for the alternating output $w(p,q)=p_0q-T(pq)/2$ is
$$
 \begin{pmatrix}e & c\\ c & c+t\end{pmatrix}\succeq0,\qquad 0\le t\le2gs,
$$
where the last bounds follow from $(u,K u)=H-Q$.

## Weight five without an assumed square-zero state

This calculation extends [SquareZeroBound](../AxisMoments/SquareZeroBound.md). Write $T=L_{-1},E=L_1$ and use VOA indices. Set
$$
 v=z_0 Z,\quad k=Z_0z-Tw/2,\quad v=Tw/2-k,\quad k_2=K\text{ on weight two},\qquad F=(k,w_1 k).
$$
The commutator $[Z_m,z_n]$ is $k_{m+n}+(m-n)w_{m+n-1}/2+\binom m3\delta_{m+n,2}$, and $[z_m,z_n]=(m-n)u_{m+n-1}/2$. We get
$$
 z_1 v=z_0 w+\tfrac12 u_0Z,\qquad
 Z_1 v=T\bar a-\tfrac12 \bar u_0 z,\qquad Z_2 v=gZ+\bar a .
$$
Hence
$$
 \begin{aligned}
 -2F&=(v,k_2 v)=\|z_1v\|^2-\|Z_1v\|^2=A+4J-C_0-4P,\\
 (v,w_1v)&=3A/2+F,\qquad \|v\|^2=N+g,\\
 \|z_0v\|^2&=2A-C_0/2+P+g^2 .
 \end{aligned}
$$
The first equality uses $(k,k_2 Tw/2)=(k,w_1 k)$ by skew symmetry. In the last formula commute $Z_2$ across $z_0$.

Form $X=z_{-2}w,\ Y=z_{-1}v,\ U=Z_{-2}u,\ D=X-2Y$. Before the weight-five projection I obtain
$$
 \begin{aligned}
 (X,X)&=4N+3A,& (Y,Y)&=N+g+3A,& (X,Y)&=3A-C_0/2-2gN+2h,\\
 (U,X)&=3C_0,&(U,Y)&=\tfrac52(C_0+H-Q)+2h .
 \end{aligned}
$$
Indeed the mixed entries use $(w,k_3 v)=-F$, $(w,w_2 v)=A$, $(u,u_2 v)=C_0+H-Q$. Moving a fourth mode across a negative one also contributes the scalar through $Z_4v$ or $z_4v$.

Use $\Pi=I-TE/8+T^2 E^2/112-T^3E^3/2016$ and
$$
 ED=-6z_0v,\quad E^2D=-24z_0w-6u_0Z,\quad E^3D=-48a-12b .
$$
For $X,U$ the projected Gram follows directly from [WeightFiveReferee](../WeightTwo/double-top/WeightFiveReferee.md). For the cross terms the auxiliary entries are $(z_{-1}w,z_0v)=-F+3A/2,\ (Z_{-1}u,z_0v)=3(C_0+H-Q)/2$. For clarity, $(u,u_2v)=(\bar u_0u,z_0 Z)$, where the first argument gets conjugated once again in the mode Gram formula. Also $\Pi X,\Pi U$ use the exterior squares of $z,w$ and $Z,u$ with squared norms $N-h,s-j$. The proposed final matrix is
$$
 \begin{aligned}
 \|\Pi D\|^2&=12g+8s-3g^2+5gs/4-8h-6e/7+2c+9t/28,\\
 (\Pi X,\Pi D)&=4N-gN+3e/7+c/7-4h,\\
 (\Pi U,\Pi D)&=4c/7+8t/7-4h,\\
 \|\Pi X\|^2&=2(N-h)+2e/7,\qquad \|\Pi U\|^2=2(s-j)+2(c+t)/7,\\
 (\Pi X,\Pi U)&=-2h+2c/7 .
 \end{aligned}
$$
For $s=0$ the first line gives the earlier $g\le4$. The main question is what happens for $s>0$.

## A six-point average on a circle

For real unit $p$ one has
$$
                  \|p^2\|^2\le8+f(p)^2/2,\qquad f(p)=(p^2,p).
$$
Indeed use the two-plane proof in [PairRoute §1](../OneDirection/PairRoute.md). With $p=c_1r-c_2q$, $c_1,c_2>0$, $c_1^2+c_2^2=1$, that proof gives $\mu=\|p^2-f(p)p\|\le c_1c_2(c_1f(r)+c_2 f(q))$ if $\mu>0$. Also $f(p)=c_1^3 f(r)-c_2^3 f(q)$ since the mixed terms cancel. In $2\mu^2+f(p)^2$ the resulting mixed coefficient is positive. Using the cubic ceiling 4 gives the bound $16(1-c_1^2c_2^2+2c_1^3c_2^3)\le16$. The $\mu=0$ case is immediate. On the circle $p=(e^{i\theta}z+e^{-i\theta}Z)/\sqrt2$ the average of $\|p^2\|^2$ is $g+3s/2$, and the degree is at most four. Now choose six equally spaced points where the third harmonic of $f(p)$ vanishes. This is always possible and the six-point mean of $\|p^2\|^2$ is unchanged. The first harmonic of $f$ has amplitude $3\sqrt{h/2}$, so the six-point mean of $f(p)^2$ is $9h/4$. Thus
$$
             g+\tfrac32s-\tfrac98 h\le8,\qquad h+j\le s.
$$
In particular $g+3s/8\le8$ holds in **every** plane before any stationarity assumption. The continuous average would lose a term $j/8$.

## Second variation of the gap

Write $\mathcal R(a,b;c,d)=(ac,bd)-(ad,bc)$ for the real curvature form and $R_x=L_{x^2}-L_x^2$. At a maximizing pair $x,y$,
$$
              2gI-R_x-R_y\ \succeq\ 3K
$$
on the complexified perpendicular complement of their plane. To see this take transverse real vectors $p,q$. Expand the gap on $(x+\epsilon p,y+\epsilon q)$ bounded by $g$ times the squared area. At second order one gets
$$
 (p,R_y p)+(q,R_x q)+2\mathcal R(x,y;p,q)+2\mathcal R(p,y;x,q)
 \le g(\|p\|^2+\|q\|^2).
$$
Add the version for $(-q,p)$. The cyclic identity makes the cross terms $6\mathcal R(x,y;p,q)$, and either sign is allowed by reversing $q$. Since $(p+iq,K(p+iq))=-2\mathcal R(x,y;p,q)$, this proves the assertion. Both operators preserve the plane and its complement. On the plane $R_x+R_y=gI$ and $K$ has eigenvalues $-g,g$ at $z,Z$. Thus the inequality applied to the transverse part of $u$ gives
$$
  3(H-Q+gh-gj)\le 2gs-g(h+j)-2C_0+H+Q
$$
since $(u,(R_x+R_y)u)=2C_0-H-Q$. Equivalently
$$
                    c\le t-gs-2gh+gj .
$$
This estimate requires only a metric algebra at a maximizing pair.

## Proposed bound at a maximum

I obtain the strict bound
$$
                            \boxed{g<16/3}.
$$
This uses the weight-five calculation. Its hypotheses include unitarity and the weight-one gap. It is not asserted for an arbitrary positive table satisfying only the four trace laws.

Indeed, assuming $g\ge16/3$, expand $\|\Pi(D+X/2-U)\|^2\ge0$. After collecting terms this gives
$$
 4g^2-33g/2\ \le\
 (29/2+g/4)s-5h/2-2j-5e/14+c-47t/28 .
$$
Use the second variation to bound $c$, then $e,t\ge0$ and $j\le s-h$. Since $g>2$ this gives
$$
 4g^2-33g/2\le (25/2+g/4)s-(3g+1/2)h
 \le (25/2+g/4)\tfrac23(8-g)
$$
by the six-point bound. At $16/3$ the left side is $232/9$ and the right side $664/27$. The former increases and the latter decreases thereafter. This proves the claim subject to the mode identities. [Scalar checks](sectional_checks.py) verify the Gram projection and final arithmetic.

**Revision note.** The initial trial interchanged $H,Q$ in the mixed $U,Y$ entry and used uncorrected volumes for the diagonal exterior pairs. The displayed proof uses the corrected adjunction, two corrected volumes, a different test vector, a discrete average and second variation.
