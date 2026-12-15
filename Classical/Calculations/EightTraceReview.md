# Charge eight and the 496 joint eigenvalues

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Independent review, 15 December. **Pass for [EightAxes](EightAxes.md).** I recover the proposed traces, including the minus sign in the weighted difference. They imply that the entire energy-two algebra acts by commuting operators on the energy-half space. The 496 different joint eigenvalue vectors are exactly the unit peaks in the energy-two algebra, each occurring 256 times. Every one has 255 distinct perpendicular partners.

I assume the [real positive algebra and primary trace identities](../Reconstruction/Recovery.md) through four and the repeated fifth, together with the charge-eight split of [TwoEnergies](TwoEnergies.md). I use Norton equality, the unit cubic bound and the transverse spectrum of a peak from [Foundations §§2–3](../Reconstruction/Foundations.md). This review does not establish existence of the split.

## 1. Use full products in all the trees

Write $T(a,\ldots,d)=\operatorname{tr}(L_a\cdots L_d)$ and $g_{ij}=(x_i,x_j)$. In this review $[ij|k|lm]=f(x_i x_j,x_k,x_l x_m)$ uses the **full** product on both pairs. For primary inputs the full traces of lengths two and three are $4620g_{12}$ and $900f_{123}$. At lengths four and five I get

$$
\begin{aligned}
T(a,b,c,d)&=166\big[(ab,cd)+(ad,bc)\big]-116(ac,bd)\\
 &\quad+52\big[(a,b)(c,d)+(a,c)(b,d)+(a,d)(b,c)\big],\\
T(x_1,\ldots,x_5)&=\sum_{\rm cyc}\big(30[12|3|45]+4[14|3|25]-22[15|3|24]\big)
 +8\sum_{i<j}g_{ij}f_{\widehat{ij}} .
\end{aligned}
$$

The hat denotes the other three slots. The second formula requires a repeated input. Here is a check of the normalization. In the scalar and primary block expansion, one visit to the scalar line adds $1/3$ times the cyclic sum of the adjacent paired tree with projected products. Two visits add $1/9$ times the two adjacent metric pairings at length four or $1/9$ times the cyclic sum of $g_{12}f_{345}$ at length five. Thus with projected products the two metric coefficients become $322/3,40/3$ at length four and $62/3,10/3$ at length five. Replacing a projected tree by its full version subtracts $1/3$ of the corresponding metric term for each end pair. At length five the two coefficients therefore become

$$
62/3-(60-22)/3=8,\qquad 10/3-(8-22)/3=8 .
$$

At length four they both become 52. The completely symmetric metric corrections will cancel in the ordered differences.

## 2. The three moments on each energy space

Set $E=L_e$, $q=e-\omega/3$, $Q=L_q=E-2I/3$, $A=B_2$, $H=B_{1/2}$, $u=e/2$ and $V=A\cap u^\perp$. Thus $u$ is the unit of $A$ and has norm one. Since $(\omega-e)a=0$ on $A$, Norton equality gives $[E,L_a]=0$. For $z\in B_0$ also $[E,L_z]=0$, so $az$ is simultaneously in $B_0$ and $B_2$, hence zero. In particular $A$ is closed and $V$ is primary.

We have $\|q\|^2=8/3$, $q^2=2q/3+4\omega/9$, and $q$ acts on $A$ by $4/3$. For a primary unit $a\in V$, the traces with $Q^i$ inserted are as follows. The last row is the coefficient of $f(a,a,a)$, valid even if it vanishes.

| Word after the insertion | $i=0$ | $i=1$ | $i=2$ |
|---|---:|---:|---:|
| $L_a$ | 0 | 0 | 0 |
| $L_a^2$ | 4620 | 1200 | $1568/3$ |
| $L_a^3$ | 900 | 288 | 128 |

For example $T(q,q,a,a)=216(4/3)^2+52(8/3)$, and $T(q,q,a,a,a)=[60(4/3)^2+8(8/3)]f(a,a,a)$. Here $q^2$ acts on $A$ by $(4/3)^2$. Shifting to $E^i$ gives rows $(0,0,0)$, $(4620,4280,4176)$ and $(900,888,912)$.

Let $(m_0,m_1,m_2)$ be one of those shifted rows. The zero space contributes nothing. The energy-two contribution is $(2m_2-3m_1+m_0)/3$, and the energy-half contribution is twice $m_0-m_1$ plus twice the energy-two contribution. Writing $R_a=L_a|_A$ and $D_a=L_a|_H$, this gives

| Sector | Linear | Quadratic | Cubic |
|---|---:|---:|---:|
| $A$ | 0 | 44 | $20f(a,a,a)$ |
| $H$ | 0 | 768 | $64f(a,a,a)$ |
| $B_1$ | 0 | 3808 | $816f(a,a,a)$ |

The columns polarize on $V$. A trace of three symmetric matrices is symmetric in all three arguments by cyclicity and transpose.

## 3. The projection needed for the length of a character

For a unit $y\in H$ put $Y=L_y$. Here $qy=\lambda y$, $q^2y=\mu y$ and $(q q^2)y=\nu y$ with

$$
\lambda=-1/6,\qquad \mu=7/9,\qquad \nu=10/27 .
$$

In particular $\mu\ne\lambda^2$. In the three cyclic tree sums for $qqqyy$ the counts of $(\nu,\lambda\mu,\lambda^3)$ are respectively $(2,2,1),(0,2,3),(1,2,2)$. Pairing the two $y$'s gives $\nu$, putting one $y$ at the central slot gives $\lambda\mu$, and separating them between the two end pairs gives $\lambda^3$. Hence

$$
\begin{aligned}
T(q,q,y,y)&=166\mu+50\lambda^2+52(8/3)=1615/6,\\
T(q,q,q,y,y)&=38\nu+24\lambda\mu-2\lambda^3+
8(8/3)(3\lambda+2/3)=523/36 .
\end{aligned}
$$

The first two traces are $4620,-150$. Shifting gives $\operatorname{tr}(E^iY^2)$ for $i=0,1,2,3$ equal to $4620,2930,4245/2,6887/4$. The exact spectral projector is $P_A=E(E-I/2)(E-I)/3$. Thus

$$
\operatorname{tr}(P_A Y^2)=\frac{6887-12735+5860}{12}=1.
$$

No commutation of $E$ with $Y$ was used. In particular the calculation does not replace $P_A Y^2$ by $(P_A Y)^2$.

## 4. The sign of the ordered difference

Write $G=(a^2,b^2)-\|ab\|^2$, $W=L_a^2L_b^2-L_aL_bL_aL_b$ and $\Delta_J=\operatorname{tr}_J W$ for an invariant sector $J$. First take $a,b\in V$ with no orthogonality or normalization imposed. The fourth formula gives $\operatorname{tr}W=282G$. Each full fifth tree with one $q$ evaluates to $4/3$ times either $(a^2,b^2)$ or $\|ab\|^2$, using closure of $A$. The counts of the first alternative among the five cyclic rotations are

| Word | $[12|3|45]$ | $[14|3|25]$ | $[15|3|24]$ |
|---|---:|---:|---:|
| $qaabb$ | 3 | 0 | 2 |
| $qabab$ | 0 | 3 | 2 |

For instance it suffices to count rotations with an $aa$ or $bb$ end pair. The symmetric terms cancel. As a check against the projected convention of EightAxes §4, the two cyclic metric differences are $8p/3,-8p/3$ for $p=\|a\|^2\|b\|^2-(a,b)^2$. Each projected tree subtracts a third of the metric term for each end pair, giving the three differences $4G-16p/9,-4G+16p/9,0$ in that convention. With full trees the calculation is shorter,

$$
\operatorname{tr}(QW)=\tfrac43(3\cdot30-3\cdot4)G=104G,\qquad
\operatorname{tr}(EW)=(104+188)G=292G .
$$

The difference $\operatorname{tr}((I-E)W)$ kills $B_1$, and $W$ already kills $B_0$. The claimed sign follows,

$$
\boxed{\tfrac12\Delta_H-\Delta_A=-10G.}
$$

This extends to $a,b\in A$ because $G$ is unchanged by adding any multiple of the unit of $A$ to either argument. Also $\Delta_J=\|[L_a,L_b]|_J\|_{\rm HS}^2/2$ and $L_u$ is scalar on each sector. As an arithmetic stress test I evaluated the projected formulas with direct scalar-block matrix corrections on eight rational six-dimensional sample tables. I varied the free cubic coefficients, allowed components of products outside the tested plane, and used nonorthogonal inputs. All coefficient checks agreed. These were substitution tests of the formulas, with the primary traces supplied, not examples of the full trace-law algebra.

## 5. Why the operators commute on $H$

Fix a unit $a\in V$ and sum over an orthonormal basis $b$ of **all** $A$. The first two columns of §2 give

$$
\sum_b b^2=156u,\qquad
\sum_b R_b^2=44I+112uu^t.
$$

For the second identity its bilinear form at $c,d$ equals $\operatorname{tr}_A(R_cR_d)$. Similarly the bilinear form of $\sum_b R_b R_a R_b$ equals $\operatorname{tr}_A(R_c R_a R_d)$. Splitting $c,d$ along $u$ and using the cubic column gives

$$
\sum_b R_b R_a R_b=20R_a+24(au^t+ua^t).
$$

It follows that

$$
\begin{aligned}
\sum_b G(a,b)&=156-44=112,\\
\sum_b\Delta_A(a,b)&=(44^2+112)-(20\cdot44+48)=1120 .
\end{aligned}
$$

Section 4 now gives $\sum_b\Delta_H(a,b)=0$. Each term is half a squared norm, so all vanish. Linearity and $D_u=I/4$ finish the claim for every pair in $A$. In particular $\Delta_A=10G$ everywhere.

## 6. Every joint eigenvalue vector is a peak

Simultaneously orthogonally diagonalize the $D_a$. Index a joint orthonormal eigenbasis of $H$ by $s$, keeping all $N=126976$ repetitions. Define $x_s\in A$ by $D_a y_s=(x_s,a)y_s$. Then $(u,x_s)=1/4$. By §3,

$$
\|x_s\|^2=\sum_b\|b y_s\|^2=\operatorname{tr}(P_A L_{y_s}^2)=1 .
$$

Write $x_s=u/4+v_s$ with $v_s\in V$. Thus $\|v_s\|^2=15/16$. For $C=f|_{V^3}$ the primary entries of $R_a$ for each unit $a\in V$ have squared norm $44-2$, since the two off-diagonal unit blocks each cost one. Consequently $\|C\|^2=155\cdot42=6510$. The cubic trace on $H$ gives $\sum_s v_s^{\otimes3}=64C$, so

$$
\frac1N\sum_s f(x_s,x_s,x_s)
=\frac{1+45}{64}+\frac{64\cdot6510}{126976}
=\frac{23}{32}+\frac{105}{32}=4.
$$

The unit cubic bound forces equality term by term. Hence $x_s^2=4x_s$ and $x_s/2$ is an axis.

Conversely take any unit peak $x\in A$. Pairing its square with $u$ gives $(x,u)=1/4$. Thus $D_x=I/16+D_{x-u/4}$, with traces $7936$ and $1216$ for its first and second powers. The transverse spectrum of $L_x$ is contained in $\{0,1/8,1\}$, and $H\perp x$. Therefore the multiplicity of one on $H$ is

$$
(1216-7936/8)\cdot8/7=256 .
$$

That eigenvalue is precisely $(x,x_s)=1$, equivalent to $x_s=x$ by unit length. This proves both exhaustiveness and the uniform multiplicity. Dividing by 256 gives 496 distinct peaks. The multiplicities of $1/8$ and zero on $H$ are $61440$ and $65280$, hence 240 and 255 other peaks respectively. The term “character” here means the simultaneous eigenvalue functional. It is not assumed to be multiplicative for the product of $A$.

## Additional consistency check

The 496 vectors span $A$. Their second moment is $3I+28uu^t$ by §2, division by 256, and their common unit component. Their Gram matrix is $I+M/8$, where $M$ joins points of inner product $1/8$. The eigenvalues of $M$ are $240,16,-8$ of multiplicities $1,155,340$. In particular $M^2=128I+8M+112\mathbf1\mathbf1^t$, so adjacent points have 120 common neighbors and nonadjacent distinct points have 112. This conclusion requires no graph classification.
