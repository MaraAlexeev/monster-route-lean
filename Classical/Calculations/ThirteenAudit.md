# Independent check of the 833-dimensional grading

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December 2026. **The bound and the recovery of the second stress in [ThirteenPI](ThirteenPI.md) pass under the stated one-peak hypotheses.** I take the forced support in [ThresholdRows](ThresholdRows.md) as given. The vanishing masses kill individual real entries. Every surviving triple has even parity for $W=E_1\oplus E_7$, as do the entries involving $y$ by diagonality of $T_y$. The resulting odd dimension is $238+595=833$.

## Two evaluations of the quartic

Use the notation of ThirteenPI, the Frobenius metric with ordered pairs, and $N=1938$. For $a,b\in D$ the operators preserve the $p$-energies and kill $v$, since $v^2=2e+30p/7$. Thus the extra eigenvalue 15 of $10A_p$ drops out. With $(f,p)=7/20$, the [expanded traces](FourB.md#trace-inputs-and-dimensions) give
$$
\begin{aligned}
\operatorname{tr}R(a)&=10(7/20)\,68(g,a),\\
\operatorname{tr}R(a)R(b)&=10(7/20)\big(4(a,b)+8(g,a)(g,b)\big).
\end{aligned}
$$
In particular $R^*R=14I+28gg^t$, with $\|g\|^2=57/5$ and $R(g)=7I/5$.

Polarization uses **full four-slot symmetry** from [BabyMoments](../AxisMoments/BabyMoments.md#the-quartic-and-its-normalization). For $x,z\in Y$, the diagonal quartic in [PeakPairs](PeakPairs.md) gives
$$
 U(x,x,z,z)=\frac{\|x\|^2\|z\|^2+2(x,z)^2}{7}
 +\frac9{14}\big((T_xx,T_zz)+2\|T_xz\|^2\big).
$$
The last terms pair $zz^t$ against $H(xx^t)$ and $2F(xx^t)$. Rank-one matrices span the symmetric matrices. In the fusion evaluation, $p/\|p\|$ contributes $J/35$, each $m_i/\sqrt\mu$ contributes $\mu\, T_i\otimes T_i$, and the remaining term is $RR^*$. For $a\in D$ the full mixed trace $\operatorname{tr}_X A_a A_{m_i}$ vanishes and equals $\mu(R(a),T_i)$, since $A_{m_i}$ is supported on $\mathbb Rv+Y$. The same block formula and second trace give $(T_i,T_j)=(38/\mu-2)(i,j)=(260/3)(i,j)$.

Subtracting gives $F=\tfrac79 RR^*-\tfrac16 H-\tfrac29 I-\tfrac4{45}J$. Equivalently for every symmetric $S$,
$$
 \frac{32}3\|S\|^2+\frac{76}{N}(\operatorname{tr}S)^2-(S,F(S))
 =\frac{76}3\|\Pi_T S\|^2+\frac{98}9\|\Pi_\perp S\|^2,
$$
where the projections are onto $\mathcal T=\operatorname{span}\{T_i\}$ and $(\mathcal T+R(D))^\perp$, respectively. This also proves the last block inequality by retaining just $T_y$ in the first squared norm, since $(76/3)/(260/3)=19/65$.

## Equality and the square of the recovered vector

Take $P$ to be an **orthogonal** projector. With $A,C$ as in the draft and $M$ the mass for two specified odd slots and one even slot, the ordered sums give $(P,F(P))=A+M$ and $(260/3)w=A+2M+C$. Thus $C-A$ equals $152w(833-w)/N$ plus twice the two nonnegative terms above. For a grading $C=A=0$. At $w=833$ this puts $P$ in $R(D)$, including its scalar part. The unique $R(d)=P/10$ has $(g,d)=833/2380=7/20$ and $14(d,d)=833/100-28(7/20)^2$, hence $(d,d)=7/20$.

The mixed terms can be checked without a separate polarization assumption. On $\mathbb Rv+Y$, extend $P$ by zero on $v$. The even part $A_{m_{(I-P)i}}$ commutes with $A_d=P/10$ there. The odd part $A_{m_{Pi}}$ is entirely off diagonal for this splitting. Both vanish outside this invariant space. Thus for **every** $i\in Y$,
$$
 2\mu\big((R(d^2)i,i)-\|Pi\|^2/100\big)
 =\|[A_d,A_{m_i}]\|_F^2
 =\|A_{m_{Pi}}\|_F^2/100
 =38\mu\|Pi\|^2/100 .
$$
The first equality uses the [commutator and product laws](MarkedCheck.md#six-equations-on-every-transverse-row) for both $d$ and $d^2\in D$. Hence $R(d^2)=P/5$ and injectivity proves $d^2=2d$. This uses no extension of the cubic sign to a VOA automorphism.

The partner argument also checks conditionally. The three original axes lie in $\langle e,p,v\rangle$ and kill $d$. Recovery of the partner is equivariant because its defining line is unique and the formula is unchanged under reversal of that line. Its nonidentity sign therefore centralizes the Klein four. Under the cited rank obstruction and sign uniqueness the partner is one of the three. At that center $a$ the old tricritical stress is $e+p-a$, perpendicular to the nonzero $d$, so their peak lines differ. This leaves the choice of center and the 4B case open. The calculation does not exclude index thirteen.

## What the block inequality still sees at thirteen

The difference of its right and left sides on the six block weights has **rank two**. In order $y,-5,1,5,7,11$, equality holds on $I,T_y,P,R(r)$, where $r$ is the complementary stress of [TriAudit §3](TriAudit.md#3-the-complementary-stress). Substitution gives the diagonal values of $R(r)$ as $(7/5,2/5,1/10,1/15,1/10,4/15)$. These four matrices are independent, since on the three even transverse blocks $R(r)$ is a genuine quadratic in three distinct $z$ values. Conversely the principal submatrix on $y,-5$ of the difference has diagonal $50078/5525,40579/325$ and off-diagonal $-4606/325$, of determinant $302526/325$. Here $\sum_c Z_{-5,-5,c}=63+51z_{-5}^2$ includes the restored $y$ slot. Thus there is no further equality direction among these six block weights.
