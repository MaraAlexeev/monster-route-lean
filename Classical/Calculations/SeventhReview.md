# Seventh-moment review

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

**Pass.** Under the real positive primary table hypotheses of [Seventh](../Tests/Traces/Seventh.md), a stationary unit primary direction with at most three distinct transverse eigenvalues is an Ising direction up to sign. The positive local maximum defect also passes. There is no existence conclusion. The determinant in [weighted_seventh.py](weighted_seventh.py) needs a nonvanishing justification before division. The following version avoids that division altogether in the three-value proof.

## An orthogonal cubic and two recurrence errors

Write $F_x x=mx$, orient $x$ so $m\ge0$, and set $s=m^2$. Let $L$ sum over the eigenvalues $z$ of $F_x$ on the primary complement of $x$, with multiplicity. Thus $T_j=L(z^j)$ subtracts one copy of $m^j$ from the primary trace, even at $j=0$. The first six moments are

$$
\left(196882,-m,\frac{13858}{3}-s,m(899-s),
\frac{2050}{9}+\frac{644}{3}s-s^2,
m\left(\frac{1075}{9}+\frac{175}{3}s-s^2\right)\right).
$$

Put $\alpha=7m/4$. In the seventh identity $v=mx$ gives the five forest values $m,m^3,m^3,m^5,m^5$, and $F_v=mF_x$. Removing the stationary line therefore gives

$$
T_7-\alpha T_6
=-\frac{637}{54}m-\frac{2513}{36}m^3-\frac{301}{12}m^5+\frac34m^7.
$$

The last correction is essential. Use the polynomial from [ThreeReview §3](ThreeReview.md)

$$
\begin{aligned}
Q(z)&=Az^3+Bz^2+Cz+D,\\
A&=69(526604-8319s), & B&=81m(8319s-202964),\\
C&=-99828s^2+1538913s-1791700, & D&=-40m(327s-5495).
\end{aligned}
$$

Define $r_j=L(z^j Q)=A T_{j+3}+B T_{j+2}+C T_{j+1}+D T_j$. Substitution gives $r_0=r_1=r_2=0$. One more substitution gives

$$
\begin{aligned}
\mathcal D&=(\alpha A+B)r_3-A r_4\\
&=\frac34m(2116-141s)(2343s+6724)(3009s+5776)(8319s+37156).
\end{aligned}
$$

The combination is forced by the unknown sixth moment. The terms involving $T_6,T_7$ combine to $-A^2(T_7-\alpha T_6)$. This check uses only polynomials and remains valid at $A=0$.

On at most three nodes interpolate $Q$ there by a polynomial $R$ of degree at most two. Then $L(Q^2)=L(RQ)=0$, so $Q$ vanishes pointwise. Thus $r_3=r_4=0$ as well. The factorization leaves $m=0$ or $s=2116/141$. At zero, $Q/A=z(z^2-25/507)$ and the number of nonzero eigenvalues counted with multiplicity would be $(13858/3)(507/25)=2342002/25$. This is impossible.

Consequently $m=46/\sqrt{141}$. The three roots are $(-1,1/2,11)/\sqrt{141}$ with multiplicities $(96255,96256,4371)$ from $T_0,T_1,T_2$. The full element $e=\omega/48+\sqrt{141}\,x/24$ satisfies $e^2=2e$ and $\|e\|^2=1/4$. The sign automorphism uses the mixed laws in [SharpSign §§4–5](../Notes/SharpSign.md). This identifies an axis of the real weight-two algebra.

## The defect at a positive local maximum

The preceding argument excludes support of size at most two. Consequently the Gram matrix $H=(T_{i+j})_{0\le i,j\le2}$ is positive definite. Since $\det H=\frac49(2343s+6724)A$, we now have $A>0$ without a prior sharp bound.

By orthogonality $L(Q^2)=A r_3$ and $L(zQ^2)=A r_4+B r_3$. Therefore

$$
\mathcal D=L((\rho-z)Q^2),\qquad \rho=\alpha+2B/A.
$$

Dividing by $A^2$ recovers the monic defect in the script. For a positive local maximum of the primary cubic on its unit sphere the transverse Hessian is $6F_x-3mI$, so $z\le m/2$. Directly,

$$
\rho-\frac m2=\frac{m(50157708+2520657s)}{4A}>0.
$$

It follows that $\mathcal D\ge(\rho-m/2)L(Q^2)\ge0$. In particular $s\le2116/141$, and equality holds exactly at the three-value spectrum.

At a full-cubic positive local maximum $q$ of value $M$, let $e=2q/M$ have primary part $u$ and charge $c$. The Hessian bounds the transverse energies of $L_e$ by one, excluding $e=\omega$ and hence $u=0$. On the transverse primary space this gives $c/12+\|u\|z\le1$, the same inequality $z\le m/2$ for $x=u/\|u\|$ since $m=(2-c/6)/\|u\|$. The trace and second moment exclude $m\le0$ under that Hessian bound.

## Checks

I reran the seventh tensor Gram computation and obtained the stated six coefficients, zero final remainder and the stated overlap coefficient $54$. I also reran the monic calculation. Independently I checked the cleared recurrences, determinant, defect and weight difference using exact rational arithmetic at all integers $-12\le m\le12$, with the full sixth trace set to $0$ and $1$. After substitution these identities are affine in that trace and of degree at most thirteen in $m$, so the evaluation checks suffice. The tensor check reused the local graph evaluator.
