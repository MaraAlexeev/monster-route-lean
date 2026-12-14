# A small amount of spectral freedom

Suppose $X$ is a real symmetric fixed point of $T$, the quadratic map defined below. **If every singular value of $X$ lies between 0.94 and 1.06, then $X$ preserves multiplication exactly.** A negative eigenvalue then certifies a third solution. This trades the full tensor equation for a matrix equation with one scalar restriction on each singular value.

Under the [first four mixed trace identities](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/FirstOrbit.md#the-tetrahedron-estimate) normalize the cubic $f:P\to P\otimes P$ to be isometric. Write $T(X)=f^t(X\otimes X)f$. For a real symmetric $X$ write $B=|X|$ and $S=\mathrm{sign}(X)$. Let $0<mI\le B\le MI$ and set
$$
 s=(M^2+m^2)/2,\qquad \gamma=(M^2-m^2)/(M^2+m^2).
$$
Assume $C=ST(X)$ is symmetric and $C\ge\tau I$. Set $g=S^{\otimes3}f$, $W=B\otimes B$, $h=g-f$, $Q=h^th$, $Z=\operatorname{skew}(g^tf)$. Then $C=g^tWf$ and
$$
 4C=(g+f)^tW(g+f)-h^tWh
 \le4M^2I-(M^2+m^2)Q.
$$
Since the skew part of $C$ vanishes and $f^tWf$ is symmetric, $s Z=-\operatorname{skew}(h^t(W-sI)f)$, whence $\|Z\|_F\le\gamma\|h\|_F$.

The [tetrahedron estimate](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/FirstOrbit.md#the-tetrahedron-estimate), rescaled by $A$, gives
$$
 \frac{744}A\|h\|_F^2\le \frac{131}{338}\|Q\|_F^2+\frac{93}{169}\|Z\|_F^2,
 \qquad A=13858/3.
$$
Since $Q$ is positive semidefinite, $\|Q\|_F^2\le\|Q\|_{\mathrm{op}}\operatorname{tr}(Q)=\|Q\|_{\mathrm{op}}\|h\|_F^2$. Thus $S$ is an exact symmetry if
$$
 \frac{131}{338}\frac{4(M^2-\tau)}{M^2+m^2}+\frac{93}{169}\gamma^2<\frac{744}A.
$$
At $m=\tau=1-\delta$, $M=1+\delta$ the slack is $496730295/43618616249$ for $\delta=.06$, and still positive at $.064$ where it is $1255652020/1705536771809$.

If $T(X)=X$, the hypotheses on $C$ follow with $\tau=m$. Once $S$ preserves the cubic, $T(B)=B$ by equivariance in the output, since $T(SB)=ST(B)$. Let $Y=B-I$. In terms of the **unscaled** operator $K(M)=\sum_i F_{e_i}M F_{e_i}$ from the original slices one has
$$
 (I-2K/A)Y=f^t(Y\otimes Y)f.
$$
The symmetric spectrum of $K$ is contained in $\{A,899,155/3,-7/3\}$. The left side has Frobenius norm at least $(1-1798/A)\|Y\|_F$ by the four symmetric eigenvalues. The right side has norm at most $\|Y\|_{\mathrm{op}}\|Y\|_F$ since $\|(I\otimes Y)f\|_F=\|Y\|_F$. Thus for the stated parameters $X=S$.

More generally, if the symmetric part of $C$ is at least $\tau I$ and $\|\operatorname{skew} C\|_F\le \epsilon$, the same argument gives
$$
 \left(\sqrt{\frac{169}{93}\left(\frac{744}A-\frac{131}{338}\frac{4(M^2-\tau)}{M^2+m^2}\right)}-\gamma\right)
 \|h\|_F\le \epsilon/s
$$
whenever the sufficient strict inequality holds. This bounds the total sign error for use in [the approximate sign test](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/ApproximateSign.md).

**Geometric limit.** An extremum of $\langle X,T(X)\rangle$ over an orthogonal conjugacy class gives $[X,T(X)]=0$ by differentiating in skew directions. This ensures symmetry of $C$ but supplies no lower bound on its least eigenvalue. Indeed the class of any exact negative of a symmetry has such a stationary point with $C=-I$, even at $B=I$. Finding an extremum with the required positive lower bound remains open.

## Why these fixed points are local maxima after normalization

Write $N=196883$. On the sphere of real symmetric matrices with $\operatorname{tr}(X^2)=N$, consider $\Phi(X)=\langle X,T(X)\rangle$. Its derivative in the direction $E$ is $3\langle E,T(X)\rangle$ since the three slots of the multiplication tensor are interchangeable. A critical point with positive value has $T(X)=\lambda X$ for $\lambda=\Phi(X)/N>0$. If the singular values of $X/\lambda$ are in the stated interval, then $X/\lambda$ is an exact orthogonal sign by the fixed point argument. The sphere normalization forces $\lambda=1$.

Conversely, at any exact sign $S$, including the identity, the constrained second derivative in a tangent direction $E$ is

$$
 3\left(2\langle SE,K(SE)\rangle/A-\|E\|_F^2\right).
$$

Indeed differentiating $T$ at $S$ and multiplying on the left by $S$ gives $2K(SE)/A$ since $(S\otimes S)f=fS$. The constraint gives $\operatorname{tr}(SE)=0$. The symmetric and skew parts of $SE$ both have Rayleigh quotient at most $899$ by the four-trace spectra. The displayed expression is therefore strictly negative for $E\ne0$. This explains why a local search can converge stably to the identity even if other signs exist. To force a third solution it would suffice to force a different critical point in the specified interval.

## Dropping symmetry of the trial matrix

The fixed point argument also works for an arbitrary real matrix with all singular values in the stated interval. Use the polar decomposition $X=SB$ with $B=(X^tX)^{1/2}$ and orthogonal $S$. In this paragraph take $g=(S^t\otimes S^t)fS$ and $C=S^tT(X)$. The cubic of $g$ is the cubic of $f$ evaluated on three inputs transformed by $S$. Thus $g$ satisfies the same trace laws, and $C=g^tWf=B$ at a fixed point. The previous bounds and the proof for $B$ apply unchanged. We obtain an exact orthogonal symmetry $X=S$. An element of even order gives an involution by taking its half-order power. An element of odd order alone would not supply that conclusion.
