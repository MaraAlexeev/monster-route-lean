# Review of the five-percent criterion

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, December 15. **Pass** for [FivePercent](FivePercent.md) with the stated extra gap on the **full** unit sphere. The argument gives a sufficient test for the existence of an axis. Finding a row that passes remains open.

## Audit

At a stationary value $M>0$, the unit vector $u$ satisfies $u^2=Mu$, so $e=2u/M$ has $e^2=2e$ and charge $8/M^2$. Thus $M=4$ gives the required axis and the gap bounds the cubic by $m=\sqrt{80/7}$ in its absence. This agrees with the normalization in [Count §4](../AxisMoments/Count.md). I used that gap as a hypothesis. The [two-plane proof](../OneDirection/PairRoute.md) uses Norton on the full algebra, available by [Foundations §2](../Reconstruction/Foundations.md). Only the cubic ceiling changes in bounding the two diagonal terms. Neither stationarity of the chosen row nor a weight-five mode calculation is required.

I get $a^2=233/240$, $B^2=51076/4893$ and tilt coefficient $24551/54240>9/20$. In §2, $R x=0$ allows removing one zero eigenvalue from the tail. With $D$ as there, the difference of the two extreme bounds is exactly
$$
12\|(X+pI/32)D\|_{\rm F}^2+\|SUS-D\|_{\rm F}^2+2\|SUx\|^2.
$$
This requires no commutation. I expanded $U=(1+3v/512)I+6X^2+3pX/8-5R/2$ using [GlobalPI §3](GlobalPI.md). All six coefficients agree. On the square of side 11 the partial derivatives satisfy $H_b\ge5328.7265625$ and $H_v\ge-1486.265625$, sufficient for the claimed monotonicity. The endpoint is
$$
H(B^2,B^2)=1759506854682377/21792038912=80740.809145\ldots .
$$
Thus $k+5\eta_k>116141$ holds, including both endpoints in $k$. At $k=115000$ the stated estimate permits a tail of $228.2$. For clarity I suggest writing “captures at least 95% of the squared Frobenius norm” in the projection argument. The Haar mean refers to the span of all outputs and does not rule out exceptional random projections.

## A slightly stronger short certificate

The tilt is equivalently
$$
u^2-mu=a^2(x*x-Bx),\qquad m-f(u)=a^3(B-p).
$$
The two-plane bound gives $\|u^2-mu\|^2\le(m-f(u))(3m-f(u))/2$. Thus
$$
B^2-b\ge(B-p)\left(2B-m/a-a^2(B-p)/2\right)\ge(B^2-v)/3,
$$
using $m/(aB)=120/113<7/6$ and $a^2<1$.

Replace $p/32$ by $p/36$ in the square. The same expansion now gives
$$
H=35014+6171b-36b^2-73bv/18+95777v^2/23328-76897v/54 .
$$
Since $b\ge v$ by Cauchy and $v<11$, the last three terms sum to at most $-1423v$. Increase $b$ to the tilt bound above, then increase $v$ to $B^2$. This works since $6171-72\cdot11>3\cdot1423$. Using $B^2<10.44$ yields
$$
H\le35014+4748B^2-36B^4<80660,
\qquad k+5\eta_k>116222.
$$

## Reference charge-one row

For the rank-one coordinate $P$ along a shortest line use $x=\sqrt{48/23}(P-\omega/24)$. The unit contributes no alternating output. On an energy $h$ of $L_P$, the full row Gram operator has eigenvalue $(48/23)h(2-h)$ after normalization, since $P^2=2P$. Passing to primaries removes just one zero. From [Coordinates](../Reconstruction/Coordinates.md) and [Recovery §2.4](../Reconstruction/Recovery.md) the positive entries in ascending order are

| $h$ | Squared singular value | Multiplicity |
|---:|---:|---:|
| $1/16$ | $93/368$ | 94,208 |
| $1/8$ | $45/92$ | 47,104 |
| $1/2$ | $36/23$ | 4,600 |
| $9/16$ | $27/16$ | 4,096 |
| $1$ | $48/23$ | 23 |

These sum with multiplicity to 61,008 at rank 150,031. Hence $\eta_k=(150031-k)93/368$ for $55823\le k\le150031$. The optimal captured fraction at $k=100627$ is **$2087/2624\approx79.5351\%$** with tail $49941/4$. At $k=115000$ it is **$206377/241408\approx85.4889\%$**. This coordinate misses the proposed test even in the reference algebra.
