# Independent review of the mixed test

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

**Verdict.** The proof in [SpectrumPI](SpectrumPI.md) survives. With exactly the same projection and matrix test I get the stronger strict inequality $\tau^2>14/25$. The last section gives a proof with only rational endpoint comparisons. This is a Research calculation under the hypotheses of [Half](Half.md). It does not establish existence near 8.

I use the preliminary Norton and cubic estimates and the repeated-slot fifth trace from [Foundations](../Reconstruction/Foundations.md), without recalculating the graph norm. I also use the previously reviewed critical point and strict half bound. My [independent check](mixed_joint_verify.py) does not import any earlier certificate. From this directory run `python3 -B mixed_joint_verify.py`.

## The operator estimate

Write $e=p^2-up$. Invariance gives $(e,j)=(e,x)=0$ since $(p,j)=1$ and $xp=ux$. Thus $(e,y)=\delta$, $(e,z)=0$ and $\delta^2\le rQ$. The splitting on $x^\perp$ is legitimate since $R$ and $X^2$ both preserve that space and $X^2v=uv$. In particular $(R-uI)v=e$. This proves $a^2+\|b\|^2=Q/U$ with $a=\delta/U\ge0$.

Since $K$ has exactly one positive eigenvalue there and its first pivot is $2u+a>0$, its Schur complement is nonpositive. The other Schur estimate uses $R-X^2\ge0$. A zero first pivot forces the off-diagonal vector to vanish, so no division by a potentially zero quantity is necessary. Combining the estimates gives
$$
 2uC+(4u+3a)F\le u(2u+a)I.
$$
As $F\ge0$ this gives $C-uI\le(a/2)I$. Taking absolute values in the off-diagonal part of the Rayleigh quotient then bounds $l-u$ by the norm of the indicated two-by-two comparison matrix. Its squared Frobenius norm is $5a^2/4+2\|b\|^2\le2Q/U$. The omitted radial direction contributes zero to $R-uI$, which is harmless. This proves the proposed estimate, including $l=u$.

## Word order and metric terms

I recomputed every full trace by starting with the [primary rules](../Notes/Local-algebra-next.md). For a cyclic word, mark each possible nonempty subset of internal indices at which the scalar unit vector is used. Consecutive marks vanish. Every arc between marks gives an open primary chain, times $1/3$ from its two ends. Summing over marks, plus the unmarked primary trace, keeps all scalar corrections including two disjoint visits. For the open chains the Gram matrix in the list $z,y,e$ is
$$
\begin{pmatrix}1-3t^2&3rt&0\\3rt&r&\delta\\0&\delta&Q\end{pmatrix}.
$$
Use $z*z=y-2tz$, $z*y=rz-ty$, $y*y=(r-1/3)y+e$. In each fifth-order tree encountered at least one end pair has no $e$ component after multiplication. Its end can be multiplied by the central letter first. Thus no unspecified products with $e$ are needed.

In particular the two length-four words have common part
$$
216u^2-92u+20/3+(-360u^2+300u-60)t^2
$$
at $\delta=0$. The coefficients of $\delta$ in $ZZVV,ZVZV$ are $166,-116$. For $ZZVVV,ZVZVV$ the common part at $\delta=Q=0$ is
$$
60u^3-28u^2-4u+20/9+(72u^3-324u^2+180u-80/3)t^2.
$$
The extra terms are respectively
$$
 (36t^2+100u-38)\delta+38Q,\qquad
 (36t^2-4u+14)\delta-14Q .
$$
Thus both differences in the proposed proof are exact, including the metric contributions.

For $B=(I+18V)Z$, expand $BB^t=(I+18V)Z^2(I+18V)$. The linear trace terms agree by transposition. Of the terms quadratic in 18 the $V-rI$ part contributes $324(J-rE)$ and the $2X^2$ part contributes $648\|XVZ\|_{\rm HS}^2$. The test $S$ is symmetric, so the cross term can be written as the ordinary trace of $XVZS$. Its $V$ and $V^2$ terms use the interlaced words above. Its $Z^2$ term gives $D_4+tD_3$ by rotation alone. The calculation reproduces
$$
 T\ge P+(1809639/125-26406u-17496t^2)\delta+7857Q,
$$
where
$$
\begin{aligned}
P={}&-43011u^3+6156837u^2/250+13807488u/3125-40508918/15625\\
 &+(256608u^3-1652724u^2/25-22725486u/625+7085388/625)t^2\\
 &+(5351526/125-724464u/5)t^4 .
\end{aligned}
$$
On top of checking the moment masses, I checked the three original Bernstein tests by homogenizing each interval through $x=(a+bX)/(1+X)$ and dividing the resulting coefficients by binomial factors. The three minima are $11917/93750$, $55/384$ and $413013587/829440$. All are strictly positive. The measure example addresses only the indicated truncated scalar moments. It does not realize integer eigenvalue multiplicities or the mixed laws.

## Elementary strengthening to 14/25

Assume $1/2<u\le h=14/25$ and set $s=t^2$. Then $l\le1/3+4\sqrt{u-1/3}<9/4$. The centering trace reduces to
$$
1552-3288u+(347616u+67968)s/25-260352s^2/25.
$$
For $1/25\le s\le1/3$ its smallest corner value is $1785472/15625>100$, and it is separately concave. The same upper estimate as before is below 100. Hence $t<1/5$ after choosing sign, and $U=u-9u^2s\ge41/100$ by checking the endpoints in $u$.

On $[1/2,h]\times[0,1/25]$, $P-12500s$ is separately concave. The coefficient of $s^2$ is negative, and the second derivative in $u$ is
$$
 -258066u+6156837/125+(1539648u-3305448/25)s<0
$$
by the four corners. Its four values for $P-12500s$ are $397.089328,197.8743008,51.4476544,102.41467904$. Consequently $P>51+12500s$.

The coefficient of $\delta$ is at least $-311-17500s$. Since $r<5/22$, spending $2000Q$ bounds the loss by
$$
 (311+17500s)^2/35200\le3+700s
$$
by convexity and the two endpoints. Write $w=\max(l,h)-h$. As $5857\cdot41/200>1200$, the remaining $5857Q$ gives
$$
 T>48+11800t^2+1200w^2.
$$

On the radial direction the absolute factor in $B^tx$ is $18u-5\le18h-5$. For the other positive direction use $\|18R-5I\|\le18(h+w)-5$, valid since $18h-5\ge5$. The upper bound is
$$
\begin{aligned}
 T&\le(3/4+t)^2\left[2h(18h-5)^2+(2h+w)(18(h+w)-5)^2\right]\\
 &\le(3/4+t)^2(58+231w+1096w^2).
\end{aligned}
$$
Indeed the bracket expands to $903224/15625+(28829/125)w+(13644/25)w^2+324w^3$ and $w\le169/100$.

For each of the three intervals $[a,b]=[0,.04],[.04,.10],[.10,.20]$, put $d=(3/4+b)^2$. Completing the square in $w$ gives a lower bound on the difference between the two estimates of
$$
48+11800a^2-58d-\frac{(231d)^2}{4(1200-1096d)}.
$$
The denominators are positive and the three values exceed $1,7,62$ respectively. All decimals are exact rationals. This contradiction proves $\tau^2>14/25$, hence the same bound on the entire optimal circle and on $A$ at some cubic zero there.
