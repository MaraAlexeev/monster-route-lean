# A sharp inequality for a square-zero state

**AI-generated classical argument for expert review · 12 December 2026.** Assume a VOA of CFT type with vanishing weight one and a compact real form with positive invariant inner product. Normalize the vacuum to have norm one. These local hypotheses suffice. We do not need holomorphicity, central charge 24, modularity, or a matrix subalgebra.

Write $x_j=x_{(j)}$ and $xy=x_1y$ on weight two. Suppose $a,b$ are real unit vectors of weight two satisfying

$$
a^2=b^2=w,\qquad ab=0.
$$

Then

$$
\boxed{\ \|w\|^2\le4,\qquad \|w\|^2=4\quad\Longleftrightarrow\quad w^2=4w.\ }
$$

In particular equality gives an entire circle of charge-one stresses. This calculation supplies no lower bound forcing equality.

## Normalization and notation

The nonzero complex solutions of $x^2=0$ give precisely these pairs up to rescaling. Pairing the two real equations with $\omega$ gives equal norms and orthogonality. Also $w\perp a,b$ by invariance, for example $(b^2,a)=(b,ab)=0$. Use the Hermitian extension of the real inner product, conjugate linear in the first slot. Put

$$
z=(a+ib)/\sqrt2,\quad Z=\bar z,\quad N=\|w\|^2,\quad
A=(w,w^2),\quad B=\|wz\|^2.
$$

Thus $\|z\|=1$, $zZ=w$ and $z^2=0$. Write $T=L_{-1}$ and $E=L_1$ for the ambient translation and its adjoint.

We use the ordinary mode commutator, skew symmetry and quasi-primary adjunction as in [Carpi, Kawahigashi, Longo and Weiner, §§4–5, especially (59) and (85)](https://arxiv.org/pdf/1503.01260). In our indexing a quasi-primary $u$ of weight $h$ has

$$
(u_j)^*=(-1)^h(\bar u)_{2h-2-j},\qquad
[E,u_j]=(2h-2-j)u_{j+1},\qquad [u_j,T]=j u_{j-1}.
$$

All weight-two states are quasi-primary. Every $z_jz$ with $j\ge0$ vanishes, using skew symmetry at $j=0$ and $z_3z=(Z,z)\mathbf1=0$ at $j=3$. Likewise $Z_3z=(z,z)\mathbf1=\mathbf1$. Hence the $z$ modes commute amongst themselves, and likewise for $Z$.

## A weight-three calculation

Set

$$
v=z_0Z,\qquad k=Z_0z-\tfrac12Tw,\qquad R=\tfrac12Tw.
$$

Skew symmetry gives $v=R-k$, $\bar k=-k$. Also $Ev=2w$, so $Ek=0$. The mixed commutator is

$$
[Z_m,z_n]=k_{m+n}+\tfrac{m-n}2w_{m+n-1}+
\binom m3\delta_{m+n,2}I. \tag{1}
$$

In particular $k_2=[Z_1,z_1]$ is self-adjoint and purely imaginary, so $(w,k_2w)=0$. Moreover $k_2Z=wZ$ by $Z^2=0$. Thus

$$
Z_2v=2wZ,\qquad \|v\|^2=2N,\qquad
\|z_0w\|^2=(w,[Z_2,z_0]w)=A.
$$

Since $[z_1,z_0]=[Z_1,Z_0]=0$,

$$
z_1v=z_0w,\qquad Z_1v=Z_1(Tw-Z_0z)=T(wZ).
$$

Consequently

$$
(v,k_2v)=\|z_1v\|^2-\|Z_1v\|^2=A-4B.
$$

To compute this same quantity a second way put $F=(k,w_1k)$. The vectors $R$ and $k$ are respectively real and purely imaginary, so the two diagonal terms with $k_2$ vanish. Also

$$
(k,k_2R)=(k,k_1w)=(k,w_1k)=F .
$$

The first equality uses $[k_2,T]=2k_1$ and $k\perp TV_2$. The second uses skew symmetry modulo translations. It follows that $-2F=A-4B$. Since $w_0w=T(w^2)/2$ and $w_1Tw=3T(w^2)/2$, while the mixed terms cancel by reality and self-adjointness of $w_1$, we obtain

$$
(v,w_1v)=\tfrac32A+F=A+2B.
$$

Finally, $k_3^*=k_1$ and $(k_1w,Tw)=0$ since $Ek_1w=3k_2w$. Hence for real $r$,

$$
(w,(k_3+r w_2)v)=-F+r A . \tag{2}
$$

## A weight-five vector

Take

$$
X=z_{-2}w,\qquad Y=z_{-1}v,\qquad D=X-2Y .
$$

The required inner products are

$$
\begin{aligned}
\|X\|^2&=(w,(k_2+3w_1+4I)w)=4N+3A,\\
\|Y\|^2&=(v,(k_2+2w_1+I)v)=2N+3A,\\
(X,Y)&=(w,(k_3+5w_2/2)v)=3A-2B,\\
\|z_0v\|^2&=(v,(k_2+w_1)v)+\|Z_2v\|^2=2A+2B.
\end{aligned}
$$

All entries use (1), with (2) for the cross term. Here $Z_4w=Z_3v=0$ by grading and $Z_4v=0$ since $(Tz,v)=(z,2w)=0$. Therefore

$$
\|D\|^2=12N+3A+8B,\quad
ED=-6z_0v,\quad E^2D=-24 z_0w,\quad E^3D=-48wz,\quad E^4D=0 .
$$

Subtract the translations from $D$ using

$$
P D=D-\tfrac18 T ED+\tfrac1{112}T^2 E^2D-\tfrac1{2016}T^3E^3D .
$$

Indeed $EPD=0$ by $[E,T]=2L_0$, since the factors in commuting through $T^j$ at weight $5-j$ are $j(9-j)$ for $j=1,2,3$. Thus $PD$ is perpendicular to $D-PD$. We have

$$
\begin{aligned}
\|PD\|^2
&=(D,PD) \\
&=12N+3A+8B-9(A+B)+\tfrac{36}7 A-\tfrac87 B\\
&=\tfrac37(28N-2A-5B).
\end{aligned}
$$

## The defect and equality

Since $[w_2,w_0]=(w^2)_1$, we have $\|w_0z\|^2=(z,(w^2)_1z)=A$. Also $Ew_0z=2wz$ and $(z,wz)=N$. Hence

$$
A-B=\|w_0z-\tfrac12 T(wz)\|^2,\qquad
B-N^2=\|wz-Nz\|^2.
$$

In particular the exact identity is

$$
\boxed{\ N(4-N)=\tfrac13\|PD\|^2+
\tfrac27\|w_0z-\tfrac12 T(wz)\|^2+\|wz-Nz\|^2.\ }
$$

At $N=4$ we get $wz=4z$ and $w_0z=2Tz$, and the conjugate equations. The zero mode $w_0$ and translation $T$ are both derivations. They agree up to the factor two on $z,Z$, hence also on $w=z_1Z$. Therefore $T(w^2)/2=w_0w=2Tw$. Injectivity of translation on weight two gives $w^2=4w$. Conversely pair $w^2=4w$ with $\omega$ to get $2N=8$.

At equality $s=w/2$ has $s^2=2s$, norm one and $sa=2a$, $sb=2b$. Thus $(s+a\cos t+b\sin t)/2$ is a charge-one stress for every real $t$. For $e=(s+a)/2$ and $x=b$, we get $ex=x$, $e(x^2)=4e$ and the [coordinate test](CoordinateQuartic.md) has value $4-8/3=4/3$.

Under the full [charge 24 hypotheses](OneToTwentyFour.md#statement-and-a-test-using-only-multiplication), this is enough for a table of 24 coordinates. The [geometry of all equality cases](OptimalQuadrics.md) explains why the choice of a complex vector also selects one table. The [two-plane example](FirstCoordinate.md#a-first-check-on-the-square-zero-approach) gives every value from two to four, including four, in Moonshine itself.

[Overview](FirstCoordinateSearch.md) · [Arithmetic checks](square_zero.py) · [Licenses and reuse](../../LICENSING.md)
