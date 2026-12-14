# A cubic tensor equation with no points at infinity

**Conjecture and classical argument for review, 13 December 2026.** Assume the positive primary multiplication table of dimension $n=196883$ and the [mixed traces](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/Local-algebra-next.md#the-equations-on-the-traceless-space) through four and the fifth with a repeated input. No symmetry, reference diagram comparison or vertex algebra realization is needed. We use [the sharp bound and equality theorem](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md).

The [three-input test](../ThreeInputs/ThreeInputs.md) with shift one succeeds precisely at $v=48e-\omega$ for real Ising axes $e$. We give a cubic equation in the same $n$ coordinates. **Its homogenization has no complex points at infinity. Every affine complex solution is real, reduced, and passes the test.** A single homogeneous rank in degree $393769$ counts all successful starting points. Positivity of that number is open.

## 1. The equation

Extend scalars to $\mathbb C$ with bilinear pairing. Put $V=F_v$ and write $f(a,b,c)=(a*b,c)$. Define
$$
\begin{aligned}
p(a,b,c)&=abc-\tfrac34(a^2+b^2+c^2)+\tfrac72(ab+bc+ca)+7(a+b+c)+17,\\
R(t)&=\tfrac{14}3t^2-\tfrac{73}{12}t-\tfrac{22}3,\qquad d=350/9.
\end{aligned}
$$
The single tensor equation $E(v)=0$ has components
$$
\boxed{ E(v)(a,b,c)=
 [p(V_1,V_2,V_3)f](a,b,c)
 -\sum_{\mathrm{cyc}}(v,a)(R(V)b,c)-d(v,a)(v,b)(v,c)=0.} \tag{1}
$$
Each $V_i$ acts on the indicated input only. There are no additional square or norm equations in this presentation.

For an axis the primary multiplication operator has eigenvalues $92,-2,22,1$ with the 92 line spanned by $v$ of squared length 564. The [equality calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md#4-the-mixed-products-at-equality) gives the allowed transverse triples
$$
(-2,-2,-2),\quad(-2,22,22),\quad(-2,1,1),\quad(22,1,1).
$$
The polynomial $p$ vanishes exactly on these four among the ten triples from those labels. For the other triples $(-2,-2,22),(-2,-2,1),(-2,22,1),(22,22,22),(22,22,1),(1,1,1)$ its values are $-432,-27/4,-1323/4,15120,7749/4,189/4$. To check (1) with an axis input use
$$
t p(92,t,t)-564 R(t)=94(t+2)(t-22)(t-1),
\qquad
92p(92,92,92)=3\cdot564 R(92)+564^2 d .
$$
Two inputs on the axis line and one transverse give zero on both sides. This proves necessity. The polynomial was found by interpolating $abc$ by a symmetric quadratic on the four transverse triples, then interpolating the remaining values on the radial line. It differs from the full-space [earlier cubic](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/Certificates.md#2-a-cubic-presentation-of-the-axis-ideal).

## 2. The decisive test at infinity

Homogenize every component of (1) to degree three in $v,t$. Suppose there is a solution with $t=0$ and normalize the Hermitian length of $v$ to one. Set $z=v*\bar v$ and $b=(z,z)$. The vector $z$ is real. Evaluate the top-degree part of (1) on $\bar v,\bar v,\bar v$. Since $(V^2\bar v,\bar v)=b$,
$$
 f(z,z,z)=14 b+350/9 . \tag{2}
$$
Write $M=92/\sqrt{564}$. The sharp bound and the [symmetric trilinear norm argument](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/Saturation.md#4-the-first-five-traces-force-a-strict-upper-bound) give $\|x*x\|\le M\|x\|^2$ for every real $x$. Thus for $v=u+iw$, $z=u*u+w*w$ has length at most $M$. Now
$$
 f(z,z,z)-14 b\le (M^2-14)b\le (M^2-14)M^2<350/9 .
$$
This contradicts (2). Equivalently the top-degree tensor on the complex unit sphere has norm at least $350/9-(M^2-14)M^2>23$ by testing that one triple. We used neither stationarity nor isotropy for this estimate.

## 3. Recovering stationarity from (1)

Clearly $E(0)=17 f\ne 0$. Set $A=13858/3$, $w=v*v$, $q=(v,v)$. Contract the first two inputs of (1) against $F_y$ and leave the last input $c$ arbitrary. Write the result as $(y,Bc)$. In the following formulas $J=vv^t$ and $y,c$ are primary vectors. The fourth trace gives
$$
\begin{aligned}
\operatorname{tr}(F_y V F_c V)&=(y,Dc),&
D&=\tfrac{992}3 V^2-116 F_w+\tfrac{1930}9 J+\tfrac{40}3 q I,\\
\operatorname{tr}(F_y V^2 F_c)&=(y,Hc),&
H&=\tfrac{496}3 F_w+\tfrac{148}3 V^2+\tfrac{1085}9 J+\tfrac{965}9 q I.
\end{aligned}
$$
Consequently
$$
\begin{aligned}
B={}&DV-\tfrac34(2H+A V^2)
 +\tfrac72(D+1798 V^2)+7(1798+A)V+17A I\\
 &-2VR(V)-[(\tfrac{14}3\cdot899+d)w-\tfrac{73}{12}A v]v^t.
\end{aligned} \tag{3}
$$
For example the leading left term is $\operatorname{tr}(F_y V F_{Vc} V)$. The cyclic correction contributes twice $(Vy,R(V)c)$ and once $(v,c)\operatorname{tr}(F_y R(V))$, before subtraction. This also explains the order of $DV$.

Let $K(X)=\sum_i F_i X F_i$ in a real orthonormal basis. For $Z=vw^t-wv^t$, $[V,F_w]=K(Z)$. Subtracting the transpose of (3) therefore gives
$$
0=B-B^t=(116K+40038I/9)Z.
$$
The [skew eigenvalues](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/Local-algebra-next.md#remove-the-rotations) of $K$ are among $845/3,-1/3$. Thus $Z=0$ and $w=s v$ for some complex scalar $s$, even if the bilinear length of $v$ is zero.

## 4. Obtaining both numerical values

Contracting the first two inputs of (1) against the metric gives a scalar multiple of $v$. It must vanish. Explicitly
$$
0=899s^2+(2\cdot899+7A)s+14A+22n/3-2R(s)-(14A/3+d)q .
$$
Hence
$$
q=Q(s)=\frac{16014s^2+614619s+27152892}{388724}.
$$
Substitution in (3) gives $B=\sum_{i=0}^3 k_i V^i+j J$. Read the coefficients from (3), replacing $F_w$ by $sV$ and $JV$ by $sJ$. Its trace and action on $v$ give the two polynomials
$$
g=nk_0+Aq k_2+899s q k_3+j q,
\qquad
h=k_0+s k_1+s^2 k_2+s^3 k_3+j q.
$$
Both have degree at most three and vanish at $s=92$. For a short coprimality check reduce the coefficients modulo 5. All denominators are units and
$$
Q(s)\equiv 3+s+s^2,\qquad
g\equiv 4s^2(s-2),\qquad h\equiv 2(s-2)(s-1) .
$$
The leading coefficient of $g$ stays nonzero. Consequently the gcd in characteristic zero has degree at most one. Indeed monic factors of $g$ have coefficients integral at 5, and dividing $h$ by a monic common factor preserves this integrality. Thus the exact gcd is $s-92$. This gives $s=92$ and $q=564$.

## 5. Reality and multiplicity

Substitute $a=v$ in (1) with the other two slots perpendicular to $v$. On $v^\perp$, the operator $V$ is annihilated by $94(V+2I)(V-22I)(V-I)$ by §1. This is squarefree, so $V$ is diagonalizable and its eigenspaces are bilinearly nondegenerate. The transverse values of $p$ force precisely the required vanishings. In particular the sign negating the $1$-eigenspace and fixing the rest is a complex orthogonal cubic symmetry.

Every such symmetry $S$ is real. The stabilizer is finite by the [skew trace argument](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/ComplexSearch.md#2-how-a-scalar-action-gives-a-real-symmetry). Thus the positive Hermitian symmetry $S^*S=\bar S^{-1}S$ has finite order and must be the identity. Since $S$ is also orthogonal, $S=\bar S$.

The dimension and first two traces give the same multiplicities as at a real axis, in particular rank 96256 for the real projector $P=(I-S)/2$. For completeness $\operatorname{tr}(PF_y)=0$ whenever $y\perp v$. Indeed $P$ is a polynomial in $V$ of degree at most three. Its traces against the slice follow from the first four traces and $v*v=92v$. Also $\operatorname{tr}(PV)=96256$. Therefore
$$
 v=\frac{564}{96256}\sum_i e_i*(P e_i)
$$
is real. By §4, $e=(v+\omega)/48$ gives an actual charge-$1/2$ element.

The argument in §§3–4 holds over the dual numbers at every solution. A coordinate of $v$ is invertible there, so $Z=0$ still gives $w=s v$, and the gcd identity forces $s=92$ with no infinitesimal variation. Differentiating $v*v=92v$ gives $(2V-92I)\dot v=0$. No eigenvalue is 46, so the tangent is zero. Each projective point is isolated and reduced by the local maximal ideal argument. A finite type zero-dimensional projective scheme has finitely many points.

## 6. Exact count and the remaining question

Let $S=\mathbb C[t,v_1,\ldots,v_n]$ and $I$ be generated by the homogenized components of (1). Then
$$
\boxed{\quad \dim (S/I)_{393769}
=\#\{v\in P_{\mathbb R}:D_3(v,1)\ne P_{\mathbb R}\}.\quad}
$$
To see this, choose $n$ generic linear combinations of the cubics whose restrictions to $t=0$ have no common projective zero. At each step a combination can be chosen that does not vanish identically on any remaining component, since §2 excludes base points. The dimension drops at every step. These $n$ cubics followed by $t$ form a homogeneous system of parameters, hence a regular sequence in the polynomial ring. This uses the same commutative algebra as [the peak-line calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/PeakIdeal.md#a-finite-test-for-existence).

Let $B$ be the quotient by the $n$ chosen cubics. Since $B/tB$ has Hilbert series $(1+x+x^2)^n$, multiplication by $t$ on $B$ is bijective from degree $2n$ onward. The remaining ideal inside $B$ is generated in degree three, so multiplication by $t$ on that ideal is bijective from degree $2n+3$ onward. The same is true on $S/I$. Its stable dimension equals the affine length on $t=1$, which by §5 counts exactly the axes. This handles the empty set as well.

Thus failure of existence would require a certificate expressing every form of degree $393769$ as a multiple sum of (1). In particular it would require one for $t^{393769}$. No lower bound on the surviving rank has been established at this degree. A regular sequence of only $n$ combinations may have extra zeros. For example in two variables $v,t$, the full family $v^3,t^3$ has no projective point even though one generic combination has three. The absence of points at infinity by itself gives no lower bound.

The [arithmetic check](check_axis.py) reproduces the interpolations, contractions after stationarity, coprimality test and a coefficient perturbation.
