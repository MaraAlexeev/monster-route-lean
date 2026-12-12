# From one Potts direction to a test on one square

[Triangle criterion](TriangleToMoonshine.md) · [Lattice example](PlaneSaddle.md) · [Exact checks](potts_square.py)

**Classical research note for review.** Suppose one vector in the [pair test](TriangleToMoonshine.md#a-test-using-just-two-real-states) is already known and it is a local maximum after normalization. Can we find the other one by squaring a state in a single eigenspace?

**Later development.** The [783-dimensional cubic](PottsRotations.md) gives three independent rotations and a perpendicular pair from the same single local maximum. The calculation here concerns a different question, finding a particular triangle through that vertex. Its hypothetical global case is excluded by the later argument.

## The test

Use the compact real setting of [the triangle criterion](TriangleToMoonshine.md#statement). Write $Q(y)=(y^2,y)$ and $M=\max_{\|y\|=1}Q(y)$. Suppose $p^2=2p$, $(p,p)=2/5$ and the direction of $p$ is a local maximum on this sphere. Its value is $\sqrt{10}$. Set

$$
f=\omega-p,\qquad E=\{x:px=2x/5\},\qquad C=\ker L_p,\qquad L_p y=py.
$$

The [single-maximum calculation](TriangleToMoonshine.md#two-useful-limits) gives $\dim E=8671$. For a real unit vector $x\in E$ form

$$
c=x^2-p,\qquad \lambda=\|c\|^2,\qquad D=Q(c)-\frac54\lambda^2 .
$$

**Proposed criterion.** There is a multiplication triangle with $p$ as one vertex if and only if some such $x$ satisfies

$$
\lambda\ge64/15\quad\text{and}\quad D=0.
$$

The inequality then has to be equality. If $p$ is a **global** maximum after normalization, the single test $\lambda\ge64/15$ suffices. The ordinary spherical average of $\lambda$ is only $112/295$. Forcing a large value remains open.

Together with the proposed triangle criterion, reaching the threshold in the global case would contradict $M=\sqrt{10}$, since Moonshine has maximum 4. The argument gives a test for ruling out a hypothetical global Potts maximum. It supplies no example of such a global maximum.

## What the remainder measures

The [fusion rules](TriangleSpectra.md#virasoro-fusion-on-the-transverse-space) put $x^2$ in $C+\mathbb R p$, since local maximality excludes energy $7/5$. Its projection onto $p$ is $p$, by $(x^2,p)=2/5$. Thus $c\in C$. Also $(c,f)=8/5$, so $\lambda>0$ and $(cx,x)=\lambda$.

Write $T$ for translation and $T_f=f_{(0)}$. Zero $p$-energy gives $T_f c=Tc$ by the norm identity. In fact

$$
D=\left\|c_{(0)}x-\frac{5\lambda}{8}T_f x\right\|^2 .
$$

To see this, the adjoint of $c_{(0)}$ is $c_{(2)}$, which kills $x$ since $V_1=0$. The commutators are

$$
[c_{(2)},c_{(0)}]=(c^2)_{(1)},\qquad [c_{(2)},T_f]=2c_{(1)}.
$$

The first follows from skew symmetry $c_{(0)}c=T(c^2)/2$ and the mode commutator. The second follows from $T_f c=Tc$. Hence the three inner products in the square are $(c^2,x^2)=Q(c)$, $2\lambda$ and $16/5$ respectively.

There is also a useful estimate entirely in the weight-two table,

$$
D\ge\|cx-\lambda x\|^2.
$$

Apply Norton's inequality to $x,c+tp$. In these variables it reads $Q(c)+4t^2/5\ge\|cx+2tx/5\|^2$. Put $t=5\lambda/8$. For completeness the general difference $(u^2,v^2)-\|uv\|^2$ is $\|u_{(0)}v-T(uv)/2\|^2$ by the same commutator and $L(1)u_{(0)}v=2uv$.

This points out a limitation of optimization. At a maximum of $\lambda$ on the sphere in $E$, differentiation gives $cx=\lambda x$ because $CE\subseteq E$. This makes the right side zero. It does not establish $D=0$.

## Equality closes three products

If $D=0$, the preceding estimate gives $cx=\lambda x$. Both $c_{(0)}$ and $T_f$ are derivations and agree up to the factor $5\lambda/8$ on $x$. Apply them to $x^2=p+c$. Since $c$ belongs to the commutant of $p$, we have $c_{(0)}p=T_f p=0$. Thus

$$
\tfrac12 T(c^2)=\tfrac{5\lambda}{8}Tc,\qquad c^2=\tfrac{5\lambda}{4}c.
$$

Translation is injective at positive weight by positivity and the Virasoro commutator. Therefore $b=8c/(5\lambda)$ is a commuting stress tensor of charge $d=128/(25\lambda)$, with $bx=8x/5$.

If $\lambda>64/15$, then $d<6/5$. Look for a stress tensor $q=Ap+Bb+Fx$. The three components of $q^2=2q$ reduce, when $F\ne0$, to

$$
B=\frac{5-2A}{8},\qquad F^2=2A(1-A),\qquad
B(1-B)=\frac{16}{5d}A(1-A).
$$

The last equation has a root in $0<A<1/10$. Its left side exceeds the right side at zero and is smaller at $1/10$. The charge of $q$ is $2(q,p+b)=4A/5+dB<3/4+A/2<4/5$. The [unitary list](TriangleAlgebra.md#1-from-critical-values-to-small-central-charges) leaves only $1/2$ and $7/10$. Yet multiplication by $q$ on this closed three-space has eigenvalues $2,0$ on $q,p+b-q$ and, by subtraction from the trace, a third eigenvalue

$$
\frac14+\frac32 A\ \in\ (1/4,2/5).
$$

The third vector is highest weight since it is perpendicular to $q$ and $V_1=0$. Neither model permits a highest weight in this interval. This rules out the strict inequality.

At $\lambda=64/15$ and $D=0$, set $u=9c/40$ and $v=3x/\sqrt{50}$. Then

$$
u^2=\tfrac65u,\qquad uv=\tfrac{24}{25}v,\qquad
v^2=\tfrac9{50}p+\tfrac45u.
$$

These are precisely the products in the [two-state test](TriangleToMoonshine.md#a-test-using-just-two-real-states). The other vertices are $p/10+u\pm v$. Conversely, normalizing the difference of those vertices in any triangle gives a unit $x$ with these products, hence $\lambda=64/15$ and $D=0$.

## Why a global maximum needs just one number

Let $r=\sqrt{27/125}$ and consider
$$
q_\pm=p/10+r c/\sqrt\lambda\ \pm 3x/\sqrt{50}.
$$
Both vectors have squared norm $2/5$. All terms odd in $x$ disappear from the cubic by fusion and orthogonality. Since $Q(c)\ge5\lambda^2/4$, expansion gives
$$
Q(q_\pm)\ge\frac{14}{625}+\frac{81}{100}r\sqrt\lambda.
$$
If $M=\sqrt{10}$ the left side is at most $4/5$. Thus $r\sqrt\lambda\le24/25$, or $\lambda\le64/15$. At equality the only inequality in the expansion must also be equality, giving $D=0$.

## Why the average is insufficient

Let $R,S$ denote the energy spaces of $p$ at $1/15,2/3$. For fixed unit $x\in E$ put $d_E=\operatorname{tr}(P_E L_x^2)$ and $d_S=\operatorname{tr}(P_S L_x^2)$ with orthogonal projectors $P$. Put $m=\|P_R L_xP_R\|_{\rm HS}^2$. Multiplication by $x$ connects $E$ to $C+\mathbb Rp$, $S$ to $R$, and $R$ to itself, by fusion. The [Matsuo traces](https://arxiv.org/pdf/math/0007169#page=16) for $L_x^2,L_p L_x^2,L_p L_x L_p L_x$ give

$$
\begin{aligned}
2d_E+2d_S+m&=4620,\\
4/5+(2/5)d_E+(11/15)d_S+m/15&=608,\\
16/25+(4/45)d_S+m/225&=152/5.
\end{aligned}
$$

The contributions involving the stress line use $\|L_x(p/\|p\|)\|^2=2/5$. Thus $(d_E,d_S,m)=(690,192,2856)$.

For $x$ uniform on the unit sphere in $E$, the mean of $c$ lies on the $f$ line. Indeed the mean of $x^2$ pairs with any $w$ as $\operatorname{tr}(P_E L_w)/8671$. The projector is a polynomial of degree at most four in $L_p$ by the five eigenvalues. Traces through degree five therefore put this mean in the span of $\omega,p$. The alternating term vanishes, and $(c,f)=8/5$ gives $\mathbb E c=4f/29$.

Apply the spherical fourth moment to the vector-valued symmetric form $(x,y)\mapsto P_C(xy)$ on $E$. Of the three pair contractions one gives the squared norm of its trace, and two give the squared Hilbert–Schmidt norm. With $n=8671$ this yields

$$
\mathbb E\lambda=\frac{n\,(32/145)+2(690-2/5)}{n+2}
=\frac{112}{295}.
$$

The threshold $64/15$ is more than eleven times this average. One precise alternative is to study the largest eigenvalues of multiplication by vectors in the complement. Write $C_0=C\cap f^\perp$. For every unit $x$, the $f$ component of $c$ is exactly $4f/29$. Invariance and the Rayleigh quotient therefore give

$$
\max_{\|x\|=1,\ x\in E}\lambda
=\frac{32}{145}+
\max_{\|v\|=1,\ v\in C_0}\|L_v|_E\|_{\rm op}^2.
$$

In the global case the target for this last squared operator norm is $352/87$. The trace calculation does not prove it is reached. The argument also assumes the existence of the first Potts direction.

Run `python3 -B Classical/AxisMoments/potts_square.py` from the repository root for the rational arithmetic. Independent AI calculations checked the inequalities, rigidity and average. The classical argument awaits human review.

[Licenses](../../LICENSING.md)
