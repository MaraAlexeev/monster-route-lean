# Two circles, the same count, and one failed product

[Research plan](TwoStates.md) · [Weight-three test](WeightThreeCount.md) · [Exact enumeration](check_pairs.py)

**Classical calculation in the known Moonshine theory · 12 December 2026.** AI-generated for independent review. These are control cases for an existence argument.

Choose two weight-two primary states $a,b$ satisfying

$$
a^2=b^2=2\omega,\qquad ab=0.
$$

Then $a\cos t+b\sin t$ gives a circle of equal energy divisions, as in the [plan](TwoStates.md). Write $C=[L_a,L_b]$ on full weight two. Although $ab=ba$, usually $a(bx)\ne b(ax)$. Their difference $Cx$ is skew-adjoint as a function of $x$. Consider the orthogonal operator $s=\exp(2\pi C)$.

Here are two calculations inside the same theory. Both signs have the desired trace 276. The second one fails to preserve even one explicitly specified product. Neither $C$ nor its continuous flow is assumed to act by automorphisms.

| Quantity | Oscillator pair | Mixed pair |
|---|---:|---:|
| Generic dimension of the family near a point of the circle | 144 | 122 |
| Dimension spanned by products of tangent vectors at a generic point | 155 | 132 |
| Can the tangents split into two nonzero groups with every cross product zero? | No | Yes |
| Kernel of $C$ | 98,424 | 98,358 |
| Real directions of angular speed $1/2$ | 98,304 | 98,304 |
| Real directions of speed 2 | 0 | 88 |
| Real directions of speed 4 | 156 | 134 |
| $\operatorname{tr}(-C^2)$ | 27,072 | 27,072 |
| $\operatorname{tr}(C^4)$ | 46,080 | 41,856 |
| Does $s$ preserve multiplication? | Yes | No |

A speed $\lambda$ means an eigenvalue $\lambda^2$ of $-C^2$. The second moment must agree for **any** such pair in our class. The alternating-pair Gram operator $R$ satisfies $R^2=282R$ by the [rank calculation](RankIdentity.md). On orthonormal inputs $x,y$, $(Cx,y)=-(R(a\wedge b),x\wedge y)$. Summing over ordered pairs gives

$$
\|C\|_{\mathrm{HS}}^2=564\big((a^2,b^2)-\|ab\|^2\big)=564\cdot48.
$$

## The three parts of weight two

Use the Leech lattice $\Lambda$, its real span $H$, and the usual inversion orbifold. With vacuum norm one, the three orthogonal spaces are

* oscillator quadratics $q(A)=\tfrac12\sum A_{ij}h_i(-1)h_j(-1)\mathbf1$ for symmetric matrices $A$ on $H$ in an orthonormal basis,
* one unit vector $X_\gamma$ for each opposite pair of shortest lattice vectors, of squared length four,
* the twisted space $H\otimes T$ of dimension $24\cdot4096$.

Here $q(I)=\omega$. Multiplication by $q(A)$ acts respectively by

$$
X\longmapsto AX+XA,\qquad
 X_\gamma\longmapsto \tfrac12(\gamma,A\gamma)X_\gamma,\qquad
 (\tfrac12 A+\tfrac1{16}\operatorname{tr}(A) I)\otimes I_T .
$$

For the first two rules see [Shimakura, Lemma 1.5](https://arxiv.org/pdf/1202.6107#page=4). For the third, each coordinate contributes ground energy $1/16$ and one half-oscillator adds $1/2$ on its own coordinate. Diagonalize $A$ and use the [twisted oscillator construction](https://arxiv.org/pdf/1705.09022#page=4). This convention assigns a rank-one projector the full one-boson conformal vector.

## The successful pair and the 144 directions

Split $H$ into twelve orthogonal two-planes and repeat the same two matrices on each,

$$
A=\begin{pmatrix}0&1\\1&0\end{pmatrix},
 \qquad B=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$

Set $a=q(A)$ and $b=q(B)$. They satisfy the circle conditions since $A^2=B^2=I$ and $AB+BA=0$. Write $D=[A,B]$. On the three spaces $C$ acts by

$$
X\longmapsto DX-XD,\qquad 0,\qquad \tfrac14D\otimes I_T .
$$

On $H$ the frequencies of $D$ are all 2. On the symmetric square there are $2\binom{13}{2}=156$ real directions of speed 4 and 144 stationary ones. On the twisted space every direction has speed $1/2$. After time $2\pi$ the first two spaces therefore have positive sign and the third negative sign. This is precisely the grading involution of the orbifold.

**Recovering the split without exponentiating.** Each traceless symmetric involution $A$ is determined by its positive twelve-plane. Those planes form a Grassmannian of dimension $12\cdot12=144$. At a generic choice, $(\gamma,A\gamma)\ne0$ for every shortest vector. Each forbidden equality defines a proper analytic subset, and there are only finitely many. The twisted operator is invertible. On oscillator quadratics the kernel is precisely the off-diagonal $12$ by $12$ block and its transpose. Hence the linearized tangent dimension is 144. The Grassmannian supplies that many actual variations, proving local smoothness by the implicit function theorem.

For any tangent $b=q(B')$ with invertible off-diagonal block, $[A,B']$ is invertible. The kernel of $[L_a,L_b]$ then has no twisted component and contains every momentum line. The squares $X_\gamma^2$ are proportional to $q(\gamma\gamma^t)$. They span all oscillator quadratics because the shortest vectors form a spherical 4-design. Indeed a quadratic vanishing on them has mean square zero on the sphere. Thus closing the kernel under multiplication recovers **exactly** the 98,580-dimensional fixed space. This works for generic tangent vectors with no common period requirement.

## The mixed pair

Fix orthogonal shortest vectors $\alpha,\beta$, and use $u=\alpha/2$, $v=\beta/2$ as the first two coordinates. Keep the same $a$. On this two-plane replace the contribution to $b$ by

$$
b_0=(X_\alpha+X_\beta)/\sqrt 2 .
$$

On its orthogonal complement use the eleven old blocks, in a generic orthonormal basis when discussing tangent dimensions. Mixed products between the two parts of the chosen states vanish. Since $X_\alpha^2=4q(uu^t)$, $X_\beta^2=4q(vv^t)$, $X_\alpha X_\beta=0$ and the off-diagonal oscillator kills both lines, the circle conditions still hold.

### A small witness to failure

Use coordinates divided by $\sqrt8$. Choose the first two vectors to have entries 4 in positions $1,2$ and $3,4$ respectively, zero elsewhere. Take a Golay octad containing $1,2,3,5$ and missing 4. Give $\gamma$ entries 2 on that octad. Let $\rho$ have entries 4 at $1,5$, and put $\delta=\gamma-\rho$. These are all shortest vectors. Write $(k,l)=((x,\alpha),(x,\beta))$ for their labels.

| Vector | Labels | Sign under $\exp(2\pi C)$ |
|---|---|---|
| $\rho$ | $(2,0)$ | $+$ |
| $\delta$ | $(0,1)$ | $+$ |
| $\gamma$ | $(2,1)$ | $-$ |

Indeed away from the two distinguished lines, the first plane of $a$ acts on a momentum line by $kl/4$. The $X_\alpha$ term of $b_0$ couples the lines for $x$ and $x-\alpha$ when $k=2$, with matrix entry of absolute value $1/2$, by the lattice product. The $X_\beta$ term works in the other coordinate. Complementary quadratic operators have identical eigenvalues on momentum lines connected in this way. On the $\gamma,\gamma-\alpha$ pair the two $a$ eigenvalues differ by one, giving speed $1/2$. For $\rho$ the difference is zero, and $\delta$ has no such coupling.

But $(\rho,\delta)=-2$, so $X_\rho X_\delta$ is a nonzero multiple of $X_\gamma$. The product of two fixed vectors is reversed. This already proves failure, independently of any count on the twisted space.

### Why the total reversed count is identical

The [enumeration](check_pairs.py) uses the usual [extended binary Golay code construction of the Leech lattice](https://arxiv.org/pdf/2002.10921). The counts can also be obtained by spherical moments from the [11-design property](https://www.math.rwth-aachen.de/~Gabriele.Nebe/papers/venklat.pdf#page=15).

* **Momentum lines.** There are 4,096 vectors with $(|k|,|l|)=(2,1)$ and another 4,096 with $(1,2)$. This gives 4,096 **lines** of speed $1/2$. The 176 vectors of type $(2,2)$ give 88 lines. They group into squares under the two label flips. The flips commute since $(\alpha,\beta)=0$, so signs of basis vectors can be chosen consistently on each square. Up to a scalar diagonal shift $L_a$ alternates between $1$ and $-1$. The sum of the two half-strength flips anticommutes with this diagonal and has eigenvalues $1,0,0,-1$. The commutator therefore gives 44 directions of speed 2 and 44 of speed zero. Other ordinary momentum lines away from $\alpha,\beta$ are stationary.
* **Quadratics and the two special lines.** The symmetric square on the complementary 22-space gives $2\binom{12}{2}=132$ directions of speed 4. The 44 mixed quadratics have speed 2 from the complementary rotation, since $L_{b_0}$ vanishes there. In the five-dimensional block of the first plane's quadratics and $X_\alpha,X_\beta$, the commutator rotates the plane spanned by $u(-1)v(-1)\mathbf1$ and $b_0$ at speed 4 and vanishes on the other three directions, by the displayed products.
* **Twisted space.** Multiplication by $X_\alpha$ there is $(\sqrt2/16)(I-2\alpha\alpha^t)\otimes G_\alpha$, allowing an overall sign in $G_\alpha$. In [Abe, Dong and Li, (4.8)](https://arxiv.org/pdf/math/0310425#page=21) the leading scalar is $2^{-4}$. The two half-mode terms give $-2\alpha\alpha^t$, and the normalized even combination gives $\sqrt2$. See also the [group factor](https://arxiv.org/pdf/1903.04665#page=14) and [Seysen, §§5 and 10](https://arxiv.org/pdf/2002.10921#page=33). The commuting involutions $G_\alpha,G_\beta$ have all four joint characters equally often. Their labels are independent modulo $2\Lambda$, since none of $\alpha,\beta,\alpha+\beta$ can be in $2\Lambda$ by the minimum norm. Conjugation in the extraspecial group realizes both sign flips. On a joint character $(p,q)$ the first-plane contribution of $L_{b_0}$ is diagonal with entries $(-7p+q)/16$ and $(p-7q)/16$. The off-diagonal entry of $L_a$ there is $1/2$. This gives speed $1/2$ for opposite signs and zero for equal signs. On the complementary 22 coordinates $L_{b_0}$ acts by a scalar in each character, leaving the usual speed $1/2$. Thus $22\cdot4096+2\cdot2048$ twisted directions change sign.

The 4,096 reversed momentum lines exactly replace the 4,096 twisted directions that ceased to reverse. The count alone cannot reveal this exchange.

## Why the generic dimensions differ

At the mixed point $b$, the anticommuting block for the complementary 22-dimensional quadratic gives $11^2=121$ kernel directions. In the distinguished five-dimensional block, $L_{b_0}$ interchanges two oscillator diagonals with the respective momentum lines up to nonzero scalars, leaving just the off-diagonal oscillator in the kernel. On mixed quadratics the complementary involution is invertible. On twisted states the displayed first-plane entries are nonzero, while the complementary eigenvalues have form $\pm1/2+(p+q)/16$, also nonzero.

Each remaining momentum orbit has a nonzero component in the complementary 22-space, common to all its vertices after orienting the representatives. The complementary quadratic adds the same scalar on that orbit. Varying its positive eleven-plane varies the scalar through an interval, so generically it avoids the finitely many values making any block singular. This leaves $121+1=122$ kernel directions. The independent complementary Grassmannian and the first-plane circle give all 122 actual variations. At any point of the circle the derivative is in the kernel and these variations remain available. A nonzero minor at $b$ shows the same dimension generically along the circle.

At the special point $a$ the off-diagonal oscillator directions already give 144, and $X_\alpha,X_\beta$ supply two more. A lower bound at a single singular point would be misleading. The calculation does not show that a 144-dimensional smooth family always exists or that every such family yields a sign.

## How multiplication distinguishes the variations

At a smooth point where every linearized direction is realized, let $T$ be the tangent space. Ask whether $T=U\oplus V$ with both summands nonzero and $uv=0$ for every $u\in U,v\in V$. Such summands are automatically orthogonal since $(uv,\omega)=2(u,v)$. This test uses the original product, including its component along the stress tensor.

**The mixed example splits.** Generically the one-dimensional variation on the distinguished plane multiplies to zero with every one of the 121 variations on the complement. Its square is twice the stress tensor of the plane. The remaining products span $2\binom{12}{2}-1=131$ dimensions by the block calculation below, for a total of 132.

**The oscillator example cannot split.** In a basis diagonalizing the chosen involution, identify a tangent with its off-diagonal block $R$ of size $n$ by $n$, where $n=12$. Products of tangents with blocks $R,S$ have diagonal blocks

$$
RS^t+SR^t,\qquad R^tS+S^tR.
$$

The two traces agree. Matrix units with one index in common give all off-diagonal entries of each block separately. Squares of individual matrix units give pairs of diagonal entries, one in each block. Their differences and any one such pair span all diagonal lists of equal sum. The span has dimension $n(n+1)-1=155$. The same calculation with $n=11$ gives the number above.

If a splitting existed, the orthogonal projection onto $U$ would commute with every compression of $L_x$ to $T$, since $(xu,v)=(x,uv)=0$. Taking $x$ to be block-diagonal quadratics gives left and right multiplication by arbitrary symmetric matrices on $R$. Symmetric matrices generate all matrices under composition, since $E_{ii}(E_{ij}+E_{ji})=E_{ij}$ for $i\ne j$. A map commuting with both actions is scalar. Indeed its value at the identity commutes with every matrix and determines the whole map. A scalar projection gives only the trivial splittings.

This distinction can be tested without first identifying a lattice. Solve linear equations for the self-adjoint operators on $T$ commuting with all compressed multiplications. A nonscalar solution supplies the two summands by taking one eigenspace and its orthogonal complement. Invariance of the inner product gives zero cross products against every $x$. The test separates these examples. Whether it suffices under further hypotheses is open.
