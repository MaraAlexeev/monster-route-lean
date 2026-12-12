# Eight flat directions force twenty-three

[Mode calculation](FlatModes.md) · [How the axes arise](MatrixAxes.md) · [The Leech example](LeechBoundary.md) · [Rational checks](flat_directions.py)

**Proposed classical theorem for review · 12 December 2026.** AI-generated research. We have not proved that the required maximum exists.

At a local maximum a function can have zero second derivative and still decrease at fourth order. For the cubic that describes multiplication in Moonshine, can one move along the directions of zero curvature and stay at the maximum?

The answer depends on how many such directions there are. **Eight linearly independent flat directions suffice to force a 23-dimensional family of maxima and two perpendicular Ising vectors.** Here is where the numbers come from. One unit of the total central charge of 24 is already in use. Unless a special state occurs at weight four, each of the independent directions in a suitable basis requires another three units. Eight would require 24 when only 23 remain. Once the special state exists, three trace equations force all 23 directions. A separate example shows why a few vanishing second derivatives can be misleading.

## Statement

Let $V$ be a strongly rational holomorphic vertex operator algebra of CFT type and central charge 24, with $V_1=0$ and a compact real form with positive invariant form. Give the vacuum norm one. On the real weight-two space $B$ write $xy=x_{(1)}y$ and $Q(x)=(x^2,x)$.

Suppose $u$ is a local maximum of $Q$ on the unit sphere with value $2\sqrt2$. Write $e=u/\sqrt2$. Then $e^2=2e$ and $2(e,e)=1$. We call $e$ a charge-one stress. Let

$$
 E=\{x\in B:ex=x\},\qquad d=\dim E.
$$

This is the kernel of the spherical Hessian, by the [second variation](MixedMaximum.md#a-degree-seven-test). The other transverse energies are less than one. We obtain the following alternatives.

* **At most seven flat directions.** The maximum is isolated locally. If there are flat directions, even after adjusting the other coordinates optimally the cubic decreases to fourth order along them.
* **Exactly 23 flat directions.** All are tangents to actual circles of stresses. Locally the maxima form an open piece of real projective 23-space. Their span has the multiplication of real symmetric matrices of order 24. The [matrix argument](MatrixAxes.md) produces two perpendicular Ising vectors. By [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10), $V$ is Moonshine. Its [full automorphism group is the Monster](https://arxiv.org/pdf/2508.01037#page=25). The [lattice construction](TriangleToMoonshine.md#where-three-independent-symmetries-come-from) then supplies three independent commuting elements of order three.

There is also a test using just **one** flat direction. For a unit $x\in E$, the proof gives $\|x^2\|^2=8/3$ throughout the first case and $\|x^2\|^2=4$ throughout the second. Thus even a single value greater than $8/3$ suffices.

This dichotomy leaves open whether the first case occurs in the holomorphic class. In particular, a **global** maximum of value $2\sqrt2$ could have at most seven flat directions. In the second case the Ising directions give value 4.

The [earlier single-stress proposal](../Notes/One.md) pursues a stronger conclusion using extensions and auxiliary theories. Here we derive geometry at the specified maximum from low-degree products, positivity and traces. We need neither the extension argument nor a classification of charge-one subalgebras. The existence of the required maximum is the main obstacle.

## How many independent directions fit?

Write $f=\omega-e$ for the complementary stress. For $x\in E$ put

$$
 c_x=x^2-2\|x\|^2e .
$$

The [mode calculation](FlatModes.md#squares-in-different-directions) gives $ec_x=0$. For unit $x$, $(c_x,f)=1$ since $\omega x=2x$. It also gives an orthonormal basis $x_i$ of $E$ in which the $c_{x_i}$ are pairwise perpendicular.

There are two bounds on their lengths. First, the [fourth variation](#when-a-tangent-gives-a-circle) gives $\|c_x\|^2\le2$ for every unit tangent. Second, let $P$ be the subspace of weight-four primary states for $e$ with zero complementary energy. If $P=0$, the [mixed identity](FlatModes.md#squares-in-different-directions) gives $\|c_x\|^2=2/3$ for every unit tangent.

Project $f$ onto the lines of these perpendicular vectors. By Bessel's inequality,

$$
 \frac{23}{2}=\|f\|^2\ \ge\ \sum_i \frac{1}{\|c_{x_i}\|^2}
 \ \ge\ \frac d2.
$$

Thus $d\le23$. When $P=0$ the sum is $3d/2$, giving $d\le7$. This is the source of the threshold. Eight flat directions require a weight-four primary.

## What a single primary changes

Suppose $P\ne0$. The [weight-four calculation](FlatModes.md#one-primary-and-three-traces) proves that $P$ is one-dimensional. Choose its generator $J$ with squared norm 54 and the sign fixed there. Its grade-preserving operator $o(J)$ has eigenvalue $4h^2-h$ at energy $h$ on $e^\perp$ except for three possibilities. The counts below follow from three vanishing traces.

| Energy $h$ | Exceptional value of $o(J)$ | Multiplicity of that pair |
|---|---:|---:|
| $1$ | $-6$ | 23 |
| $1/16$ | $3/128$ | 94,208 |
| $9/16$ | $-45/128$ | 4,096 |

In particular $d\ge23$, so $d=23$ and $o(J)=-6I$ on all of $E$. The projection $m(x,y)$ of $x_{(-1)}y$ onto $P$ satisfies $(J,m(x,y))=(y,o(J)x)$. Thus $m(x,y)=-(x,y)J/9$. The mixed identity now reads

$$
 (c_x,c_y)=2(x,y)^2\qquad(x,y\in E).
$$

Every unit tangent gives equality in the fourth variation. This step matters. Equality for the members of a basis alone would leave the mixed products undetermined.

## When a tangent gives a circle

Here $L_e$ denotes multiplication by $e$. We give the local argument including the equality case. For unit $x\in E$, put $c=c_x$, $y=-e+c/2$ and

$$
 F(v)=(v,v)-Q(v)/3,\qquad v=e+t x+t^2y .
$$

For $v$ close to $e$, $F$ on its positive ray has a local maximum at $\rho v$, where $\rho=2(v,v)/Q(v)$. Its value $4(v,v)^3/(3Q(v)^2)$ is at least $F(e)$ by the local maximum hypothesis on $Q$.

Since $(I-L_e)y=x^2/2$ and $(x,y)=0$, the residual $2v-v^2=-2t^3xy-t^4y^2$ has pairing $O(t^4)$ with $v$. Hence $\rho=1+O(t^4)$, and $F(v)-F(e)\ge-O(t^8)$. Direct expansion gives

$$
 F(v)-F(e)=\tfrac14(2-\|c\|^2)t^4
             -(x,y^2)t^5-Q(y)t^6/3 .
$$

The quartic bound follows. For clarity about isolation, use coordinates $v=e+x+w$ with $x\in E$ and $w\perp e,E$, then rescale radially by $\rho$. The resulting function of $x,w$ has positive definite Hessian in $w$ at the origin, twice $I-L_e$ there. The implicit function theorem gives a unique nearby minimizing $w(x)$ with leading term $c_x/2$. Indeed the transverse gradient to second order is $2(I-L_e)w-c_x$ when $w=O(\|x\|^2)$. After radial rescaling the leading displacement along $e$ is $-\|x\|^2e$. Thus the reduced quartic is $(2\|x\|^4-\|c_x\|^2)/4$. When $P=0$ this is $\|x\|^4/3$. Its radial derivative is strictly positive away from zero and dominates the higher terms sufficiently close to zero. If $d=0$ the definite transverse Hessian suffices.

At equality the odd coefficient vanishes and $Q(y)\le0$, hence $Q(c)\le8$ since $ec=0$. Now use [Norton's inequality](PottsSquare.md#what-the-remainder-measures),

$$
 8+Q(c)=Q(x^2)\ge\|x(x^2)\|^2\ge\|x^2\|^4=16 .
$$

Equality gives $x(x^2)=4x$. The nonnegative quadratic form $(x^2,b^2)-\|xb\|^2$ vanishes at $b=x^2$. Differentiating there gives $(x^2)^2=x(x(x^2))=4x^2$. Consequently $f_x=c/2$ satisfies

$$
 f_x^2=2f_x,\qquad (f_x,f_x)=1/2,\qquad ef_x=0,\qquad f_x x=x.
$$

Direct multiplication shows that every point

$$
 e\cos^2 t+f_x\sin^2 t+x\sin t\cos t
$$

is a charge-one stress. For small $t$ its normalized cubic has the same value as the starting maximum, so it is itself a local maximum.

## From circles to matrices

In the 23-dimensional case define $f_x=c_x/2$ also for nonunit $x$. Then $(f_x,f_y)=(x,y)^2/2$. Each unit $x$ gives the stress above. If $x,y$ are perpendicular unit vectors, $(f_x y,y)=(f_x,y^2)=0$ and nonnegative energy gives $f_x y=0$.

Take an orthonormal basis $x_i$ of $E$. Set $e_0=e$, $e_i=f_{x_i}$, $x_{0i}=x_i$ and $x_{ij}=x_ix_j$ for distinct positive indices. The $e_i$ are perpendicular stresses with sum $\omega$ by total charge. The correspondence

$$
 vv^t\longmapsto v_0^2 e+v_0 x+f_x,\qquad x=\sum_{i>0}v_i x_i ,
$$

extends linearly from rank-one matrices. It is an isometry for $\operatorname{tr}(AB)/2$ by the formula for $(f_x,f_y)$. For multiplication use $f_x^2=2\|x\|^2 f_x$ and $f_x x=\|x\|^2x$. Polarizing the latter with $f_{x_i}x_j=0$ gives $x_{ij}x_i=x_j$. Comparing the coefficients of $v_i^2v_j^2$ and $v_i v_j^2v_k$ in the first gives $x_{ij}^2=2(e_i+e_j)$ and $x_{ij}x_{jk}=x_{ik}$. Here $x_{ij}$ has energy one at $i,j$ by the $v_i^3v_j$ term, and zero elsewhere by positivity and the energy sum. Disjoint pairs multiply to zero since each commutes with the stresses supporting the other, so their product would have energy four at grade two.

Thus the product is $AB+BA$. Unit $v$ give a real projective family of critical points. Its tangent at $e$ is $E$ and the Hessian is nonsingular normal to it. Uniqueness in the transverse implicit function theorem above shows this family exhausts the nearby critical points. The [next argument](MatrixAxes.md) extracts two perpendicular axes directly from the table and a trace.

## A counterexample when holomorphicity is dropped

Seven flat directions can occur at an isolated **global** maximum. This example retains unitarity, strong rationality, central charge 24 and vanishing weight one. Its weight-two dimension is 37.

Start with the lattice theory for $A_1\oplus\sqrt6\,\mathbb Z^{23}$. Take the rotation group of the tetrahedron acting on the three compact currents $J_a$ of the first factor and diagonally on seven triples of abelian currents $b_{ia}$ in the second. Independently take signed permutations of the last two currents. Pass to the common fixed algebra.

In coordinates the tetrahedral group consists of the even permutations with sign product $+1$ on three letters. On the first factor it acts by the compact adjoint action of the level-one current algebra, obtained by exponentiating current zero modes. The three currents generate this factor, so the center acting trivially on them also acts trivially on the VOA. On the second factor the signed permutations preserve the lattice cocycle $(-1)^{m\cdot n}$ for vectors $\sqrt6 m,\sqrt6 n$ and act by honest lifts. These actions preserve the [unitary lattice structure](https://arxiv.org/pdf/1308.2361#page=24). The group is solvable, so [lattice regularity](https://arxiv.org/pdf/q-alg/9508018#page=13), [Carnahan–Miyamoto, Corollary 5.25](https://arxiv.org/pdf/1603.05645#page=34) and [Abe–Buhl–Dong, Theorem 4.5](https://arxiv.org/pdf/math/0204021#page=9) give strong rationality. No current is fixed. The parent theory restricted as a module still has currents, so cannot be a sum of vacuum modules. Thus the fixed algebra fails holomorphicity.

Write $e,g$ for the stresses of the first factor and last two coordinates. Use orthonormal compact currents with double pole $-\delta_{ab}$. With $F$ a real symmetric matrix of size seven and $b\in\mathbb R^7$, define

$$
 D(F)=-\tfrac12\sum_{i,j,a}F_{ij}(b_{ia})_{(-1)}b_{ja},
 \qquad x_b=\tfrac1{\sqrt3}\sum_{i,a} b_i (J_a)_{(-1)}b_{ia}.
$$

The fixed space in weight two consists of the span of $e,g,D(F),x_b$. Indeed the first factor in weight two has dimension four by the lattice basis, comprising $e$ and the derivatives of the three currents. The second has no momentum states below weight three. An invariant bilinear form on the tetrahedral triple is scalar by the signs and permutations. The count is $2+28+7=37$.

One has $D(F)^2=2D(F^2)$, $D(F)x_b=x_{Fb}$, $ex_b=x_b$ and

$$
 x_b^2=2\|b\|^2e+\tfrac23 D(bb^t).
$$

For the last formula the abelian currents have no simple pole, so only double contractions in either factor contribute to the weight-two product. In the first factor $\sum_a(J_a)_{(-1)}J_a=-6e$ by invariance and pairing with $e$. Also $\|x_b\|=\|b\|$.

The stress equation for $a e+D(F)+x_b+s g$ reduces to

$$
 a(1-a)=\|b\|^2,\qquad F-F^2=bb^t/3,\qquad Fb=(1-a)b,\qquad s^2=s .
$$

Apply the second equation to $b$. Its two sides give $\|b\|^2b$ and $\|b\|^2 b/3$, forcing $b=0$. The possible charges are therefore $a+3\operatorname{rank}F+2s$, with $a,s$ either zero or one and $F$ a projection. Only $e$ attains the least positive charge. Since any global maximum rescales to a stress, the normalized $e$ is the unique global maximum. It has exactly the seven directions $x_b$ in its Hessian kernel.

## Checks and open question

Run `python3 -B Classical/AxisMoments/flat_directions.py` from the repository root. Independent AI calculations checked the mixed identity, the weight-four polynomials, the matrix argument and the example. The script verifies finite arithmetic. The proof still needs human review.

Can holomorphicity force a local maximum at this height with eight flat directions? The example shows why a method using only small variations and the absence of currents needs an additional input.

[Licenses and reuse](../../LICENSING.md)
