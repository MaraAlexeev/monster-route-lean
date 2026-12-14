# Two states on the same line

Take the usual inversion orbifold of an even unimodular lattice $L$ of rank $n$. Inversion sends a vector to its negative. The construction keeps invariant states and adds the integral-weight part of a twisted sector. We compare the Leech lattice in rank 24 with two extremal lattices in rank 48.

| | Leech | Extremal rank 48 |
|:--|--:|--:|
| Squared length $s$ of a shortest vector | 4 | 6 |
| Weight of a shortest momentum $s/2$ | 2 | 3 |
| First twisted weight $n/16$ before projection | $3/2$ | 3 |
| First twisted weight retained | 2 | 3 |
| Weight-one dimension | 0 | 0 |
| Weight-two dimension | 196,884 | 1,176 |

These descriptions use the [inversion-twisted construction, Proposition 3.4 and Theorem 3.5](https://arxiv.org/pdf/math/9808088#page=13), the [vacuum energy formula](https://arxiv.org/pdf/2010.00849#page=17) and the [cyclic orbifold theorem, §5](https://arxiv.org/pdf/1507.08142#page=20). In both ranks the lift has order two and type zero since its twisted weight is half-integral or integral. The nontrivial sectors have positive bottom weight. The twisted ground multiplicity is $2^{n/2}$, the dimension of the irreducible representation with nontrivial central sign of the extraspecial group over $L/2L$. Unimodularity makes the commutator pairing nondegenerate. Half-integer oscillators raise the energy from the twisted ground.

## How a shortest line gives a pair

Take a real unit direction $u$ in the Leech space. Its individual energy operator comes from the charge-one conformal vector
$$
e=\tfrac12 u(-1)^2\mathbf1 .
$$
Write $xy=x_{(1)}y$ for multiplication of weight-two states. The operator $L_e$ measures energy along $u$. On $e$ itself it has value 2. On the invariant line belonging to a pair of shortest momenta $\pm\alpha$ it has value $(u,\alpha)^2/2$. This equals 2 precisely when $u$ is parallel to $\alpha$.

Along that line choose an invariant momentum sum $v$ of squared norm 2. The free boson product gives
$$
e^2=2e,\qquad ev=2v,\qquad v^2=4e .
$$
For the last identity the two opposite exponential products contribute the quadratic term $\alpha(-1)^2\mathbf1$. Their derivative terms cancel and the equal-sign products have no pole. Here $\alpha=2u$. It follows immediately that
$$
a_\pm=\tfrac12e\pm\tfrac14v,\qquad
a_\pm^2=2a_\pm,\quad a_+a_-=0,\quad
(a_\pm,a_\pm)=\tfrac14 .
$$
These are perpendicular Virasoro vectors of charge $1/2$, called Ising vectors. The representation theory of the Ising model gives a sign change on the $1/16$ part, the Miyamoto involution. A pair of axes need not give two distinct involutions. See [Matsuo, §§2–3](https://arxiv.org/pdf/math/0007169#page=14).

## What would suffice without a lattice?

Assume a simple rational $C_2$-cofinite holomorphic VOA of CFT type at central charge 24 with $V_1=0$ and a positive compact real form. Normalize the vacuum to have squared norm one. Suppose a real vector $e$ at weight two satisfies
$$
e^2=2e,\qquad (e,e)=1/2,\qquad
\dim\,\ker(L_e-2I)\ge2.
$$
The following short argument from the project's [matrix calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/AxisMoments/MatrixAxes.md) explains why this local condition is enough.

The cubic $Q(x)=(x^2,x)$ on the real unit sphere has maximum $M\le4$. Indeed, at a maximum $x^2=Mx$, so $2x/M$ is a real Virasoro vector of charge $8/M^2$. Here one uses the invariant form, $V_1=0$ and skew symmetry. The [unitary Virasoro bound](https://www.physics.rutgers.edu/~friedan/papers/Commun_Math_Phys_107_535_1986.pdf#page=1) makes that charge at least $1/2$. The total conformal vector ensures $M>0$.

Choose a unit $z$ perpendicular to $e$ in that eigenspace. Then $e\pm z/\sqrt2$ are perpendicular unit vectors. The mean of their cubics is
$$
Q(e)+\tfrac32(e,z^2)=1+3=4 .
$$
Both therefore attain 4. Halving each gives an Ising vector. Their product is zero since the two vectors of cubic 4 have squares equal to four times themselves and their sum is $2e$. The [two-Ising theorem of Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10) now identifies the VOA with Moonshine.

**The hypothesis is the problem.** The calculation explains why a line with a second top state is decisive. It does not produce such a line from the central charge and the gap.

## An actual comparison where the coincidence comes later

Use the rank-48 lattices $P_{48p}$ and $P_{48q}$. [Nebe, Theorem 3.6](https://www.math.rwth-aachen.de/~Gabriele.Nebe/papers/DIM48.pdf#page=5) gives different orders of their isometry groups. Their inversion orbifolds have the following properties.

1. **The same partition function on the torus.** Their lattice theta series have weight 24 and agree through $q^2$ since the minimum is 6. A difference starting at order three violates the level-one valence bound. The inversion trace on the lattice theory receives only zero momentum, and the twisted spectrum depends only on the rank here. Projection therefore gives equal characters.
2. **The same metric multiplication at weight two.** The entire weight-two space consists of oscillator quadratics $a_A=\tfrac12\sum A_{ij}h_i(-1)h_j(-1)\mathbf1$ in an orthonormal basis. A single contraction gives $a_A a_B=a_{AB+BA}$ and a double contraction gives $(a_A,a_B)=\operatorname{tr}(AB)/2$. This is the algebra of symmetric $48\times48$ matrices in both cases.
3. **Different behavior at weight three.** For a rank-one projector $A=uu^t$ with $u$ a real unit vector, measure $o(a_A)=(a_A)_{(1)}$ on weight three. The oscillator states $h_i(-2)h_j(-1)\mathbf1$ have partial energies $0,1,2,3$ of multiplicities $47^2,47,47,1$. The twisted ground states all have partial energy $1/16$. The invariant shortest momentum pairs have energies $(u,\alpha)^2/2$. Hence energy 3 occurs twice precisely on the shortest lines. It occurs once everywhere else.

This recovers the shortest lines from weights two and three. To see that it recovers their geometry, the algebra identifies the rank-one projectors as the primitive idempotents for the product divided by two. Every real automorphism acts by orthogonal conjugation. Indeed, first align the images of the diagonal projectors, which are perpendicular and sum to the identity. The off-diagonal symmetric matrix units then lie in individual common eigenspaces and can only change sign. Multiplication on triples of indices forces the signs to be products of coordinate signs. Even for a complex algebra isomorphism, the same argument gives complex orthogonal conjugation. The image $z$ of a real direction pairs with each target shortest vector $\beta$ so that $(z,\beta)^2$ is real and nonnegative by the weight-three spectrum. The shortest vectors span, so $z$ is real.

By [Ozeki's generation theorem, recalled by Kominers on p. 1](https://arxiv.org/pdf/0706.3082#page=1), the shortest vectors generate these rank-48 lattices. Thus an isomorphism of the two theories would give an isometry of the lattices, which is impossible. The next section explains why even partition functions with no external fields can in principle see this difference.

The comparison changes the central charge. It rules out a general inference from absence of currents, equality of torus spectra and equality of the weight-two algebra. It leaves the special central-charge-24 question intact.
