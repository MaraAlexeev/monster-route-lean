# How a hexagon reveals a saddle in Moonshine

[Converse from just the products](TriangleToMoonshine.md) · [Physics tests](../PhysicsTests.md) · [The grade-three puzzle](ThermalTest.md) · [Exact counts](plane_test.py)

**Classical calculation for human review.** In Moonshine there are directions for which every second derivative is consistent with a maximum, yet the function increases along an arbitrarily small perturbation. The reason is a triangle of lattice vectors whose sum is zero. Their product detects the saddle and gives a familiar vector of central charge $4/5$ from the three-state Potts model.

The function is $Q(u)=(u^2,u)$ on the unit sphere in the real weight-two algebra, with $u^2=u_{(1)}u$. Its value at our stationary point is 2. The Potts direction gives $\sqrt{10}$ after normalization. An Ising direction would give 4.

## How the plane arose

The [grade-three calculation](ThermalTest.md) suggested looking for a central-charge-two theory with dimensions $1,0,1,6$ through grade three. Those numbers occur in the rotation invariants of a hexagonal lattice. The same plane occurs in a known construction of Moonshine.

Take a fixed-point-free order-three isometry $g$ of the Leech lattice $\Lambda$ with its standard lift. Its orbifold is Moonshine. We use the unitary structure extending the standard one on the fixed lattice theory. See [Abe–Lam–Yamada, Lemma 2.2](https://arxiv.org/pdf/1705.09022#page=5) and [Chen–Lam–Shimakura, Theorems 1.1, 3.1 and 5.7](https://arxiv.org/pdf/1606.05961#page=13).

Choose any $u\in\Lambda$ of squared length six. Such vectors exist by the $q^3$ term of $\Theta_\Lambda=E_4^3-720\Delta$. Let $v=gu$ and $E=\operatorname{span}_{\mathbb R}(u,v)$. Since $u+v+g^2u=0$, the Gram matrix is

$$
\begin{pmatrix}6&-3\\-3&6\end{pmatrix}.
$$

Write $e$ for the free-boson stress tensor of $E$ and $f=\omega-e$. Both are fixed by $g$. In an orthonormal basis of the plane, $e$ is half the sum of the two oscillator squares. Thus $e^2=2e$, $(e,e)=1$ and $e$ is stationary for $Q$. On a unit direction $y\perp e$ the constrained second derivative is $6((ey,y)-1)$.

## Why the second derivative never detects the saddle

Call the eigenvalue of multiplication by $e$ the plane energy $h$. For a minimal vector $\beta$ of the Leech lattice, put $a=(\beta,u)$ and $b=(\beta,v)$. Its squared length is four. Applying the Leech minimum to $\beta$ plus or minus each of $u,v,u+v$ gives

$$
|a|,\ |b|,\ |a+b|\le3,\qquad
h=\frac{\|\operatorname{proj}_E\beta\|^2}{2}
=\frac{a^2+ab+b^2}{9}.
$$

The maximum of the numerator on this hexagon is nine, attained at the vertices. Its values on integer points are $0,1,3,4,7,9$. Thus $h\le1$. The invariant oscillator quadratics have energies $0,1,2$, with $e$ alone at 2. There is no invariant single oscillator since $g$ has no fixed vectors.

In either twist the plane contributes ground energy $1/9$, and all twelve planes together contribute $4/3$. At grade two only $2/3$ remains for excitations. Thus $h$ is $1/9,4/9$ or $7/9$. These shifts and the twisted ground dimension $3^6$ follow from [Abe–Lam–Yamada, equations (2.2)–(2.3)](https://arxiv.org/pdf/1705.09022#page=4) and the [twisted lattice construction](https://arxiv.org/pdf/2210.11936#page=26).

Here are the multiplicities after removing $e,f$.

| Source of states | $h=0$ | $1/9$ | $1/3$ | $4/9$ | $7/9$ | $1$ |
|---|---:|---:|---:|---:|---:|---:|
| Minimal-vector orbits | 11,022 | 37,422 | 10,692 | 5,346 | 972 | 66 |
| Invariant oscillators | 120 | 0 | 0 | 0 | 0 | 22 |
| Both twists | 0 | 112,266 | 0 | 16,038 | 2,916 | 0 |
| **Total** | **11,142** | **149,688** | **10,692** | **21,384** | **3,888** | **88** |

Here is a way of obtaining the first row independently of the VOA trace formulas. The 196,560 minimal vectors form a [spherical 11-design](https://www.math.rwth-aachen.de/~Gabriele.Nebe/papers/venklat.pdf#page=15). They split into 65,520 orbits of size three, each giving one invariant state. The squared proportion of a uniform vector in a two-plane in 24 real dimensions has the beta distribution with parameters 1 and 11. The energy is twice this proportion. The six orbit counts $N_h$ therefore solve the invertible system

$$
\sum_h N_h h^k=65520\,\frac{2^k}{\binom{11+k}{k}},\qquad 0\le k\le5.
$$

For the second row, the two conjugate rotation eigenspaces have dimension 12 each. An invariant quadratic pairs one oscillator from each. Splitting $12=1+11$ gives $1,22,121$ at $2,1,0$ before removing $e,f$. In each twist one uses either one oscillator of energy $2/3$ or two of energy $1/3$. Splitting off the plane gives $11+66,11,1+1$ choices at its three energies, each times the ground multiplicity 729.

## A triangle gives the missing cubic term

Choose one of the **66** minimal-vector orbits of energy one. Write its vectors as $\beta_0,\beta_1,\beta_2$. Their sum is zero, and any two have inner product $-2$. Let $z$ be the sum of three unit exponential states obtained by applying the lifted rotation to the first. Let $\bar z$ be its compact conjugate, supported on the opposite orbit. They pair to 3. The lift commutes with conjugation by [Chen–Lam–Shimakura, §5.1](https://arxiv.org/pdf/1606.05961#page=27).

The coefficient defining the weight-two product of two distinct exponentials is a unit phase times the exponential of their sum. Indeed the leading power is $-2$. The sum is the negative of the third vector. The three unordered pairs have the same phase by rotation, and each occurs twice. Thus $z^2=2\eta\bar z$ with $|\eta|=1$. Changing the phase of $z$ changes $\eta$ by a cube, so choose $\eta=1$. Consequently

$$
y=\frac{z+\bar z}{\sqrt6},\qquad
(y,y)=1,\qquad ey=y,\qquad Q(y)=\frac{2}{\sqrt6}.
$$

Only the all-positive and all-negative orbit terms contribute to the cubic. The two orbits are disjoint and a mixed triple cannot have total momentum zero. On the great circle through $e,y$ we now have

$$
Q(e\cos t+y\sin t)=2\cos^3t+3\cos t\sin^2t+\frac{2}{\sqrt6}\sin^3t
=2+\frac{2}{\sqrt6}t^3+O(t^4).
$$

Both signs of the change occur. This proves the saddle claim.

### The Potts vector in the same calculation

The three minimal vectors span a second plane, with lattice $\sqrt2 A_2$ and stress tensor $a$. In $z\bar z$ only opposite exponentials contribute. Their second-order oscillator terms give $6a$ because $\sum_j\beta_j\otimes\beta_j$ is six times the plane projector and $\sum_j\beta_j=0$. Hence $ay=2y$ and $y^2=2a+2y/\sqrt6$. It follows directly that

$$
p=\frac{2a+\sqrt6\,y}{5},\qquad p^2=2p,\qquad (p,p)=\frac25.
$$

This gives the standard central-charge-$4/5$ Virasoro vector associated with the [three-state Potts construction on this lattice, Lemma 5.2](https://arxiv.org/pdf/1311.2829#page=12). In an untwisted group basis on this sublattice the three phases multiply to one by $z^2=2\bar z$, so they extend to a lattice character. Its occurrence here explains what the third derivative is measuring. The calculation uses the lattice realization throughout. It does not establish the existence of such a triangle in a general theory.

## What happened to the original candidate?

In the example the subalgebra of zero $f$-energy consists of the rotation invariants on $L=\mathbb Zu+\mathbb Zv\cong\sqrt3 A_2$. Indeed $\Lambda\cap E=L$. A larger intersection would have index three over $L$ by its determinant 27. A nontrivial coset would then have a representative with both coordinates in $\{0,\pm1/3\}$ and squared norm at most two. Neither twist contributes at zero $f$-energy.

In this small theory grade two consists of $e$. Grade three has two mixed-mode oscillator invariants, two invariant cubics, and two orbit sums of shortest exponentials. This explains the dimensions $1,0,1,6$ and gives five grade-three primaries after removing the derivative of $e$.

Yet the [candidate with nine transverse energies](MixedMaximum.md) cannot have this particular subalgebra with conformal vector $e$. In the untwisted lattice modules the possible energy residues are $(a^2+ab+b^2)/9$ modulo one for integers $a,b$. The numerator modulo nine belongs to $\{0,1,3,4,7\}$. In the two twists the residues are $1/9$ plus multiples of $1/3$. These exhaust the possibilities by the [orbifold module classification, Theorem 4.19](https://arxiv.org/pdf/2210.11936#page=48). One may work on each fixed $f$-energy space of the ambient VOA, where the plane algebra acts with lower-bounded energy and finite-dimensional grades. The candidate has positive multiplicities at $2/9,5/9,6/9,8/9$, all excluded. Matching the first four dimensions alone had concealed this mismatch.

**Next test.** For any stationary point with an energy-one tangent space, a local maximum requires the cubic on that entire space to vanish. A single triple with nonzero product pairing suffices to disprove maximality by polarization. The nine-energy candidate has no energy-one tangent state, so this test leaves it open.

Run `python3 -B Classical/AxisMoments/plane_test.py` from the repository root to check the counts and coefficients.

[Licenses](../../LICENSING.md)
