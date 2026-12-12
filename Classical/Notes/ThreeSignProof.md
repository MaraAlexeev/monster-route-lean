# How many Ising signs can remove all currents?

[Overview and research plan](../ThreeIsingSigns.md) · [Stronger count and coupled counterexample](TwistedGroundCount.md) · [Eight-dimensional geometry](EightDirections.md) · [The icosahedron test](IcosahedronTest.md)

**Classical argument for review · 12 December 2026.** AI-generated. The modular transformations, lattice results and Moonshine construction are established results. The optimization and the way the bounds fit together are the point of this note. No priority claim.

## Statement

Let $V$ be a strongly rational, holomorphic, unitary bosonic vertex operator algebra of CFT type with **nonzero** current space $H=V_1$. Write $r=\dim H$. One elementary operation is the Miyamoto sign $\tau_e$ of a real quasiprimary Ising vector $e$. Its stress generates a unitary Virasoro theory of central charge $1/2$ with the inherited adjoints. The sign acts by $-1$ on its spin sector and by $+1$ on the other two sectors.

Let $g=\tau_{e_1}\cdots\tau_{e_k}$ have order two. Take the standard type-zero cyclic orbifold under the usual positive-weight hypotheses,

$$
W=V^g\oplus V(g)_{\mathbb Z},
$$

where $V(g)$ is the full twisted module. A successful operation has $W_1=0$. The cost counts the factors in **one** symmetry. We take the orbifold once.

1. If the $k$ Ising stresses have mutually commuting Virasoro algebras, success requires $k\ge3$. Three is attained. At three the lowest twisted weight is exactly $3/2$ and $r\le24$. No hypothesis that currents account for all the energy is needed here.
2. Suppose instead that the ambient stress $\omega$ can be constructed from the vacuum using current modes alone. Allow arbitrary Ising factors, even without pairwise commutation. Again the minimum is three. Every minimum gives the Leech lattice theory as source, inversion up to conjugacy as $g$, and Moonshine with its Monster symmetry group as target. The three signs reverse mutually perpendicular eight-dimensional spaces of currents. Their momentum systems are three copies of $\sqrt2 E_8$.
3. Without the stress hypothesis, the minimum in the first assertion does **not** determine the target. A tensor factor gives a counterexample below.

There are two arguments for the number three. One counts twisted energies. The other counts current directions.

## 1. The first possible twisted energy

Before choosing Ising vectors, success already forces $g=-1$ on $H$. A bracket of two odd currents is fixed, so $H$ is abelian. Its invariant pairing is nondegenerate. Let $h$ be the lowest twisted weight. It is positive and lies in $\frac12\mathbb Z$ by type zero. Weight one is forbidden. Weight $1/2$ is also impossible.

Indeed, take a nonzero twisted ground state $v$ and a current $a$ of unit pairing. Its modes have half-integral indices. The Heisenberg relation gives

$$
a_{1/2}a_{-1/2}v=\tfrac12v .
$$

Thus $a_{-1/2}v$ would be a nonzero weight-one state if $h=1/2$. It would enter the orbifold. Consequently $h\ge3/2$. This is where the presence of a current at the start matters. The identification of the integral part uses [van Ekeren, Möller and Scheithauer, Theorems 5.13 and 5.16](https://arxiv.org/pdf/1507.08142#page=18).

## 2. How much energy can the signs supply?

Here assume the Virasoro algebras commute. The Ising labels $0,\psi,\sigma$ have lowest weights $0,1/2,1/16$. Their character matrix for modular inversion and the sign matrix obey

$$
S=\tfrac12\begin{pmatrix}1&1&\sqrt2\\1&1&-\sqrt2\\\sqrt2&-\sqrt2&0\end{pmatrix},
\qquad D=\operatorname{diag}(1,1,-1),\qquad
SDS=\begin{pmatrix}0&1&0\\1&0&0\\0&0&1\end{pmatrix}.
$$

See [the Ising matrix in equation (7.7)](https://arxiv.org/pdf/2012.15315#page=8).

**Twisted character rule.** In each Ising label tuple replace every $0$ by $\psi$ and every $\psi$ by $0$. Keep each $\sigma$ and the entire multiplicity space with its complementary energy. The resulting sum is the full twisted character. The rule acts on representations at the level of characters. It need not match individual descendants.

Write $\chi$ for the column of products of Ising characters in independent variables $z_1,\ldots,z_k$ and $B(u)$ for the column of branching functions graded by $\omega-\sum_i e_i$, including central charge shifts. The multivariable trace is $\chi(z)^tB(u)$. The complementary stress commutes with the Ising factors. Its energy and each Ising energy are nonnegative by unitarity. Absolute convergence follows by comparison with the ordinary character at the smallest imaginary part, apart from the shifts. A zero complement can be omitted.

Apply [Krauel and Miyamoto, Theorem 1, including its final assertion](https://arxiv.org/pdf/1501.00124#page=4) to the vacuum. The holomorphic scalar for inversion is one, as seen on the ordinary character at $i$. The products in separate variables are linearly independent by their leading exponents, so

$$
B(-1/u)=S^{\otimes k}B(u).
$$

Separate variables matter. On the diagonal $(0,\psi)$ and $(\psi,0)$ give identical characters. Now specialize all variables to $\tau$. Inverting the trace with $g$ inserted gives

$$
Z_{1,g}(-1/\tau)
=\chi(\tau)^t(SDS)^{\otimes k} B(\tau)
=Z_{g,1}(\tau).
$$

The final equality is the normalized cyclic transformation [EMS, Propositions 5.4–5.5](https://arxiv.org/pdf/1507.08142#page=13). Every summand after permutation has nonnegative coefficients.

The original vacuum therefore supplies a twisted state of weight $k/2$. This gives an **upper** bound on the ground weight. Combining it with section 1 gives

$$
\tfrac32\le h\le k/2.
$$

At one sign the entire odd character survives in the integral twist, since $\sigma$ stays $\sigma$. At two the transformed vacuum itself has weight one. At three the transformed vacuum has weight $3/2$, outside the added space. Other states still need checking.

## 3. A finite test at three

Write $m_d[abc]$ for the dimension at total weight $d$ of simultaneous Ising highest vectors with labels any distinct permutation of $(a,b,c)$, summed without repetition. Complementary descendants are included. At three,

$$
\dim W_1=\dim H^g+
m_1[\sigma\sigma\sigma]+m_1[\sigma\psi0]+m_2[\sigma\psi\psi].
$$

The weight shift on a highest vector is half the number of vacuum labels minus half the number of fermion labels. An integral twisted weight requires an odd number of spin labels. No Ising descendant can contribute at twisted weight one, since the surviving spin already has positive weight. With three spins the shift is zero. With one spin the shifts are $1,0,-1$. The first would need a spin on the original vacuum and contributes nothing.

For success all original currents must therefore transform as permutations of $\sigma00$. Every current is a simultaneous highest vector because the positive modes lower ambient weight and the possible vacuum matrix coefficient vanishes by adjointness. The [exact check](three_signs.py) enumerates all 27 labels. The test still requires the indicated weight-two multiplicities in a proposed example.

## 4. Why eight current directions?

Drop the commutation hypothesis between the Ising factors. Retain $g=-1$ on the currents. In the abelian current algebra choose normalized currents $a_j$ and write

$$
\omega_H=\tfrac12\sum_j a_j(-1)^2\mathbf1,\qquad \omega_C=\omega-\omega_H .
$$

These are commuting stresses. Quasiprimary adjoint identities give, for any one of our Ising vectors,

$$
\operatorname{tr}_H e_1=2(e,\omega_H)
=\tfrac12-2(e,\omega_C)\le\tfrac12 .
$$

Indeed the diagonal coefficient of $e_1a_j$ is the pairing of $e$ with $a_j(-1)^2\mathbf1$. Use skew symmetry, $a_j(1)e=e_1a_j$ since $e_2a_j=0$, and move the current mode across the Hermitian form. Also $2(e,\omega)=2(e,e)=1/2$ and $2(e,\omega_C)=(e,(\omega_C)_1e)\ge0$. Here we use Hermitian currents with unit two-point functions.

All current vectors are highest for this Ising action. Write $p,s$ for the multiplicities of $\psi,\sigma$ in $H$. Then

$$
8p+s\le8,\qquad \operatorname{rank}(1-\tau_e|_H)=s .
$$

Equality holds in the first inequality if $\omega=\omega_H$. The two possibilities then are one fermion direction or eight spin directions. Compare [Yamauchi, equation (5.2) and Remark 5.4](https://arxiv.org/pdf/1206.3380#page=20) in the lattice fixed algebra. Each reversed direction uses $1/16$ out of a total of at most $1/2$.

Since $\operatorname{rank}(1-AB)\le\operatorname{rank}(1-A)+\operatorname{rank}(1-B)$, we have $r\le8k$. At equality the negative spaces $U_i$ have dimension eight and their sum is direct, since any common perpendicular would be fixed. In fact they are orthogonal. Take $x$ perpendicular to every $U_j$ with $j\ne i$. In the equation $gx=-x$ all other factors can be cancelled from the two ends, giving $\tau_{e_i}x=-x$. Dimension now gives $U_i=(\sum_{j\ne i}U_j)^\perp$.

## 5. When the minimum determines the Monster

Suppose $\omega$ is built from the currents alone. At weight two the abelian vacuum algebra consists of quadratic current states and derivatives of currents. Invariance under $g$ excludes the derivatives. The action of $\omega_1$ on $H$ is the identity, which fixes the quadratic uniquely as $\omega_H$. Thus the central charge is $r$.

The rank theorem of [Dong and Mason, Theorem 3](https://arxiv.org/pdf/math/0201318#page=2) identifies $V$ with the theory of a positive definite even unimodular lattice $L$. Holomorphicity makes the effective central charge equal to the central charge. A root would provide nonabelian currents, so $L$ has none. Its rank is a positive multiple of eight. Ranks eight and sixteen have roots and the rootless rank-24 lattice is Leech. See also [Dong and Mason, Theorems 1–3](https://arxiv.org/pdf/math/0203005#page=2). Hence

$$
24\le r=c\le 8k .
$$

At cost three, equality holds everywhere. The previous orthogonality proof and the [moment argument](EightDirections.md) give three perpendicular scaled $E_8$ systems. The rank argument alone already identifies the source. Any automorphism acting as inversion on the currents is a lift of lattice inversion. Its ratio with a chosen lift fixes each current, hence acts on each one-dimensional momentum highest line by a scalar. Lattice products make these scalars a character. Conjugating by a square root of that character removes it.

**Existence.** The Leech lattice contains an orthogonal sum of three copies of $\sqrt2 E_8$ by [Lam, Yamada and Yamauchi, Theorem 4.6](https://arxiv.org/pdf/math/0403010#page=15) applied to $E_8^3$. Use the standard real Ising vector on each copy. The three Virasoro actions commute. On currents each sign reverses just its eight directions, so their product lifts inversion. The inversion twist starts at $24/16=3/2$, and none of the original currents survive. This is the Frenkel–Lepowsky–Meurman construction of Moonshine. See [Carnahan on Leech orbifolds](https://arxiv.org/abs/1707.02954) and [Höhn and Seysen, Theorem 2.16](https://arxiv.org/pdf/2508.01037#page=14) for the group comparison. The [triality explanation](ThreePieces.md) describes how additional symmetries arise.

## 6. Controls and remaining hypotheses

* Tensor the successful construction with Moonshine and let the signs act only on the Leech factor. The source still has 24 currents and the same three signs. The target has no currents, the twist still starts at $3/2$, and the target is now Moonshine tensor Moonshine at charge 48. Even simultaneous equality in the two numerical tests cannot exclude this example.
* If an input has no currents, the half-mode argument in section 1 cannot start. Indeed [Yamauchi, Corollary 3](https://arxiv.org/pdf/math/0312164#page=4) gives a one-sign self-orbifold of Moonshine.
* Minimizing the source central charge instead also works under the hypotheses of section 1. Nonzero abelian currents exclude charges 8 and 16. At 24 the Dong–Mason theorem already selects Leech, independently of sign length. This is a separate optimization.
* Commutation of the signs alone does not justify separate Ising characters. Section 4 avoids this requirement. The possible two-factor case with an additional energy sector and noncommuting Virasoro algebras is outside the lower bound of section 2.

Nothing here shows that every current-free theory has a parent of this form. The physical motivation for choosing these operations and the problem of recognizing an extra energy sector remain distinct questions.
