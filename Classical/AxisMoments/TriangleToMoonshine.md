# From a multiplication triangle to Moonshine

[How to recognize the triangle](TriangleAlgebra.md) · [The simultaneous spectra](TriangleSpectra.md) · [The known example](PlaneSaddle.md) · [Arithmetic](triangle_potts.py)

**Proposed classical theorem for human review · 11 December 2026**

Three states span a space inside an algebra of dimension 196,884. How much can the products of just those three states tell us about the rest?

We propose that one particular three-dimensional table suffices to determine the whole theory under the hypotheses below. The key number is **22,410**. This is the dimension of the weight-two space fixed by two rotations supplied by the triangle. It is small enough to show the rotations are independent and large enough to determine what their products do. One such product recovers the Leech lattice.

There is an important qualification about the rotations. In the Potts case the three vertices give **only two independent rotations**. After recovering the lattice, its lattice characters supply a much larger family of commuting symmetries. A separate involution case can identify Moonshine earlier.

**What is open.** We have not proved that an arbitrary theory in this class contains a triangle. The test can be stated in the multiplication table. The proof uses the ambient vertex operator algebra, unitarity, modularity and orbifold theorems.

## Statement

Let $V$ be a strongly rational holomorphic vertex operator algebra of CFT type and central charge 24, with $V_1=0$. Assume a compact real form with positive invariant inner product, normalized to give the vacuum norm one. Write $B=V_2$, with $uv=u_{(1)}v$. The complex form is bilinear, and the bar denotes compact conjugation.

Suppose there is a real $a$ and a complex $z$ in $B$ satisfying

$$
\begin{aligned}
a^2&=2a,& (a,a)&=1,& az&=2z,\\
(z,z)&=0,&(z,\bar z)&=3,& z^2&=2\bar z,& z\bar z&=6a.
\end{aligned}
$$

We call this a **multiplication triangle**. The proposal is that $V$ is isomorphic to Moonshine. In particular its group of automorphisms is the Monster and contains three independent commuting elements of order three.

There is a way to look for the triangle without guessing $z$. For a real $a$ as above let $B_a$ be its full real energy-two eigenspace. It suffices that $\dim B_a\ge3$ and the smallest central charge of a nonzero real Virasoro vector in $B_a$ be $4/5$. The [internal maximum argument](TriangleAlgebra.md) then gives the table and even forces $\dim B_a=3$. The present proof allows a triangle inside a larger space.

## Three Virasoro vectors

Set $\zeta=e^{2\pi i/3}$ and form

$$
p_i=\frac{2a+\zeta^i z+\zeta^{-i}\bar z}{5},
\qquad i=0,1,2.
$$

The table gives $p_i^2=2p_i$, $(p_i,p_i)=2/5$ and $(p_i,p_j)=1/25$ for distinct indices. Thus these are real Virasoro vectors of central charge $4/5$. Such a vector need not by definition come with the extra field of the three-state Potts model. We have to prove that the field is present.

## A test using just two real states

There is an equivalent way of finding this table. Seek distinct real $p,q$ satisfying

$$
\begin{aligned}
 p^2&=2p,\qquad q^2=2q,\qquad (p,p)=(q,q)=2/5,\qquad (p,q)>0,\\
 p(pq)&=\tfrac25 pq+8(p,q)p,\qquad
 q(pq)=\tfrac25 pq+8(p,q)q .
\end{aligned}
$$

Any two of the displayed triangle vertices satisfy the test, by direct substitution. Conversely, the equations force $(p,q)=1/25$ and the whole triangle. Here is a derivation adapted from [Lam–Yamauchi, Theorem 3.3](https://arxiv.org/pdf/1311.2829#page=7). Their calculation concerns extendable vectors of sigma type. Here we impose the two displayed product identities directly and establish the required extensions later in the proof unless the involution argument already identifies the theory.

Put $s=\tfrac52(p,q)$, so $0<s<1$ by positivity and distinctness. On the component of $q$ perpendicular to $p$, the first product identity says that multiplication by $p$ satisfies $X(X-2/5)=0$. Thus

$$
q=sp+b+x,\qquad pb=0,\qquad px=\tfrac25 x.
$$

Pairing $q^2=2q$ with $p$ gives $\|x\|^2=2s(1-s)>0$. The [minimal-model fusion rules](TriangleSpectra.md#virasoro-fusion-on-the-transverse-space) put $b^2$ in energy zero, $bx$ in energy $2/5$, and $x^2$ in energies $0,7/5$ and the stress line. In particular $b^2$ has no stress component since $(p,b^2)=(pb,b)=0$. Projecting $q^2=2q$ onto energy $2/5$ now gives $bx=(1-2s/5)x$, so $qx=x+x^2$.

Substitute $pq=2sp+2x/5$ into the second product identity. Comparing its energy-$2/5$ components gives

$$
\frac45s+\frac25=\frac4{25}+\frac{16}5s.
$$

Thus $s=1/10$. The rest of the same equation gives $x^2=9p/50+4b/5$, and $q^2=2q$ then gives $b^2=6b/5$. Set

$$
a=p+\frac53 b,\qquad y=\frac{5p-2a}{\sqrt6},\qquad
X=\frac{x}{\|x\|},\qquad z=\sqrt{3/2}\,(y+iX).
$$

Indeed $\|b\|^2=27/125$, $\|x\|^2=9/50$, and $a,y,X$ are orthonormal. With $t=\sqrt{2/3}$ the products are $ay=2y$, $aX=2X$, $y^2=2a+ty$, $yX=-tX$ and $X^2=2a-ty$. Expanding gives the claimed table. The third vertex is $p+q-5pq=q-2x$. The outstanding existence question can therefore be posed entirely in terms of two real vectors and their products.

## The simultaneous spectra

Consider the three commuting parity signs of these Virasoro vectors, defined in the [spectrum calculation](TriangleSpectra.md#virasoro-fusion-on-the-transverse-space). If an involution in the group they generate has trace 276 on $B$, the [involution argument](../Notes/Three-involutions.md#first-fact-an-involution-gives-currents-or-one-half-weight-state) gives a Leech orbifold with reverse symmetry lattice inversion. This already gives Moonshine. Otherwise that same calculation says every nonidentity involution in that group has trace 4,372.

Under this last assumption the [simultaneous spectrum calculation](TriangleSpectra.md) gives two conclusions.

1. For any $p=p_i$, off the two lines $p,\omega-p$, the energies and multiplicities on $B$ are

   | Energy | $0$ | $1/15$ | $2/5$ | $2/3$ |
   |---|---:|---:|---:|---:|
   | Multiplicity | 57,477 | 129,168 | 8,671 | 1,566 |

2. Call a state neutral at a vertex if it belongs to the sum of the energy spaces $0,2/5,2$ there. The space neutral at **any two** vertices has dimension 22,410 and is neutral at the third. The three energy operators need not commute. It is their neutral projectors that commute.

The main difficulty is a potential second spectrum with a single energy-$13/8$ state. Applying the fusion rules at all three vertices and the trace identities through degree five would give dimension **−90** for a certain energy space. This rules out the alternative.

## Why the extra field exists

Use $p$ and $f=\omega-p$ as the two commuting energy operators in the [grade-three residue calculation](ThermalTest.md#residues-and-primary-counts), this time with $a_0=(4/5)/24=1/30$. The complementary Virasoro theory need not be rational. The [simultaneous modularity theorem](https://arxiv.org/pdf/1501.00124#page=4) is applied to the full theory. Nonnegative energies give convergence as in [the two-energy calculation](MixedMaximum.md#a-degree-seven-test).

We know the 21,493,760 states in grade three by the character $j-744$. Remove the two vacuum derivatives with energies $0,3$. From each transverse state in the preceding table remove its $f$-derivative at the same energy and, when the energy is positive, its $p$-derivative one higher. The two derivatives have squared norms $2(2-h)$ and $2h$ on a unit state of energy $h$, and the nonzero descendants are mutually orthogonal in an adapted basis. There are no other descendants in this grade because $V_1=0$.

The dimension, first moment and the eight modular residue identities of orders 2 through 9 give ten equations. In order $t$ use the coefficient polynomial $R_t(3,h)$ of [the two-energy derivative](MixedMaximum.md#a-degree-seven-test), with parameter $a_0$, and the multiplier $E_4^i E_6^j/\Delta^2$ with $4i+6j=26-2t$ and $j=0$ or 1. The constant term is zero. The terms outside grade three are supplied by the vacuum and the grade-two table. The equations are invertible because the polynomials have distinct degrees 0 through 9 and the ten possible minimal-model energies are distinct. The [exact solution](triangle_potts.py) is

| $p$-energy | 0 | $1/40$ | $1/15$ | $1/8$ | $2/5$ | $21/40$ | $2/3$ | $7/5$ | $13/8$ | 3 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Primary count | 5,420,042 | 0 | 13,449,618 | 0 | 1,666,833 | 0 | 612,306 | 8,671 | 0 | **1** |

The computation subtracts 336,289 descendants and also satisfies the unused residue tests of orders 10, 11 and 13. The last entry is the important one. Its vector $w$ has complementary energy zero. The positive $f$-modes vanish there by nonnegative energy, and the $f$-translation vanishes by the norm identity. Thus the zero-energy space is the commutant of $\operatorname{Vir}(f)$. In that commutant the ambient weight is the $p$-weight. Of the ten possible highest weights only 0 and 3 are integers. The vacuum is unique, and the table gives one copy at 3.

Consequently this commutant is the Potts extension $L(4/5,0)\oplus L(4/5,3)$. Indeed the weight-three module is a simple current of order two. Its product to the vacuum is nonzero by the invariant pairing on the real primary line. The fusion space has dimension one, so rescaling the line identifies the product with the standard one. See [Lam–Yamauchi, §2](https://arxiv.org/pdf/1311.2829#page=5).

## Two rotations and a fourth line

By [Miyamoto’s construction, as stated in Lam–Yamauchi, Theorems 2.5–2.6](https://arxiv.org/pdf/1311.2829#page=5), each Potts extension supplies an automorphism of order dividing three, determined up to inversion. On $B$ the moving subspace consists precisely of energies $1/15$ and $2/3$. Its dimension is 130,734, so the order is three. The fixed dimension is 66,150. The two nontrivial eigenvalues have equal multiplicities by the invariant pairing. The trace is therefore 783.

These automorphisms commute. The triangle table puts every $p_j$ in the neutral space for $p_i$. The first rotation fixes $p_j$ and hence preserves its unique extra primary line. Its scalar on that line squares to one by the nonzero vacuum product and cubes to one by the order. It therefore fixes the entire second Potts algebra pointwise. This preserves every isotypic summand on which the second rotation acts by a scalar.

Take two rotations $g,h$. Since $22410<66150$, they generate **a group of order nine**. Its four cyclic subgroups are generated by $g,h,gh,gh^{-1}$. Averaging their traces on $B$ gives

$$
9\cdot22410=196884+4\cdot783+2\big(\operatorname{tr}_B(gh)+\operatorname{tr}_B(gh^{-1})\big).
$$

The last two traces sum to **837**. We show below that every order-three trace is 0, 54 or 783. The only possibility is $54+783$. All three rotations together still have rank two. Otherwise their common fixed dimension would be at most $(196884+26\cdot783)/27=8046$. The three vertices give different cyclic subgroups by the same fixed-dimension test. So it is precisely the fourth line that gives trace 54.

## Why 54 recovers the lattice

Here are details of the cyclic input. We use [the order-three pole calculation](../Notes/DefectTest.md#the-cyclic-input-at-three), including its treatment of the anomalous case. For an order-three automorphism $s$, write
$$
F(\tau)=\operatorname{tr}_V s q^{L_0-1},\qquad q=e^{2\pi i\tau}.
$$
Its transform by $S$ is the twisted character, with scalar one by [EMS, Proposition 5.5](https://arxiv.org/pdf/1507.08142#page=13) and [Möller’s positivity argument](https://arxiv.org/pdf/1803.03702#page=5). The function is invariant under $T$. The twisted weights are congruent modulo $1/3$, giving a scalar under $ST^3S^{-1}$. These transformations generate $\Gamma_0(3)$ up to sign. On a primitive first column $(a,3c)$ one can reduce $c$ modulo $a$, then $a$ modulo $3c$ using nearest remainders. This strictly reduces $|a|$ until $c=0$.

In type zero put $t=(\eta(\tau)/\eta(3\tau))^{12}=q^{-1}-12+54q+\cdots$. Its $S$ transform is $729q^{1/3}+\cdots$ by the eta transformation law. It has no zeros inside the upper half-plane. The twisted row either has no pole or has one state at weight $2/3$. Accordingly $F$ equals $t+12$ or $t+12+729/t$. The difference in each case is invariant, holomorphic at both cusps and zero at infinity.

The remaining possible type has one state at weight $8/9$. Compare $F$ with $E_4(3\tau)/\eta(3\tau)^8$. This has expansion $q^{-1}+O(q^2)$ at infinity. Its $S$ transform $E_4(\tau/3)/\eta(\tau/3)^8$ has the same pole $q^{-1/9}$ as the twisted character and the same multiplier under $T^3$. The cube of the difference is holomorphic on the compact modular curve and zero at infinity. This gives trace zero.

Thus trace 54 occurs in the case with no pole. The cyclic orbifold acquires 24 weight-one currents. For example, the constant term of $F|S$ is 12, and the two nonzero twists each contribute these 12 states. The reverse symmetry has no invariant current. Their Lie algebra is abelian by the [charge-24 dimension theorem](https://arxiv.org/abs/math/0203005), so the orbifold is the Leech lattice theory. The reverse order-three symmetry acts fixed-point-freely on its lattice space. It is conjugate to the standard lift, since any extra lattice character can be removed using surjectivity of $1-s$ on the character torus. Reversal gives Moonshine by the [order-three Leech construction](https://arxiv.org/pdf/1606.05961#page=3). This proves the proposed criterion.

## Where three independent symmetries come from

There is a direct source of them in this description. Take the fixed-point-free order-three Leech rotation $r$ and the fixed algebra $U=V_\Lambda^{\langle r\rangle}$. Characters of $\Lambda/(1-r)\Lambda$ give commuting lattice automorphisms centralizing $r$. This quotient has exponent three since $(1-r)(1-r^2)=3$, and order $3^{12}$ by the determinant. Its character group $H$ acts faithfully on $U$. A character nontrivial on a lattice vector acts nontrivially on the invariant orbit sum of its exponential.

These automorphisms preserve the three summands of the orbifold up to isomorphism. In the split cyclic square they preserve the ordinary axis pointwise on labels, since they preserve each original eigenspace. The other isotropic axis is then fixed pointwise by preservation of the pairing. Each automorphism thus lifts to the orbifold by [uniqueness of the cyclic extension](../Notes/Fifty-nine.md). Explicitly, comparison of the one-dimensional product maps gives a scalar two-cocycle, removable by rescaling a generator and its powers. The kernel over $U$ consists of the characters of the extension grading, a central group of order three in this lift group.

One cannot simply assume that the lifts commute or have order three. Their commutators define an alternating form on $H$ with values in that central kernel. Cubing a lift is well-defined on $H$ and linear, since the correction in the class-two cube formula is a third power of a commutator. Its kernel has dimension at least 11. In that kernel choose a nonzero vector and a second independent vector orthogonal to it for the commutator form. Their lifts commute and have order three. With the central generator they give **three independent commuting symmetries of order three**. If the proof used the earlier involution shortcut, one can use this same order-three model after identification.

## Two useful limits

**A single maximum.** A local maximum of $Q(u)=(u^2,u)$ on the real unit sphere at value $\sqrt{10}$ already gives one order-three symmetry. Its stress tensor has charge $4/5$. The second variation excludes energies above one off the stress line. In particular $7/5,13/8$ are absent. The seven remaining possibilities are separated by the [two-energy moments](MixedMaximum.md) of orders $0,1,2,3,4,5,7$ with the adjusted seventh polynomial. The node sum $217/120$ differs from the required $56/15$ for a degree-seven polynomial vanishing at all the nodes. This gives the first table above and the same extension argument. The [one-square test](PottsSquare.md) gives a necessary and sufficient condition for a triangle through this vertex. The usual average misses the threshold by a factor greater than eleven. The [root reconstruction and rotation argument](PottsRotations.md) now gives three independent commuting rotations and a perpendicular pair directly from this single local maximum, without needing a triangle.

**A gap above it.** If the global maximum exceeds $\sqrt{10}$, its charge is less than $4/5$. The [unitary list](TriangleAlgebra.md#1-from-critical-values-to-small-central-charges) leaves $1/2$ and $7/10$. At $7/10$ the first six moments on the six possible transverse energies force one state at $3/2$, violating the second-derivative bound. Thus the maximum must be 4 and there is an Ising vector. The [two-cusp calculation](SignedSpectra.md) also gives a gap below the Potts value. Every local maximum above $\sqrt{320/39}$ has value $\sqrt{10}$ or $4$. This still leaves the problem of proving a sufficiently large value from scratch.

## Reproduction and review

```sh
python3 -B Classical/AxisMoments/triangle_algebra.py
python3 -B Classical/AxisMoments/triangle_spectra.py
python3 -B Classical/AxisMoments/triangle_potts.py
```

For an independent review, the most useful places to start are the [exhaustion of the odd blocks](TriangleSpectra.md#seven-possible-odd-contributions), the [ten even possibilities](TriangleSpectra.md#ten-possible-even-contributions), and the passage from one primary state to an actual Potts extension. In particular, the argument must never assume that all three energy operators can be diagonalized together.

The scripts check the finite calculations with rational arithmetic. AI reviewers independently challenged the internal maximum, simultaneous block classification, trace counts, Potts extension and cyclic argument. All are classical research proposals awaiting human review. No originality or Lean verification is claimed for these deductions.

[Licenses and reuse](../../LICENSING.md)
