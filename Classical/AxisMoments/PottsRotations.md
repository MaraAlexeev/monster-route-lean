# One Potts maximum forces three commuting rotations

[Classical investigation](README.md) · [The cubic](PottsCubic.md) · [Root reconstruction](RootExtraction.md) · [Checks](root_counts.py)

**Proposed theorem for human review · 12 December 2026.** Let $V$ be a strongly rational holomorphic vertex operator algebra of CFT type at central charge 24, with $V_1=0$ and a compact real form with positive invariant inner product. Normalize the vacuum to have norm one. On the real weight-two space let $xy=x_{(1)}y$.

Suppose the cubic $(x^2,x)$ on the unit sphere has **one local maximum of value $\sqrt{10}$**. Then $V$ has three independent commuting automorphisms of order three. We also obtain two perpendicular Ising vectors and hence Moonshine by [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10). This route is independent of the [order-three recognition argument](../Notes/DefectTest.md).

**The first maximum is still an assumption.** The proof removes the need to find a second compatible direction, or even to assume that the smaller cubic has a root. It leaves open whether the original hypotheses alone force Moonshine.

## Where the extra symmetries come from

One maximum initially gives one rotation. Its action separates the 196,884-dimensional multiplication table into smaller pieces. In one piece, 783 complex coordinates suffice. Multiplication there defines an ordinary cubic with particularly restrictive identities.

The main step is to recover a finite set of directions from that small cubic. We construct matrices whose eigenvalues give the coordinates of the directions. The matrices have to commute because of a symmetry in five indices. The exact count comes from the number of independent quadratic monomials in 783 variables,

$$
 \frac{783\cdot784}{2}=306936 .
$$

Each direction gives three vectors, and each vector gives a sign change on the original theory. Two such sign changes can generate a rotation. With so many directions and so few possible angles, there must be two pairs that give independent rotations commuting with each other and with the first.

## The mathematical inputs

1. The [single maximum calculation](TriangleToMoonshine.md#two-useful-limits) gives a real stress $p$ of charge $4/5$, its extra weight-three primary and a rotation $g$ of order three. The stress is $2x/\sqrt{10}$ for the maximizing unit vector $x$. The calculation uses the spectra in weights two and three. The extra field supplies the three-state Potts algebra.
2. In the energy-$2/3$ space for $p$, take the $g$-eigenspace $S$ for one primitive cube root of unity. It has dimension 783. The [mixed commutator and trace argument](PottsCubic.md) gives the product $u\ast v=\tfrac32\overline{uv}$ and a symmetric cubic satisfying the [matrix identities](RootLaw.md#conventions-and-claim).
3. [Root reconstruction](RootExtraction.md) gives exactly 306,936 rays. Each consists of three solutions of $\|r\|=3$ and $r\ast r=10r$. The argument uses a comparison with [Höhn's Conway–Parker calculation](https://arxiv.org/pdf/2609.33331#page=26). There is also a [direct integer check](root_graphs.py) of the identities used in the comparison. We do not assume that the two cubics are isomorphic.
4. The [Ising construction](PottsRoots.md#from-a-complex-vector-to-a-real-one) gives a real Ising vector $e_r$ for each of the 920,808 solutions. Its [Miyamoto sign](https://arxiv.org/pdf/1311.2829#page=2) $\tau_r$ fixes $p$, inverts $g$ and acts on the real part of $S+\bar S$ by the [explicit formula](PottsRoots.md#why-the-extra-symmetry-acts-by-the-root-formula)

$$
 \rho_r(z)=r\ast z-\langle r,z\rangle r,\qquad \langle r,z\rangle=z^\dagger r .
$$

In particular $\tau_r(e_s)=e_{\rho_r(s)}$. Indeed $\tau_r$ preserves the real subalgebra used in the [bijection](PottsRoots.md#a-moving-ising-vector-forces-the-endpoint), and its effect on the moving component gives the indicated label. The rotation $g$ multiplies each label by the same primitive cube root, so fixes every ray.

## Four roots suffice

From the [pair calculation](RootLaw.md#pairs-of-rays), distinct rays have inner products zero or cube roots of unity. Choose one representative per ray. For any root $r$ the [moment formulas](RootLaw.md#the-fourth-moment-of-the-known-family), now established also for the recovered family, give

$$
 \sum_t|\langle r,t\rangle|^2=3528\cdot9=31752 .
$$

The diagonal contributes 81. Thus precisely 31,671 other rays have nonzero inner product with $r$. Choose an orthogonal ray represented by $s$.

Count rays having nonzero inner product with both $r$ and $s$. Neither $r$ nor $s$ contributes. Since $\|r\ast s\|^2=9$, formula (3) of the moment calculation gives

$$
 \sum_t |\langle r,t\rangle|^2\,|\langle s,t\rangle|^2
   =36\left(81+0+9\right)=3240 .
$$

Normalize those representatives by $\langle r,t\rangle=1$. Separate them according to the three possible values of $\langle s,t\rangle$. One class contains at least 1,080 representatives.

Every representative in this class is fixed by $\rho_r$. Since $\rho_r$ is antiunitary, their pairwise inner products are real. If none were orthogonal, every off-diagonal entry of their Gram matrix would be 1. Such a matrix is $8I$ plus the all-ones matrix and has full rank. This is impossible in dimension 783. So there are two orthogonal representatives $u,v$ in the class. Multiply $s$ by a cube root of unity to make both its pairings equal to 1. We have proved

$$
 r\perp s,\qquad u\perp v,\qquad
 \langle r,u\rangle=\langle r,v\rangle=
 \langle s,u\rangle=\langle s,v\rangle=1.
$$

## From four signs to three rotations

For inner product 1 each root map fixes the other vector. Since conjugating an Ising sign sends it to the sign of the image axis, every sign from the first pair commutes with every sign from the second pair **on the entire vertex algebra**.

For $r\perp s$ the product $t=r\ast s$ is a third root perpendicular to both, and $\rho_r(s)=\rho_s(r)=t$. Hence

$$
 \tau_r\tau_s\tau_r=\tau_t=\tau_s\tau_r\tau_s .
$$

This proves $(\tau_r\tau_s)^3=1$ on the entire algebra. The action on the three rays of $r,s,t$ is a three-cycle, so the order is exactly three. The same holds for $u,v$.

The required three automorphisms are

$$
 \boxed{\quad g,\qquad \tau_r\tau_s,\qquad \tau_u\tau_v.\quad}
$$

Each product commutes with $g$ since its two factors invert $g$. The two products commute by the cross pairings. In any relation, apply the action on the ray of $r$ to see that the exponent of the first product vanishes modulo three. Use the ray of $u$ for the second product. The remaining power of $g$ must be trivial too. This proves independence.

## A direct identification by two perpendicular Ising vectors

There is also a way to finish using only [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10) after the Ising construction. It uses three roots with all three pairings 1. To find them, start with any $r$ and normalize the 31,671 neighbors as above. They cannot all be mutually orthogonal in 783 dimensions. Two have nonzero pairing, which is 1 because $\rho_r$ fixes both.

In fact **more than 1,566 rays** would suffice here. With $m$ rays, the Gram matrix has rank at most 783, trace $9m$ and squared Hilbert–Schmidt norm $81m$ plus the number of ordered nonorthogonal pairs of distinct rays. Cauchy–Schwarz gives average degree at least $81(m/783-1)$. For $m>1566$ one vector has more than 81 neighbors. Orthogonality among them would violate Bessel's inequality against this vector.

Write the three roots as $3x,3y,3z$ with $x,y,z$ unit. Denote the corresponding Ising vectors by $E,F,G$. Each fixes the other two under its Miyamoto sign. For every pair,

$$
 (E,F)=1/32,\qquad (p,E)=1/16,\qquad (p,EF)=1/32 .
$$

For detail, $|\langle x,y\rangle|=1/9$ and $3x\ast 3y=3x+3y$, so $\|x\ast y\|^2=20/81$. The [mixed identity](PottsCubic.md#the-mixed-identity) gives $(c_x,c_y)=4/27+4/81$ for $c_x=x\bar x-5p/3$. Substitute in [formula (2)](PottsRoots.md#from-a-complex-vector-to-a-real-one). The last pairing follows by computing $(pE,F)$ in energies $2,0,2/3$.

On the subalgebra fixed by the Ising sign of $E$, the [second Ising sign $\sigma_E$](https://arxiv.org/pdf/1705.09022#page=10) negates energy $1/2$ in weight two. It acts there by

$$
 \sigma_E a=a-4Ea+32(E,a)E .
$$

Thus $Z=\sigma_E F=\sigma_F E=E+F-4EF$ is an Ising vector. Since $(p,Z)=0$, we have $(pZ,Z)=(p,Z^2)=0$, hence $pZ=0$ by positivity. So $Z\in C$. Moreover $E(F-Z)=(F-Z)/2$, and similarly with $E,F$ interchanged. Subtract to get $Z(E-F)=(E-F)/2$.

Multiplication $M_Z$ by $Z$ preserves $S$ and gives $x-y$ energy $1/2$ by projection. This space of energy $1/2$ in $S$ is exactly one-dimensional. Indeed the [trace calculation on the complement](PottsCubic.md#a-trace-determines-the-constant) gives

$$
 \operatorname{tr}_S M_Z=783\cdot\tfrac{10}{87}\cdot\tfrac14=\tfrac{45}2,\qquad
 \operatorname{tr}_S M_Z^2=
 4\left(\tfrac14-\tfrac5{928}\right)
 +783\left(\tfrac{10}{87}\right)^2\frac1{16}=\tfrac{13}8 .
$$

Here $5/928$ is the squared projection of $Z$ onto $\omega-p$. The only energies on $S$ are $0,1/16,1/2$, since the line of $Z$ is perpendicular to $S$. The traces give multiplicities 430, 352 and 1 respectively.

Now $z\perp x-y$. Thus

$$
 0\le b=(Z,G)=\tfrac9{64}\langle M_Z z,z\rangle\le9/1024.
$$

The sign of $G$ fixes $Z$ since it fixes $E,F$. Therefore $\sigma_G Z$ is an Ising vector. Its overlap with $Z$ is $1/4-8b+32b^2>1/12$. The [elementary overlap bound](PottsRoots.md#a-moving-ising-vector-forces-the-endpoint) forces $\sigma_G Z=Z$. This gives $b=0$ in the displayed range. Indeed positivity now gives $L^Z_0G=0$, and $\|L^Z_{-1}G\|^2=2(G,L^Z_0G)=0$ since $V_1=0$. The two Virasoro algebras commute. The perpendicular Ising vectors $Z,G$ identify $V$ with Moonshine by the cited theorem.

## What remains

It would suffice to force one local maximum of the specified height, even if there were higher maxima elsewhere. A **global** maximum at exactly $\sqrt{10}$ is impossible by the construction itself. It would produce Ising vectors, giving the larger value 4. The possibility of a theory with no such local maximum remains open.

Independent AI reviews and exact arithmetic checks support this classical argument. Human review is still needed, particularly for the [mode calculation](PottsCubic.md#the-mixed-identity), the [transfer of the six-vertex identities](RootExtraction.md#what-small-diagrams-determine), and the [five-slot argument](RootExtraction.md#five-symmetric-slots-give-commutativity). The earlier Lean theorem in this repository does not certify these steps.

[Licenses and reuse](../../LICENSING.md)
