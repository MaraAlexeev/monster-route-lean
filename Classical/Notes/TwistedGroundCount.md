# The number of twisted ground states counts the lattice glue

[Overview](../ThreeIsingSigns.md) · [The bound without Ising signs](FirstTwist.md) · [Why three signs](ThreeSignProof.md) · [Why eight directions](EightDirections.md) · [Finite checks](three_signs.py)

**AI-generated classical proof proposal for expert review · 12 December 2026.** This is the main follow-up to the minimum argument. It gives a way to detect an extra sector coupled to the currents. It also gives a counterexample to dropping the energy hypothesis on the strength of tensor indecomposability alone.

## The result

Let $V$ be strongly rational, holomorphic, unitary, bosonic and of CFT type. Suppose its current space $H=V_1$ has dimension 24. Let the product $g$ of three real quasiprimary Ising signs be an involution reversing every current. Do **not** assume that the currents generate the full stress, that the Ising factors commute, or that $V$ is a lattice theory.

Write $C=\operatorname{Com}_V(H)$ for the fields commuting with the currents. The fields commuting with $C$ form a lattice theory $V_L$. We will see that $L$ contains an orthogonal sum $M=(\sqrt2 E_8)^3$, one copy from each sign.

Let $N$ denote the dimension of the lowest weight space of the **full** twisted module. The formula is

$$
h_g=\frac32,\qquad
N=\frac{4096}{\sqrt{|L^*/L|}}=[L:M].
$$

The last quantity is exactly the number of allowed cosets by which the three lattice pieces are joined. The half-integral ground states are counted before projection. They are absent from the integral orbifold. The orbifold has no currents.

In particular $N\le4096$. Equality holds exactly when the source is $V_\Lambda\otimes C$ with $\Lambda$ Leech and $C$ holomorphic. If the source admits no decomposition into two nontrivial strongly rational holomorphic tensor factors, the only equality case is $V_\Lambda$. Its inversion orbifold is Moonshine.

There is an indecomposable example with $N=2048$ below. It has the same 24 currents, the same three signs on them and the same ground energy. The multiplicity distinguishes it.

## 1. Locate the three signs

The current bracket vanishes since $g$ negates $H$. Thus $H$ is itself a Cartan subalgebra. Use the associated lattice theorem and its holomorphic specialization in [Möller and Rayhaun, Definition 2.12, Proposition 2.14](https://arxiv.org/pdf/2408.07117#page=18) and [§5.2](https://arxiv.org/pdf/2408.07117#page=44). With $D=L^*/L$, there is a full decomposition

$$
\operatorname{Com}_V(C)=V_L,\qquad
V=\bigoplus_{a\in D}V_{L+a}\otimes C_a .
$$

The $C_a$ form the complete list of distinct irreducible modules of the strongly rational $C$, each invertible under fusion. The label $0$ gives $C$ itself. The associated lattice has rank 24 and is rootless, since roots would supply nonabelian currents. Its stress is the Heisenberg stress $\omega_H$. Write $L^C_0$ for the energy of the complementary stress $\omega_C=\omega-\omega_H$.

**Zero complementary energy.** On the unitary space $V$, $L^C_0$ is nonnegative. One can check this on each finite ambient grade by lowering any eigenvector with positive Virasoro modes to a nonzero highest vector and applying the norm identity for $L^C_{-1}$. If $L^C_0 v=0$, that identity gives $L^C_{-1}v=0$. For $b\in C$ use

$$
[L^C_{-1},b_n]=-n b_{n-1}.
$$

Starting where $b_nv=0$ by truncation and descending to $n=1$ shows $b_jv=0$ for all $j\ge0$. Thus $\ker L^C_0=\operatorname{Com}_V(C)=V_L$. In particular all nonvacuum $C_a$ have strictly positive lowest weight, since they occur in the displayed decomposition. This step is needed to isolate the leading coefficient below.

From [the eight-current bound](ThreeSignProof.md#4-why-eight-current-directions), each sign must reverse exactly eight directions and these spaces are perpendicular. Each $e_i$ therefore uses the full trace $1/2$ on $H$, so

$$
(e_i,L^C_0e_i)=2(e_i,\omega_C)=0 .
$$

Hence $e_i\in V_L$. Each sign fixes $C$ pointwise and the product acts by inversion on lattice momenta. The [coefficient argument](EightDirections.md) gives the three perpendicular copies of $\sqrt2 E_8$. Their Ising factors commute. The lattice algebra and its adjoints here are the ones inherited from $V$ on the current Fock spaces. Equivalently choose unit vectors on opposite momentum lines with adjoint pairing one.

## 2. Read the glue from a trace

A nonzero momentum and its negative are exchanged, so **only momentum zero contributes** to the trace with $g$ inserted. This observation works even if a nonzero discriminant class is self-inverse. The zero momentum space is the oscillator vacuum module tensored with $C$. With characters shifted by their central charges and $\eta$ the Dedekind eta function,

$$
Z_{1,g}(\tau)=
\left(\frac{\eta(\tau)}{\eta(2\tau)}\right)^{24}
\operatorname{ch}_C(\tau).
$$

The vacuum row of the modular matrix of $C$ is constant $1/\sqrt{|D|}$. Indeed positivity was proved above, each simple current has quantum dimension one and the global dimension is $|D|$. See [Dong, Jiao and Xu, Lemma 4.2 and Propositions 4.5, 4.17](https://arxiv.org/pdf/1201.2738#page=14). The sign of the row is fixed by positivity at imaginary arguments.

Use [cyclic modular inversion, EMS §5](https://arxiv.org/pdf/1507.08142#page=13) and $\eta(-1/\tau)=\sqrt{-i\tau}\,\eta(\tau)$. This gives

$$
Z_{g,1}(\tau)=
\frac{2^{12}}{\sqrt{|D|}}
\left(\frac{\eta(\tau)}{\eta(\tau/2)}\right)^{24}
\sum_{a\in D}\operatorname{ch}_{C_a}(\tau).
$$

For clarity, the ordinary twisted modular covariance up to a nonzero scalar already determines the leading weight here. The eta ratio to the power 24 starts at $q^{1/2}$ with coefficient one. The sum starts at $q^{-(c-24)/24}$ with coefficient one. Thus $h_g=3/2$, giving positivity and type zero. The normalized cyclic law fixes the scalar to one, so $N=4096/\sqrt{|D|}$. No positive twisted weight is being inferred from an assumption that the orbifold has no currents.

Finally $|M^*/M|=2^{24}$ and $|D|=2^{24}/[L:M]^2$. This proves the claimed identity. At $N=4096$, the lattice is unimodular and hence Leech. There is only one summand, which proves the factorization. Conversely the Leech tensor product has exactly that count.

There is a stronger conclusion when $N$ is smaller. The first missing possibility below 4096 is already a factor of two smaller. In fact $L/M$ is a binary subspace of $M^*/M$, so $N$ is a power of two. The example below attains the next value.

## 3. An example in which the extra sector is coupled

Fix $M\subset\Lambda$ as above. Choose $\lambda\in M$ of squared length four and set

$$
A=\{v\in\Lambda:(v,\lambda)\in 2\mathbb Z\},\qquad C=V_\Lambda^+ .
$$

The vector $\lambda$ does not belong to $2\Lambda$ by the minimum norm. Unimodularity gives a $\mu\in\Lambda$ with $(\mu,\lambda)$ odd. Thus $A$ has index two in $\Lambda$. It contains $M$ since all pairings in $M$ are even.

The four classes in $A^*/A$ are represented by $0,\mu,\lambda/2,\mu+\lambda/2$. The quadratic form is half the squared length modulo one. Exactly $\lambda/2$ has nonzero value $1/2$. Thus the discriminant form is the split plane. The same holds for the four modules of the inversion-fixed algebra $C$, by [EMS, Theorem 5.13](https://arxiv.org/pdf/1507.08142#page=18). The two nonzero isotropic modules are the odd lattice part and the integral twisted part. The remaining module is the half-integral twisted part of lowest weight $3/2$.

Choose a matching of the two forms preserving the vacuum and the unique anisotropic class. It is also an anti-isometry because all values are zero or one half modulo one. Extend along its graph,

$$
V=\bigoplus_{a\in A^*/A} V_{A+a}\otimes C_a .
$$

This is a strongly rational holomorphic extension of central charge 48 by the graph construction in [Möller and Rayhaun, Remark 5.2](https://arxiv.org/pdf/2408.07117#page=44). The extension is unitary. Its summands are unitarizable by the lattice construction and [Dong and Lin, Theorem 4.14](https://arxiv.org/pdf/1308.2361#page=25) for inversion twists. Apply [Gui, Theorem 11.5](https://arxiv.org/pdf/2306.11856#page=64) to this simple-current extension.

Check weight one explicitly. Each nonzero isotropic pair has two positive integral weights and hence total at least two. The anisotropic pair has lowest weights $1/2$ and $3/2$. No added current occurs. The vacuum pair supplies just the 24 abelian currents of $V_A$. Their commutant is precisely $C$, since the momentum-zero oscillator vacuum occurs only in the trivial lattice sector.

Use the three usual real Ising vectors in the sublattice $M$. Their signs commute, reverse every current in the product, and fix $C$. The calculation above gives a current-free orbifold with

$$
N=[A:M]=[\Lambda:M]/2=2048 .
$$

**Why this source cannot factor.** In a nontrivial strongly rational holomorphic tensor decomposition, the smaller positive central charge would be 8, 16 or 24. The first two have nonabelian currents by [Dong and Mason, Theorems 1–3](https://arxiv.org/pdf/math/0203005#page=2). At $24+24$, one factor must be Leech and the other current-free. The full commutant of the currents would then be the other holomorphic factor. Here that commutant has four inequivalent simple modules. This is a contradiction. This argument concerns the source. It does not assert that its orbifold is tensor indecomposable.

## 4. What the extra count buys

We can replace the assumption that the currents account for all the stress by three tests in the setting of [the sign problem](ThreeSignProof.md). Use three signs, reach the maximum of 24 reversed currents and reach the maximum of 4096 twisted ground states. Then the active factor is exactly the Leech theory. Its orbifold is Moonshine. Tensor indecomposability rules out a further independent factor.

The count is a proposed mathematical observable. Its interpretation as the number of glue classes follows from modular inversion and the associated lattice, without a law of physics requiring that number to be maximal. The example shows why this last distinction matters.
