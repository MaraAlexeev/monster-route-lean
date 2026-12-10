# One periodic part of the energy

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Scope and independent checks (additional notebook, AttackLocalConditions.md) · Main question (additional notebook, StartingQuestion.md)

Split the energy of a complete chiral theory into two commuting parts. Let just the first part evolve. Can this evolution be periodic even though the first part supports infinitely many different primary excitations of its own? How sparsely can those excitations occur?

There is a natural intermediate case between finitely many primaries and a positive average number per energy level. Ask for infinitely many primaries with **zero average number per level**. Count multiplicities. Allow any period.

**Proposed minimum theorem.** Among nontrivial unitary strongly rational holomorphic vertex operator algebras with finite conformal symmetry, impose this condition on just one part of the energy. The least possible total central charge is 24. At the minimum the only theory up to isomorphism is Moonshine, and its full conformal group is the Monster.

Neither the total charge, the charge of the part, its period, nor a type of field to be found occurs in the question. Periodicity here is a condition on a Hamiltonian. Its evolution need not preserve products.

The main implication below is more local. **At 24, any such part itself contains the even oscillator of a line, with exactly the given stress.** This avoids the polyhedral cases, including the regularity question for the icosahedron, in the single-vector argument (additional notebook, Classical.md). It uses that argument's even-oscillator recognition step and the square-module correspondence. The condition is stronger than simply having a charge-one stress.

## Exact test

Use a splitting of the conformal vector as a sum of two commuting nonzero real Virasoro stresses. Denote the two Virasoro actions by $`L,K`$, the first charge by $`c`$, and the total by $`C`$. Reality is with respect to the unitary conjugation. Strong rationality includes simplicity, CFT type, self-contragredience, rationality and $`C_2`$-cofiniteness. Holomorphic means that the theory is its only simple ordinary module.

Require $`\exp(2\pi iD L_0)=1`$ on the whole theory for some positive integer $`D`$. Count only the first part's own primaries,


```math
p_n=\dim\{v\in V_n: K_0v=0,\quad L_jv=0\ \text{for all }j>0\},
 \qquad P(N)=\sum_{0\le n\le N}p_n.
```


The test is


```math
P(N)\longrightarrow\infty,\qquad P(N)/N\longrightarrow0.
```


Removing descendants matters. Even the vacuum by itself has many descendants. Requiring zero complementary energy matters too. Otherwise one counts excitations from the rest of the theory.

Unitarity makes both energies nonnegative by lowering to highest vectors and testing the norm of translation there. The space $`A=\ker K_0`$ is a unitary subalgebra with stress $`L`$. Indeed $`K_j`$ kills it for $`j\ge-1`$, including translation by the same norm test. The mode commutator then gives closure. On this space $`L_0`$ is the ambient grading. Restriction to Virasoro splits into irreducibles by orthogonal complements in successively higher grades.

## A modular obstruction above charge one

Below one the unitary Virasoro list has only finitely many highest weights at a fixed charge. Each occurs in a finite-dimensional ambient grade in $`A`$. This contradicts divergence. The [unitary restrictions](https://arxiv.org/abs/1012.6003) and [Kac determinant and characters](https://academicweb.nd.edu/~pmnev/f22/CFT_book.pdf#page=246) also give the character formulas used below.

Write $`\chi(\tau)=\operatorname{tr}_A q^{L_0-c/24}`$ for $`q=e^{2\pi i\tau}`$. The key observation is that


```math
\chi(-1/(\tau+D))=e^{-2\pi iDc/24}\chi(-1/\tau).                  \tag{1}
```


There is no rationality assumption on $`A`$. To see (1), let $`Z(\tau,\sigma)`$ be the whole trace with separate temperatures for $`L,K`$ and the usual separate charge shifts. By [Krauel–Miyamoto, Theorem 1](https://arxiv.org/pdf/1501.00124), simultaneous inversion fixes $`Z`$. Use the last clause of their theorem on the vacuum, which is killed by the required positive modes, as in the two-temperature proof (additional notebook, Classical.md). Both energies are nonnegative, giving normal convergence by the ordinary trace. The holomorphic scalar is one by evaluating at the fixed point. Hence


```math
\lim_{T\to\infty} e^{-2\pi T(C-c)/24}Z(\tau,i/T)=\chi(-1/\tau).
```


After inversion this is dominated convergence onto $`K_0=0`$. Before inversion a shift by $`D`$ in $`\tau`$ gives precisely the phase in (1).

Suppose $`c>1`$. Put $`a=(c-1)/24>0`$ and $`F(\tau)=\eta(\tau)\chi(-1/\tau)`$. Positive highest weights have unrestricted Virasoro descendants here. The vacuum loses the translation submodule. Thus


```math
F(\tau)=(-i\tau)^{-1/2} e^{2\pi i a/\tau}
 \left(1-e^{-2\pi i/\tau}+\sum_{n>0}p_n e^{-2\pi i n/\tau}\right).
```


At $`\tau=iy`$, $`y\downarrow0`$, this grows as $`y^{-1/2}\exp(2\pi a/y)`$. At $`D+iy`$ the exponential prefactor stays bounded and the sum is $`O(1/y)`$ by partial summation from $`P(N)=O(N)`$, since $`\Im(-1/(D+iy))\asymp y`$. But (1) and eta translation give **equal absolute values**. This contradiction forces $`c=1`$.

In particular the obstruction above one works with *any* polynomial upper bound on the number of primaries.

## Why a square must occur

Here one can use the general square-primary argument, §3 (additional notebook, Classical.md). There is also a short proof from the period alone that makes the role of the missing current explicit.

We now assume $`V_1=0`$, as will hold at the minimum. At charge one, a primary of integral weight $`n`$ contributes $`q^n`$ after multiplying its shifted character by $`\eta`$, with a subtraction $`q^{(j+1)^2}`$ exactly when $`n=j^2`$. Include the vacuum at $`j=0`$. Write $`b_n`$ for the resulting signed coefficients. Thus


```math
b_1=-1,\qquad b_{j^2}=p_{j^2}-p_{(j-1)^2}\quad(j>0),
```


and all nonsquare coefficients are nonnegative.

Place the coefficient $`b_n`$ equally at $`\pm\sqrt{2n}`$, combining at zero, to obtain an even tempered measure $`\mu`$. Use $`g_\tau(x)=e^{\pi i\tau x^2}`$ and Fourier kernel $`e^{-2\pi ixy}`$. Gaussian transformation and eta inversion give $`\widehat\mu(g_\tau)=F(\tau)`$. At $`c=1`$, (1) makes $`F`$ periodic with period $`D`$. Consequently


```math
(e^{\pi i D x^2}-1)\widehat\mu=0 .
```


Indeed the Gaussian tests determine an even tempered distribution by differentiating at $`i`$ and using density of even Hermite functions.

The multiplier has simple zeros at $`\pm\sqrt{2k/D}`$ for positive integers $`k`$, and a double zero at zero. Hence $`\widehat\mu`$ consists of point masses there. Evenness excludes a derivative at zero. Their absolute weights grow at most polynomially in location. Test with smooth unit-height bumps scaled to width proportional to $`(1+|x|)^{-1}`$ to isolate the atoms and use temperedness. The number of atoms is also polynomial.

Convolve $`\mu`$ with a nonnegative smooth bump supported in a sufficiently small interval around zero and positive there. The value at $`\sqrt2`$ is negative. The convolution is an absolutely uniformly convergent trigonometric series, by rapid decay on the Fourier side. Its samples at $`j\sqrt2`$ therefore return arbitrarily close to the first sample at arbitrarily large integers $`j`$. Truncate uniformly and use simultaneous recurrence of finitely many phases on a torus. With support narrower than half the square spacing, negativity there requires $`b_{j^2}<0`$. In particular some positive square primary occurs.

## The count identifies a line

Choose a nonzero real such primary. The algebra it generates with the stress is simple by unitarity. It lies in the sum of square-weight Virasoro modules. Indeed projections of products to the irreducible summands are intertwiners, since translation on the zero-complement algebra is intrinsic. For two square modules the only integral outputs are again square modules by [Carpi–Gaudio–Giorgetti, (17)](https://arxiv.org/pdf/2609.00347#page=33). Thus the required sum is closed. This step concerns the generated algebra only. Use the square-module extension correspondence in [Xu, §§2–4](https://arxiv.org/pdf/2609.29489) or the discrete-series case in [Carpi–Gaudio–Giorgetti, Theorem 5.6](https://arxiv.org/pdf/2609.00347). The correspondence identifies this algebra with $`V_{A_1}^H`$ for a proper reductive subgroup of $`SO_3(\mathbb C)`$. The spin-$`j`$ invariant dimension counts its weight-$`j^2`$ primaries. See also the explanation of this step, §4 (additional notebook, Classical.md). Only the correspondence for square modules is used here.

For a finite subgroup, conjugate into the compact rotations. Every fixed nonidentity rotation of angle $`\theta`$ has spin character $`\sin((j+1/2)\theta)/\sin(\theta/2)`$, bounded independently of $`j`$. The identity contributes $`2j+1`$. Averaging and summing therefore gives


```math
P(N)\ \ge\ \frac{(1+\lfloor\sqrt N\rfloor)^2}{|H|}+O_H(\sqrt N).
```


This contradicts the zero average. A proper positive-dimensional reductive subgroup has torus identity component, so lies in its normalizer. The torus alone would leave a current. Thus the subgroup is its normalizer. Its fixed algebra is precisely the rank-one even Heisenberg algebra $`M(1)^+`$, since the torus retains zero momentum and the reflection retains even parity. The identification respects the real form by the finite-normalizer argument of §4 (additional notebook, Classical.md). In particular the specified part contains this even oscillator with complementary energy zero.

The same proof works if $`P(N)`$ has polynomial growth, diverges and merely has $`\liminf P(N)/N=0`$. Once a line is recovered, one always has $`P(N)\ge1+\lfloor\sqrt N/2\rfloor`$ from its even spins.

## Minimum and attainment

Holomorphic modularity forces $`8\mid C`$. At 8 and 16 the theories are lattice theories with continuous symmetries. At 24 any nonzero current algebra gives continuous symmetries too, by the lattice or semisimple alternatives of [Dong–Mason](https://arxiv.org/pdf/math/0203005). Thus at the first possible charge, $`V_1=0`$ as used above.

Apply even-oscillator recognition, §§1–2 (additional notebook, Classical.md). In brief, changing the sign of the half-mode sectors gives an involution. Modular inversion with even oscillator insertions moves the vacuum contribution to weight one, with positive half-integral twist spectrum. The integral orbifold therefore has currents. All are reversed by the dual sign, so commute. Dong–Mason identifies the neighbor with the Leech lattice theory and reversal with a lift of inversion. Returning gives Moonshine. The full group identification uses FLM and [Höhn–Seysen](https://arxiv.org/abs/2508.01037).

For attainment take a shortest lattice vector $`\alpha`$ in the Leech lattice, of squared length four, and the oscillator stress along its line. The other 23 directions give the complementary stress. In the untwisted sector the partial energies belong to $`\frac18\mathbb Z`$ since the momentum contribution from $`\beta`$ is $`(\alpha,\beta)^2/8`$. In the twisted sector they belong to $`1/16+\frac12\mathbb Z`$. Thus $`D=16`$ works. Complementary energy there is at least $`23/16`$. In the untwisted sector complementary energy zero requires momentum on the chosen line and no transverse oscillators. The line lattice is $`\mathbb Z\alpha`$ by minimality.

The zero-momentum even oscillator contributes one primary at each $`(2j)^2`$ for $`j\ge0`$, by the charge-one spin decomposition. Each pair $`\pm k\alpha`$ for $`k>0`$ contributes one Fock space of bottom $`2k^2`$. This is a nonsquare integer and therefore a single irreducible Virasoro module by its character. These two lists never meet. Exactly


```math
P(N)=1+\lfloor\sqrt N/2\rfloor+\lfloor\sqrt{N/2}\rfloor.
```


This verifies both limits. In fact one may demand that every primary energy occur at most once alongside the two limits.

## What the period controls

There is a stronger version if exact periodicity seems restrictive. Replace it by the condition that the fractional parts of the partial energies on the whole algebra **miss an open arc** of the circle. The same conclusion holds, using the general square-primary proof in §3 (additional notebook, Classical.md) in place of the periodic proof above.

Here is why. Suppose $`c>1`$ and $`P(N)`$ grows at most polynomially. At $`\tau=iy`$, $`\sigma=i/T`$ weight all states by the positive trace defining $`Z`$, normalized to mass one. For an integer $`k\ne0`$ the Fourier moment of the fractional $`L_0`$ energy is the ratio $`Z(k+iy,i/T)/Z(iy,i/T)`$ times a phase. Let $`T\to\infty`$ first. Its absolute value tends to $`|F(k+iy)/F(iy)|`$ by the same inversion limit and eta translation. Now let $`y\downarrow0`$. The cusp estimate gives zero for every such $`k`$. These sequential limits give uniform measure on the circle by approximation by trigonometric polynomials. A continuous nonnegative test supported inside a missing open arc contradicts this. This proves a distribution statement even without assuming a gap.

## Limits

The proof needs extra information about one splitting. Even within Moonshine, two perpendicular oscillator lines together give a periodic part when taken on perpendicular rational lattice directions, but its charge is two, so its own primary count cannot be polynomially bounded. A generic single irrational line has dense phases. For example arrange $`(\beta,h)^2/2`$ irrational for a lattice vector $`\beta`$ and a unit direction $`h`$, then use the momenta $`k\beta`$ and equidistribution of irrational quadratic sequences. Periodicity and sparsity test different properties.

The first missing implication for the unrestricted problem is existence. Finite conformal symmetry alone has not supplied a part with this combination of primary counts and a phase gap. The minimum statement is a recognition result in a specified class. It relies on the cited literature, including recent preprints, and on the private even-oscillator proof. Independent human verification remains open.
