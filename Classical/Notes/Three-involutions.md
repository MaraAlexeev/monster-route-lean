# Three switches and the Monster

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

*Private classical argument for expert review · 9 December 2026*

Imagine a theory with no currents and three independent symmetries that can each be switched on or off. Suppose the switches commute. There are seven nonidentity settings. The claim is that **at least one of the seven recovers the Leech lattice**. No one has to specify which one.

The reason is a small piece of binary geometry. A switch that fails to produce the lattice supplies a single state of weight one half. If all seven fail, the product law for these states would give a quadratic form on three binary coordinates taking the value one at all seven nonzero points. Such a form cannot exist.

## Precise statement

Throughout, $`V`$ is a strongly rational holomorphic complex vertex operator algebra of CFT type with central charge 24 and $`V_1=0`$. Write $`B=V_2`$. An involution means an automorphism of the whole theory of exact order two.

**Proposed theorem.** Under those hypotheses the following are equivalent.

1. $`V`$ is the Moonshine algebra.
2. Its automorphism group contains $`C_2^3`$.
3. Some involution has trace 276 on $`B`$.
4. $`V`$ contains two commuting Ising factors.

The main implication here is **2 implies 3**. It prescribes neither the trace nor any field inside $`V`$. The [two-Ising argument](Two-Ising-vectors.md) gives 4 implies 1 and explains simplicity. The single-trace argument (additional notebook, Trace-276.html) gives 3 implies 1. The known Leech inversion extension has all the stated features. Below we prove the involution calculation in the stronger form needed here and exhibit a much larger group of switches in the example.

This is a private proposal. Independent AI checks have addressed the main steps. Human verification and priority remain open. The unconditional existence of any of these structures in an arbitrary $`V`$ is still the central problem.

## First fact. An involution gives currents or one half-weight state

There are just two possibilities. The entries refer to the **whole twisted module**.

| Trace on $`B`$ | Lowest weight | Dimension at weight $`1/2`$ | Dimension at weight 1 |
|---:|---:|---:|---:|
| 276 | 1 | 0 | 24 |
| 4372 | $`1/2`$ | 1 | 0 |

In the first case take the cyclic orbifold. The reverse sign negates all its currents since the common fixed algebra has none. Their bracket is even, hence zero. A nonzero abelian current algebra forces Leech by [Dong and Mason](https://arxiv.org/abs/math/0203005). Negation of all currents lifts lattice inversion, uniquely up to conjugacy by lattice characters. Reversal gives Moonshine with its grading sign by [cyclic orbifold theory](https://arxiv.org/pdf/1507.08142#page=20).

Here is a direct derivation of the table. Write $`F`$ for the ordinary twining trace including the factor $`q^{-1}`$, where $`q=\exp(2\pi i\tau)`$. Its transform $`F(-1/\tau)`$ is exactly the twisted character. The scalar is one by [van Ekeren, Möller and Scheithauer (EMS), Proposition 5.5](https://arxiv.org/pdf/1507.08142), as explained in [Möller, proof of Theorem 1.4](https://arxiv.org/pdf/1803.03702#page=5). That theorem also gives lowest weight at least zero and dimension one if the ground weight is zero. These inputs precede the strict positivity needed for orbifold extension.

Use the two functions from the single-trace calculation (additional notebook, Trace-276.html),


```math
t=\Delta(\tau)/\Delta(2\tau),\qquad K^2=1+64/t,\qquad K(i\infty)=1 .
```


Here $`t`$ is a coordinate on $`X_0(2)`$ and $`K`$ has the nontrivial sign trivial on translation. At infinity


```math
t=q^{-1}-24+276q+\cdots,\qquad K=1+32q+256q^2+\cdots.
```


After inversion, with $`s=q^{1/2}`$, the new expansion of $`t`$ is


```math
4096s(1+24s+300s^2+\cdots).
```

If $`F`$ has the nontrivial sign, $`F/K`$ is invariant with at most simple poles at the two cusps. In the interior its square can have at worst a simple pole, since $`K^2`$ has only a simple zero. A meromorphic square cannot have a simple pole. Matching the pole and zero constant term at infinity gives


```math
F=K(t-8+D/t).
```


After inversion the coefficients of $`s^{-3/2}`$ and $`s^{-1/2}`$ have the same positive prefactor times $`D`$ and $`-4D-32768`$, respectively. The square root is positive on the imaginary axis. Nonnegativity of both is impossible.

For the trivial sign the pole bounds and the first two coefficients at infinity give


```math
F=t+24+\frac{4096a}{t}+\frac{4096^2 b}{t^2}.
```


At the other cusp the coefficients of $`s^{-2},s^{-1},1`$ are


```math
b,\quad a-48b,\quad 24-24a+1128b.
```


These are dimensions. Thus $`b=0`$ or $`1`$, and $`48b\le a\le1+47b`$. If $`b=1`$ then $`a=48`$. In that case $`F`$ and the ordinary untwined character have identical principal parts at both cusps. Their difference is holomorphic on the compact curve and has zero constant at infinity. Equality in every grade would make the involution the identity. Thus $`b=0`$, and $`a=0`$ or $`1`$. The coefficient of $`q`$ at infinity is $`276+4096a`$, proving the table.

This argument avoids assuming a list of traces. For the surrounding replicability results compare [Carnahan, Komuro and Urano](https://arxiv.org/abs/1712.10160). No priority claim is made for the dichotomy.

## Second fact. Seven half-weight lines cannot coexist

Suppose an elementary abelian group $`E`$ acts faithfully and every nonidentity element has trace 4372. Set $`U=V^E`$. Consider all the simple $`U`$-modules together. We need three properties.

* Their fusion labels form a binary vector space $`D`$ with a nondegenerate quadratic form $`q_D`$ given by **twice** the conformal weight modulo two. Write $`b_D`$ for its polar form.
* There is one vacuum, no weight-one space anywhere, and exactly $`|E|-1`$ distinct labels with a half-weight state. Each such space is one-dimensional. Call these labels marked.
* For each marked label $`x`$, its half-weight field $`\psi`$ acts between labels $`y`$ and $`x+y`$. Appropriate pairs of modes have anticommutator a nonzero scalar on the whole module of label $`y`$.

The precise inputs for these properties follow below. First see what they imply. Take two different marks $`x,y`$, and apply the modes of $`\psi`$ to the half-weight line of $`y`$.

**If $`b_D(x,y)=0`$**, the physical modes with indices $`1/2`$ and $`-1/2`$ land in weights zero and one of the module $`x+y`$. Both spaces vanish. The label is nonzero, so even the vacuum is unavailable. Both modes kill the line. This contradicts their nonzero scalar anticommutator.

**If $`b_D(x,y)=1`$**, the physical zero mode is available. Its square is a nonzero scalar. It therefore takes the line to a nonzero half-weight state in $`x+y`$.

Thus every distinct pair of marks has polar pairing one, and its sum is marked. Adjoin zero. The resulting set is a vector space and $`q_D`$ is one everywhere off zero. It has dimension at most two. Indeed for independent $`x,y,w`$ the pairing of $`x+y`$ with $`w`$ would be both one and $`1+1=0`$.

<!-- BINARY -->

The set has size $`|E|`$. Consequently $`|E|\le4`$. This contradicts the existence of three independent commuting involutions all of trace 4372. At least one must have trace 276. $`\square`$

### Why the three properties hold

**The labels.** Fixed regularity follows from [Carnahan and Miyamoto](https://arxiv.org/abs/1603.05645). For each $`g\in E`$ the unique $`g`$-twisted module is stable under $`E`$. Implementers are determined up to scalars and preserve the one-dimensional ground line, including in the vacuum case. Normalize them to fix that line pointwise. Uniqueness makes this an honest action. The multiplicity spaces for the ordinary characters of $`E`$ are precisely the simple $`U`$-modules, with no duplication between different twists or characters, by [Dong, Ren and Xu, Theorems 3.1–3.3](https://arxiv.org/pdf/1507.03306#page=10). The weight assertions now follow from the table. Every nonvacuum simple has positive bottom weight.

The twisted module has quantum dimension one relative to $`V`$ by normalized inversion and strict positivity. Equivalently use the holomorphic case of the dimension argument in [Dong, Ren and Xu, §5](https://arxiv.org/pdf/1507.03306#page=22). With the stabilizer all of $`E`$ and every character one-dimensional, their Theorem 4.4 gives quantum dimension one for each constituent over $`U`$. Positivity makes these simple currents. It is the ground-line normalization that allows the cyclic argument to work for this larger group.

Thus fusion gives a finite abelian group $`D`$ with nondegenerate conformal-weight pairing by EMS §3. All weights are in $`\frac12\mathbb Z`$. The pairing modulo one therefore takes values in $`\{0,1/2\}`$, so twice any label pairs trivially with every label. Nondegeneracy gives $`2D=0`$. This proves the binary assertion without choosing a splitting or presuming that labels from different rows add in any particular coordinates.

**The modes.** Use the abelian intertwining algebra of [EMS, Theorem 4.1 and the identity on p. 9](https://arxiv.org/pdf/1507.08142#page=9). Choose nonzero fusion maps. A half-weight vector in label $`x`$ is primary and pairs nontrivially with itself under contragredience. Indeed $`-x=x`$, the graded pairing is perfect, and its bottom is a line. Testing the adjoint intertwiner against the vacuum gives a nonzero simple pole in its self-product. Higher poles vanish by weight. Normalize the simple pole to the vacuum.

For clarity use VOA mode indices, writing the field as $`\sum_m\psi_m u^{-m-1}`$. A physical index is $`m+1/2`$. On label $`y`$ put $`\delta=b_D(x,y)/2`$. Then $`m\in\delta+\mathbb Z`$. In the abelian Jacobi identity for labels $`(x,x,y)`$ the self-pairing exponent is zero and the exchange factor is $`\Omega(x,x)=-1`$. The two associator factors in that exchange factor cancel. Take the residue in the iterate variable first. Only the simple pole contributes, leaving the shifted delta series times the nonzero associator $`F_{\mathrm{ass}}(x,x,y)`$. Reading the two remaining coefficients gives


```math
\psi_m\psi_n+\psi_n\psi_m
 =F_{\mathrm{ass}}(x,x,y)\,\delta_{m+n,-1}\,\mathrm{id}.
```


The indices here are in the same coset on both labels since $`b_D(x,x)=0`$. The two choices above are $`(0,-1)`$ and $`(-1/2,-1/2)`$ in VOA notation. No simultaneous choice of associator equal to one is needed.

**Precedent.** The exclusion of a subgroup of order eight consisting entirely of 2A involutions in the *known* Monster is classical. See [Höhn, Lam and Yamauchi, Lemma 3.9 and Remark 3.10](https://www.math.k-state.edu/~gerald/papers/e7revision.pdf#page=18). The issue here is to rule out seven half-weight twists in an *unknown* theory, before identifying its group.

## Where 276 is visible in the Leech lattice

The elementary count is $`300+98280-98304=276`$. There is a way of organizing the cancellation so that it happens separately for every binary label. It also exhibits many different Leech signs at once.

Choose an isometry $`J`$ of the Leech lattice $`\Lambda`$ with $`J^2=-1`$. For example, label the Golay coordinates by the projective line over $`\mathbb F_{23}`$. The permutation $`x\mapsto-1/x`$ preserves the extended quadratic-residue code and interchanges the dodecad of nonzero squares together with infinity and its complement. Follow the permutation by changing signs on the dodecad. These are Leech isometries and the square changes every sign. The finite check (additional notebook, check.py) verifies the code assertions directly.

Set $`L=(1+J)\Lambda`$. It contains $`2\Lambda`$, has index $`2^{12}`$, and has minimum squared norm eight, since $`1+J`$ doubles squared lengths. Each shortest line of $`\Lambda`$ belongs to one nonzero coset of $`L`$. If two distinct lines belong to the same coset, both the sum and the difference of their representatives lie in $`L`$. Both have squared length at least eight. The parallelogram law forces equality, hence perpendicularity. But


```math
98280=(4096-1)\cdot24.
```


Each nonzero coset must therefore give a full orthogonal frame. This is the [frame decomposition described by Henry Cohn, crediting Noam Elkies](https://mathoverflow.net/questions/18568/leech-lattice-decomposition).

Now let $`z`$ be the Leech grading sign. The extraspecial group $`Q`$ of order $`2^{25}`$ in its centralizer is the finite Heisenberg group of $`\Lambda/2\Lambda`$. Squares are given by half the lattice norm modulo two, commutators by the pairing, and the center is $`\langle z\rangle`$. See the lattice construction in [Frenkel, Lepowsky and Meurman](https://portal.research.lu.se/en/publications/vertex-operator-algebras-and-the-monster/) and [Carnahan, §4](https://arxiv.org/pdf/2206.15391#page=17).

The subspace $`L/2\Lambda`$ is totally singular of dimension twelve. Its inverse image $`A`$ in $`Q`$ is elementary abelian of order $`8192`$. Split off the center by choosing a complement $`P`$. The characters of $`P`$ identify with $`\Lambda/L`$ by the pairing. Compare the two halves of $`B`$ under $`P`$.

| Character of $`P`$ | Even under $`z`$ | Odd under $`z`$ |
|:--|--:|--:|
| Trivial | 300 oscillator quadratics | 24 |
| Each of the 4095 others | 24 shortest lines in one frame | 24 |

On the even side this is the lattice sign action. On the odd side a state is a first half-oscillator on one of the 4096 twisted ground states. The latter restrict to the regular representation of $`P`$. Indeed every noncentral element of $`Q`$ is conjugate to its product with $`z`$ and so has trace zero on the ground representation, where $`z`$ acts as minus one.

Every nontrivial character cancels in the trace of $`z`$. The trivial character leaves just


```math
300-24=\binom{24}{2}=276.
```


More precisely, as an $`A`$-representation,


```math
B\big|_A\ \cong\ 276\,\mathbf1\ \oplus\ 24\,\mathbb C[A].
```


Every one of the **8,191 nonidentity elements** has trace 276 and recovers Leech. This is one commuting family, with no assertion of maximality. The construction depends on choices. The numerical binomial coefficient does not identify a canonical exterior-square representation of the full group.

## The remaining question

The proof would be unconditional if we could force three independent commuting involutions. A hypothetical alternative to Moonshine must have 2-rank at most two. This includes the possibility of no involution at all. A trace identity evaluated on an assumed symmetry cannot exclude that case.

The search notes (additional notebook, Search.html) give a different attack, starting from the cubic product without assuming any automorphisms. They include an explicit obstruction to one tempting proof. See the independent AI reviews of the [Ising proof](Ising-referee-private.md), trace calculation (additional notebook, Trace-referee-private.md) and rank argument (additional notebook, Trace-rank-referee-private.md). The separate reconstruction note (additional notebook, Removing-symmetry-private.md) also gives a weaker bound using only modular comparisons and explains where that method stops.
