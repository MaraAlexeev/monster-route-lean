# From 59 to the Monster

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

*Private classical argument for expert review.*

The first interesting coefficient of the modular function $`j-744`$ is 196884. One dimension belongs to the stress vector. The rest factors as


```math
196883=47\cdot59\cdot71.
```


Why pay attention to the middle prime? The squares modulo 59 form a group of order 29. In turn, modulo 29, minus one is a square. The multiplication of twisted states gives a way to turn those two facts of arithmetic into actual symmetries.

**Proposed recognition theorem.** Let $`V`$ be a strongly rational holomorphic complex vertex operator algebra of CFT type, of central charge 24, with $`V_1=0`$. If $`V`$ has an automorphism of order **59**, then $`V`$ is isomorphic to the Moonshine module. It follows that its full automorphism group is the Monster by the [classical identification](https://arxiv.org/abs/2508.01037). No assumption about the twisted weights, rationality of the character values or a positive real form is required.

<!-- CHAIN -->

This gives a reason for the Monster to appear **if** the symmetries act irreducibly on the space of dimension 196883. The degree of an irreducible complex representation of a finite group divides its order. Cauchy's theorem then supplies 59. The [finite-table argument](Finiteness.md) gives finiteness of the group and shows that every symmetry of the multiplication table extends. What still eludes us is why multiplication should force irreducibility, or supply 59 some other way.

## The proof in outline

A cyclic symmetry lets us organize the states and their twists in a square. The two coordinates record the twist and the charge. The original theory occupies one axis. The orbifold occupies the other.

For the primes we need, a modular residue leaves just two possibilities. Either the second axis acquires 24 currents, or each nonzero row has one distinguished line just below weight one. At 59 and 29 the first possibility is impossible. The 24 currents would give the Leech lattice, and a lattice symmetry of either prime order needs more than 24 dimensions.

The distinguished lines supply reflections. Reflecting twice returns us to the original axis and raises its symmetry to a square power. At 59 this gives a symmetry of order 29. At 29 we can choose two commuting reflections whose product inverts the generator. Their product gives an involution of the original theory.

Now apply the same modular alternative at two. If the involution gives a distinguished line, it comes from an Ising vector. But then two Ising symmetries would have product of order 29, which the multiplication rules for two Ising vectors forbid. The involution must therefore give the 24 currents. Reversing lattice inversion gives Moonshine.

## 1. Why a square of labels is available

Write $`p`$ for one of $`59,29,2`$, $`g`$ for a symmetry of that order, $`U=V^{\langle g\rangle}`$ and $`t=p^2\rho_g\bmod p`$ for its cyclic type. We need $`t=0`$. Here is a joint proof, including the prime two. The only modular inputs are [EMS, §5, especially Theorem 5.13](https://arxiv.org/pdf/1507.08142#page=18) and [Möller's nonnegativity theorem](https://arxiv.org/pdf/1803.03702#page=3).

In a split square of side $`N`$, a cell $`(a,j)`$ has weight residue $`aj/N`$. Write $`C_{aj}`$ for its character, using $`q^{L_0-1}`$ throughout. The square has the negative Fourier inversion law for the polar pairing of this quadratic form. In particular, for $`\zeta=e^{2\pi i/N}`$ the functions


```math
T_{ab}=\sum_j\zeta^{bj} C_{aj}
```


transform by $`(a,b)\mapsto(b,-a)`$ and $`(a,b)\mapsto(a,b+a)`$ under modular inversion and translation. This is finite Fourier inversion. The opposite cells have equal dimensions at each weight by duality. Type zero gives this square directly with $`N=p`$.

If $`t\ne0`$, take $`N=p^2`$ instead and choose $`1\le t<p`$. In the square put $`K=\langle(p,-pt)\rangle`$. The quotient $`K^\perp/K`$ is precisely the EMS label group with its quadratic form. Indeed $`x=(1,t)`$ and $`y=(0,p)`$ generate modulo $`K`$, with


```math
py=0,\quad px=2ty,\quad q_D(x)=t/p^2,\quad q_D(y)=0,\quad b_D(x,y)=1/p.
```


Here $`y`$ generates the ordinary row. Put each character on its entire fiber and put zero off $`K^\perp`$, where the support condition is $`j=ta\bmod p`$. The split transformation laws still hold. The Fourier sum over a fiber vanishes off $`K^\perp`$ and otherwise gives $`p`$ times the quotient pairing phase, converting $`1/N`$ to $`1/p`$. In particular this construction does not divide by two.

## 2. One modular residue

For every unit $`r`$ modulo $`N`$, sum over nonzero pairs $`(a,b)`$ the functions


```math
T_{ab}(\tau)\,
       \frac{\wp(r(a\tau+b)/N;\tau)}{(2\pi i)^2}.
```


The torsion values transform with the same permutations and weight two. No selected torsion point is zero in the elliptic curve. Thus the sum is holomorphic in the upper half-plane, meromorphic at the cusp and of weight two for the full modular group. Its constant coefficient vanishes by the residue theorem.

Here are the contributions. With $`x=e^{2\pi iz}`$ use the [elliptic expansion](https://dlmf.nist.gov/23.8#E1)


```math
\frac{\wp(z;\tau)}{(2\pi i)^2}=\frac1{12}+\frac{x}{(1-x)^2}
    +\sum_{m,d\ge1}d q^{md}(x^d+x^{-d}-2).
```


Row zero contributes $`-2N`$ from its vacuum, by summing $`\zeta^{rb}+\zeta^{-rb}-2`$ over $`b\ne0`$. There are no currents in that row. For $`a\ne0`$ write $`u_a`$ for the least positive residue of $`ra`$. Use $`x=q^{u_a/N}\zeta^{rb}`$ by periodicity. The positive powers $`d x^d`$ select column $`-rd`$ upon summing over $`b`$. The terms $`d(q/x)^d`$ give the same total by negating the labels, even when the two powers coincide. Terms beyond the two indicated geometric series and the scalar correction cannot contribute, by nonnegativity of weights.

Let $`c(a,j;k)`$ denote the multiplicity at weight $`1-k/N`$. After division by $`2N`$ the positive contributions just described are


```math
L_r=\sum_{a\ne0}\ \sum_{1\le d u_a\le N}
                    d\,c(a,-rd;d u_a).
```


The only other terms to consider are the constant $`1/12`$ and $`-2q`$.

**Nonzero type is impossible here.** Only rows divisible by $`p`$ can have integral weights, and those cells are ordinary, so no cell has currents. The repeated copies of the vacuum are precisely $`K`$. None in a nonzero row is in column zero, so $`-2q`$ contributes nothing after the sum over $`b`$. We have $`L_r=1`$.

A nonzero row divisible by $`p`$ could contribute only at $`d u_a=N`$, forcing $`p\mid d`$, too costly. At two this already gives a contradiction. With $`N=4,t=1,r=1`$ the vacuum in cell $`(2,2)`$ contributes at $`d=2`$.

For odd $`p`$, choose any unit $`a`$ and set $`r=a^{-1}`$. Every possible pole in that row of depth $`k/N`$ is in column $`-k/a`$, so contributes its multiplicity times $`k`$. Hence only $`k=1`$ can occur. Returning to arbitrary $`r`$, we must have $`d=u_a=1`$ and a nonzero cell at $`(a,-1/a)`$ for every unit $`a`$. The support rule requires $`ta^2=-1\bmod p`$ for all units. Taking $`a=1,2`$ would force $`p=3`$. This proves type zero for all three primes.

**Type zero gives the alternative.** We now have $`N=p`$. In nonzero row $`a`$ let $`z_a,w_a`$ be its dimensions at weights zero and one. Both are in column zero. Put $`Z=\sum z_a`$ and $`W=\sum w_a`$. The constant and $`-2q`$ give $`W/24`$ and $`-Z`$. The terms of $`L_r`$ at $`d u_a=p`$ give $`p z_{1/r}`$. Thus


```math
1=\sum_{a\ne0}\sum_{1\le d u_a<p}d\,c(a,-rd;d u_a)
                      +p z_{1/r}-Z+W/24 .
```


If any $`z_a`$ is positive, take $`1/r`$ maximizing it. Then $`p z_{1/r}-Z\ge z_{1/r}\ge1`$. Equality forces every $`z_a=1`$ and $`W=0`$. Varying $`r`$ and using $`r=a^{-1}`$ eliminates every intermediate pole. Every nonzero pair trace now has the same principal part as the ordinary character. Thus $`T_{01}`$ minus that character is holomorphic at every cusp of $`\Gamma(p)`$, hence constant and then zero. This makes $`g`$ trivial on every grade, a contradiction.

So $`Z=0`$. The [cyclic extension and its reversal](https://arxiv.org/pdf/1507.08142#page=20) now apply with strict positivity. The second axis has $`W`$ currents. The displayed equation gives either $`W=24`$ or $`W=0`$. In the latter case the same unit-row argument gives a unique line at weight $`1-1/p`$ in each nonzero row $`a`$, in cell $`(a,-a^{-1})`$, with no other weight below one.

If $`W=24`$, the orbifold is the Leech theory by [Dong and Mason](https://arxiv.org/abs/math/0203005). Its dual symmetry fixes no current. On the weight-one Cartan it preserves the lattice, since the lattice is the set of charges. A fixed-point-free prime-order lattice action has dimension divisible by $`p-1`$, by the cyclotomic polynomial. This rules out 59 and 29. At two the action must be negation. Its lift is unique up to conjugacy by lattice characters, since they have square roots. Cyclic reversal then gives the Moonshine construction.

## 3. From 59 to 29

Here is how a line below weight one supplies a reflection. Use a rank-one even lattice of squared length $`2p`$. Its modules are indexed by charge modulo $`2p`$, and exact charge $`m`$ costs weight $`m^2/(4p)`$ at the oscillator bottom. In the product with $`U`$ extend by the subgroup generated by


```math
D=(a,-a^{-1};2).
```


It is isotropic, so [EMS, Theorem 4.2](https://arxiv.org/pdf/1507.08142#page=11) gives the simple current extension. The distinguished line and its opposite become currents at charges $`2,-2`$. Their invariant pairing is nonzero, so their bracket is a nonzero Cartan multiple. Normalize to an $`\mathfrak{sl}_2`$ triple. The Weyl representative reverses charge and preserves $`U`$, the charge-zero oscillator highest space. It preserves its stress vector by subtracting the lattice stress.

Read its action on labels in the extension module for the orthogonal coset $`(a,0;1)+\langle D\rangle`$. The highest spaces at exact charges $`1,-1`$ have labels $`(a,0)`$ and $`(0,a^{-1})`$. The Weyl operator on this module intertwines the induced action on $`U`$ by the zero-mode commutator. Since the square of the Weyl operator is Cartan parity and is trivial on $`U`$, the two labels are exchanged. They form a basis, so the label action is


```math
R_a(i,j)=(a^2j,a^{-2}i).
```


Consequently $`R_aR_1`$ preserves the original axis. Its implementing automorphism on $`U`$ lifts to $`V`$. Indeed on the cyclic axis the nonzero products have one-dimensional intertwiner spaces. Comparing transported products gives a normalized scalar two-cocycle by associativity. It splits since the group is cyclic and complex scalars have roots.

The lift normalizes $`\langle g\rangle`$ and acts by the square power $`a^2`$, up to inversion of the convention. At $`p=59`$, take $`a=2`$. Indeed $`4`$ is nonidentity in the square subgroup of prime order 29. This conjugation has order 29. The full group is finite by [rigidity](Local-algebra-next.md) and [generation](Orbifold-next.md), so it contains an element of order 29.

There is a short way to obtain 29 even without the finite-table argument. $`C_2`$-cofiniteness gives finite generation, so the automorphism group is [linear algebraic](https://arxiv.org/abs/math/0106051). The Zariski closure of the cyclic group generated by the lift is commutative, normalizes $`\langle g\rangle`$ and maps onto the same order-29 conjugation group. If the lift has order $`m`$ modulo the identity component, then $`29`$ divides $`m`$. Its $`m`$th power has an $`m`$th root in that component, since a connected commutative complex linear algebraic group is a product of a torus and a vector group. Divide the lift by this root to obtain an element of exact order $`m`$. Its $`(m/29)`$th power has order 29.

## 4. From 29 to an involution

Write $`g`$ now for that element. Since $`12^2=-1\bmod29`$, the preceding formula with $`a=12`$ would give inversion. We need the inverting map itself to have order two. Its permutation of labels alone would leave this in doubt.

Use **both lattice lines at once**. Extend by the two orthogonal isotropic labels


```math
(1,-1;2,0),\qquad (12,12;0,2).
```


Their two current triples commute. A mixed root bracket would require a state of weight $`1-2/29`$ in a nonzero row $`\pm1\pm12`$. The residue has excluded such states. Cross Cartan brackets vanish by the charges and orthogonality.

Multiply the two commuting Weyl representatives. On $`U`$ this product squares to one by Cartan parity. It negates both charges. The oscillator highest space at exact charges $`(2m,2n)`$ carries label $`(m+12n,-m+12n)`$. These run through the entire grid since 24 is invertible modulo 29. Thus the base action negates every label.

Lift to $`s`$ on the original axis as before. Then $`sgs^{-1}=g^{-1}`$. Its square fixes $`U`$ pointwise and so is a power of $`g`$, since such maps act by characters on the simple summands. But $`s^2`$ commutes with $`s`$. The only power fixed by inversion is the identity. We have obtained an actual involution.

## 5. Why the involution must give Leech

Apply the prime alternative to $`s`$. The 24-current case finishes the proof. In the other case the distinguished line has weight $`1/2`$.

Dress that line by the norm-four lattice as above. The current triple now generates the simple affine $`\mathfrak{sl}_2`$ at level two by [integrability](https://arxiv.org/abs/math/0601569). Subtract its Cartan stress vector from the Sugawara vector. This gives an Ising vector in $`U=V^s`$, since the simple integrable affine vacuum theory is unitary and the difference has central charge $`1/2`$. No real form on $`V`$ is required.

We can read its Ising sign directly on both ordinary summands. By [regularity of the simple integrable affine algebra](https://arxiv.org/abs/q-alg/9508018), restriction to that algebra decomposes into integrables. Their labels $`l=0,1,2`$ give Cartan charges of parity $`l`$ and Sugawara weights congruent to $`l(l+2)/16`$ modulo one.

* At exact charge zero, the oscillator highest space is $`U`$. Only even labels occur, so the Ising energies have residues zero or one half. The sign is positive.
* In the same orthogonal coset module used in §3, now with $`a=1`$ and $`p=2`$, the exact charge $`-1`$ highest space is the other ordinary summand, of label $`(0,1)`$. Only affine label 1 occurs. Subtract the Cartan energy from the Sugawara energy to obtain $`3/16-1/8=1/16`$ modulo one. This is precisely the negative Ising sign.

Thus the involution $`s`$ is the Ising sign on all of $`V`$.

Now $`s`$ and $`sg`$ are conjugate involutions. Both are Ising signs. Their product is $`g`$. By the [characteristic-zero theorem on two primitive axes](https://arxiv.org/pdf/2101.10315), Theorem 1.5, their two axes generate one of the Norton–Sakuma algebras. Indeed dividing the weight-two product by two makes the axes idempotents. Off the axis, its perpendicular in weight two consists of Virasoro tops because positive modes land in weight one, pair with the axis, or lower too far. The eigenvalues there are therefore among $`0,1/4,1/32`$. This gives primitivity. Ising fusion gives the required multiplication rules and the sign, also on the generated subalgebra since the spectral projections are polynomials in multiplication. For the zero eigenspace times itself, invariance of the form rules out an axis component. The product of the signs **on that algebra** has order at most six. Since 29 is prime, $`g`$ acts trivially there. In particular it fixes the first axis and therefore commutes with its sign on all of $`V`$. This contradicts inversion.

Only the Leech case remains. This proves the proposed theorem.

The argument incorporates the prime calculation review (additional notebook, Review-primes.html) and the independent review of the chain (additional notebook, Review-chain.html). The latter suggested reading the Ising sign in the same coset module.

## What is still missing

By [reconstruction](Orbifold-next.md) it is enough to find the symmetry in the weight-two table. The theorem proves neither that every candidate admits 59 nor that every abstract solution of the low trace equations is a vertex operator algebra. See the independent group argument and the equivalent diagram test (additional notebook, Three-primes.html). We have verified the multiplication test through eighteen vertices (additional notebook, Open-diagrams.html). Its unrestricted form is the outstanding step. The two proofs of recognition from irreducibility have different inputs. This one avoids the classification of finite simple groups of small 2-rank.
