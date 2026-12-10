# Counting the symmetries that change the Leech construction

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

[Introduction](WhyNow.md) · [How to construct one such symmetry](LeechReason.md)

The inversion construction divides Moonshine into a retained subspace and an added subspace. Let $`z`$ act by $`+1`$ on the first and $`-1`$ on the second. We count how many different conjugates $`gzg^{-1}`$ can occur. Each specifies a possible image of the original division.

## The short answer

The subgroup preserving one division has about $`1.40\times10^{26}`$ elements. For every possible image there are exactly that many symmetries taking the original division to it. This is the orbit–stabilizer formula.

To bound the number of images, choose a Leech frame. Here a frame means 24 perpendicular lines represented by 48 vectors of squared length eight, all congruent modulo twice the lattice. Each frame gives two more images. There are over eight million frames.

Now apply the construction a second time. Two different sequences might have the same endpoint. For the pairs counted below we can recover the intermediate sign by squaring the product of the two endpoint signs. This gives a lower bound without double counting.

**Already these two steps give more than 137 trillion images, hence more than $`10^{40}`$ symmetries.** The exact count at the end uses an additional enumeration by Höhn and Seysen.

The [triality proof](LeechReason.md) constructs the change of division by rotation. Here we derive it independently from the trace of an involution. For another arrangement of commuting signs see the calculation with three sets of eight coordinates (additional notebook, Duel-geometry.md).

## What survives with a presentation fixed

Write $`X=V_\Lambda^+\oplus T`$ for the inversion orbifold of the Leech theory over $`\mathbb C`$. Here $`T`$ is the integral part of the twisted module. The original currents are odd under inversion. The twisted module starts at $`24/16=3/2`$, so $`T`$ starts at two. Hence $`X_1=0`$. Write $`z`$ for the sign that negates just $`T`$, and $`G=\operatorname{Aut}X`$. Count presentations as the conjugates of $`z`$. They have distinct fixed subalgebras. The complement to each fixed algebra is its orthogonal complement for the invariant form, so the fixed algebra determines the sign.

Use the local result of [Carnahan, Lemma 3.39 and Theorem 4.4](https://arxiv.org/pdf/2206.15391#page=15), together with [Conway's lattice calculation](https://doi.org/10.1112/blms/1.1.79). No assertion about moving $`z`$ is needed from these sources.

* A lattice character commuting with inversion equals its inverse. This leaves $`2^{24}`$ characters. The lattice isometries survive modulo $`\pm1`$. These account for all symmetries of $`V_\Lambda^+`$. Its four simple modules have distinct lowest weights $`0,1,3/2,2`$, so a symmetry must preserve the module extending back to $`V_\Lambda`$ and lifts there.
* Each such symmetry has two lifts to $`X`$, differing by $`z`$. Again the extending module is distinguished. Its square product spans a single intertwining line, so any nonzero discrepancy is removed by rescaling with a square root. Thus
  

```math
|C_G(z)|=2\cdot 2^{24}\cdot |O(\Lambda)|/2
     =139\,511\,839\,126\,336\,328\,171\,520\,000.
```


  The loss of inversion and gain of the new sign cancel numerically. The group law changes.
* In fact the lifted signs form the extraspecial group $`Q_z`$ with center $`\langle z\rangle`$. Put $`D=\Lambda/2\Lambda`$, $`q(a)=a^2/2\bmod 2`$, $`b(a,c)=(a,c)\bmod2`$. Unimodularity makes $`b`$ nondegenerate. For either lift $`t_a`$ of $`\chi_a(v)=(-1)^{(a,v)}`$,
  

```math
t_a^2=z^{q(a)},\qquad [t_a,t_c]=z^{b(a,c)}.
```


  This is the lattice double cover acting on the twisted ground space. The $`4096`$ ground states realize the irreducible action of this finite group with nontrivial central sign.

The following proof uses the local group law, cyclic orbifolding, and recognition of the **Leech theory from abelian currents at charge 24**. It needs no finite simple group recognition.

## Why every frame gives two new presentations

A frame class $`a`$ in $`D`$ has minimum squared norm eight. Its 48 shortest representatives are the signed vectors of a coordinate frame. Here is a quick count. The ordinary Leech theta series $`E_4^3-720\Delta`$ gives $`196560`$ vectors of norm four and $`398034000`$ of norm eight, using squared norms throughout. Distinct nonopposite representatives $`u,v`$ of the same class have $`(u\pm v)/2`$ in the lattice, both of norm at least four. By the parallelogram identity, among those two shells this is possible only for two perpendicular norm-eight vectors. Both shells give singular labels. Their number of distinct labels is at least


```math
98280+398034000/48=8\,390\,655,
```


already the maximum number of nonzero singular vectors in a nondegenerate binary quadratic space of dimension 24. Equality proves the frame assertion, gives exactly $`8\,292\,375`$ frames, and exhausts the nonzero singular labels. For the classical lattice description see also [Lam–Shimakura, §4](https://arxiv.org/pdf/0810.5395#page=9).

The same frames explain the size already inherited from the lattice. In Conway's Golay coordinates, $`O(\Lambda)`$ is transitive on frames. A frame stabilizer consists of coordinate sign changes from the binary Golay code and coordinate permutations preserving the code. Thus


```math
|O(\Lambda)|=8\,292\,375\cdot 2^{12}\cdot |M_{24}|,
\qquad |M_{24}|=244\,823\,040.
```


These coordinate sign changes are lattice isometries. The $`2^{24}`$ signs counted earlier act on momentum states while leaving their lattice labels in place.

Take either lift $`t=t_a`$ of a frame class. It is an involution. Its graded trace on $`T`$ vanishes because some $`t_c`$ conjugates $`t`$ to $`zt`$. We therefore know its whole graded trace just by projecting the original lattice theory onto inversion invariants. With the usual shift by $`-1`$, it is


```math
F_t(\tau)=\frac12\left[
\frac{\sum_{v\in\Lambda}(-1)^{(a,v)}e^{\pi i\tau v^2}}{\eta(\tau)^{24}}
+\left(\frac{\eta(\tau)}{\eta(2\tau)}\right)^{24}\right].
```


The second term inside the brackets comes from inversion composed with the sign. Only momentum zero contributes, with each oscillator negated.

Changing the two periods exchanges inserting a sign with twisting by it. More precisely, by [twisted modular covariance, as in EMS §5](https://arxiv.org/pdf/1507.08142#page=12), $`F_t(-1/\tau)`$ is the character of the unique $`t`$-twisted module up to a nonzero constant. Poisson summation and eta inversion give


```math
F_t(-1/\tau)=\frac12\left[
\frac{\Theta_{\Lambda+a/2}(\tau)}{\eta(\tau)^{24}}
+2^{12}\left(\frac{\eta(\tau)}{\eta(\tau/2)}\right)^{24}\right].
```


The first numerator starts with 48 vectors of norm two. The second term starts at exponent $`1/2`$. Hence the transformed trace starts with the constant $`24`$, and the twisted bottom weight is **one**. This already gives positivity and type zero for the involution. The normalization in [EMS, Theorem 5.16 and the discussion following it](https://arxiv.org/pdf/1507.08142#page=20) then gives scalar one. Even nonvanishing alone at weight one suffices here.

Orbifold $`X`$ by $`t`$. All currents in the new holomorphic theory come from the added half because $`X_1=0`$. Their brackets are even and must vanish. By [Dong–Mason, Theorem 3](https://arxiv.org/pdf/math/0203005#page=3) the new theory is Leech. The reverse sign negates all currents, hence acts as lattice inversion up to a lattice character. Conjugation by a square root of that character removes it.

Reversing the orbifold now identifies **the pair** $`(X,t)`$ with $`(X,z)`$. Indeed the fixed algebras match, and the integral twisted summands match under this identification. Their extension products agree after rescaling the odd summand, by the same single-line argument as before. See [EMS on reversal](https://arxiv.org/pdf/1507.08142#page=21) and [Shimakura, Proposition 1.5](https://arxiv.org/pdf/1009.4752#page=7). Thus the equivalence is an actual symmetry moving the marked sign.

This also distinguishes the two kinds of noncentral involutions in $`Q_z`$. A shortest-vector class would yield a shifted vector of norm one and twisted bottom $`1/2`$. The $`z`$-twisted bottom is one, from the original Leech currents. Hence precisely the frame lifts are conjugate to $`z`$ among the noncentral elements of $`Q_z`$.

## A count with no duplicated endpoints

For finiteness, used in this count, follow [Carnahan, Theorem 4.7](https://arxiv.org/pdf/2206.15391#page=18). The automorphism group is algebraic by finite graded generation. Each of $`z,t,zt`$ acts as minus identity on its Lie algebra since their centralizers are finite. Two multiply to the third, forcing that Lie algebra to vanish.

At any conjugate $`y`$ use its corresponding group $`Q_y`$, well defined by transport since $`Q_z`$ is normal in $`C_G(z)`$. Call its frame lifts neighbors. We count at the middle of a two-step path to avoid even needing symmetry of the neighbor relation.

Fix any middle $`y`$ and count ordered pairs $`u,w`$ of its neighbors with odd mutual pairing in $`Q_y/\langle y\rangle`$. There are


```math
D_0=2\cdot8\,292\,375=16\,584\,750
```


choices of $`u`$. For each $`u`$ there are exactly $`2^{22}`$ singular classes pairing oddly with its label. On the affine hyperplane of odd pairing, adding the label of $`u`$ toggles the quadratic value. Of those singular classes, exactly $`49152`$ are shortest-vector classes. Indeed, $`u`$ is conjugate to $`y`$, so its trace on weight two is


```math
(300+98280)-98304=276.
```


Here $`98304=24\cdot4096`$ comes from the first half-oscillators on the twisted ground space. The twisted part contributes zero to the $`u`$-trace. On the old part the 300 quadratic oscillators are fixed, and the 98280 shortest lines contribute their lattice signs. Exactly $`49152`$ must be negative. Thus there are


```math
D_1=2(2^{22}-49152)=8\,290\,304
```


choices of $`w`$.

Now $`(uw)^2=y`$. This recovers the middle from the endpoints alone. If $`P`$ is the number of presentations, there are $`P D_0D_1`$ distinct ordered **noncommuting** pairs of presentations. Transitivity on presentations gives $`D_0D_1`$ such pairs starting at each fixed endpoint. From that endpoint undo the first change to reach the middle, then make the second change. No symmetry of directed adjacency is required. The $`P`$ diagonal pairs and the $`P D_0`$ directed neighbor pairs all commute and are distinct. Thus


```math
P\ge 1+D_0+D_0D_1=137\,492\,635\,848\,751,
\qquad |G|=|C_G(z)|P>1.918\times10^{40}.
```

## Even simplicity follows locally

Use the local normal subgroup list $`1,\langle z\rangle,Q_z,C_G(z)`$ from [Carnahan, Lemma 4.5](https://arxiv.org/pdf/2206.15391#page=17), which uses simplicity of $`\mathrm{Co}_1`$ and irreducibility of the binary Leech module. For $`N\triangleleft G`$ consider $`N\cap C_G(z)`$.

* If trivial, each of $`z,t,zt`$ acts fixed-point-freely on $`N`$ away from the identity. Each acts by inversion since $`n\mapsto n^{-1}tnt`$ is injective, hence onto, and its values are inverted by $`t`$. Their product relation gives $`N=1`$.
* Otherwise $`N`$ contains all presentations. Their commuting pairs already exclude intersection $`\langle z\rangle`$.
* To exclude $`Q_z`$, work **inside $`Q_z`$** and take a neighbor $`t`$. Among the frame labels, $`8\,292\,375-4\,145\,152`$ pair evenly with its label. This exceeds $`2^{12}`$, the maximum size of a totally isotropic subspace for $`b`$. Two of these labels pair oddly with each other. Their lifts are in $`N\cap C_G(t)`$, and their commutator is $`z`$. But if $`N\cap C_G(z)=Q_z`$, then $`N\cap C_G(t)=Q_t`$, where every commutator lies in $`\langle t\rangle`$. Impossible.
* Thus $`C_G(z)\le N`$. A Sylow 2-subgroup $`S`$ there contains $`Q_z`$, and $`Z(S)=\langle z\rangle`$ by the faithful action of $`\mathrm{Co}_1`$ on $`Q_z/\langle z\rangle`$ and the extraspecial law. Hence $`N_G(S)\le C_G(z)`$. By the normalizer condition in finite 2-groups, $`S`$ is Sylow in $`G`$ and $`N`$. Sylow conjugacy in $`N`$ gives $`G=N N_G(S)=N`$.

The first and last steps follow [Carnahan, §§4.3–4.4](https://arxiv.org/pdf/2206.15391#page=18). Counting the commuting frame lifts substitutes for an explicit transformation moving an element out of the extraspecial group.

**How many new symmetries did we need to put in by hand?** Once the local calculation is available, a single symmetry taking $`z`$ to any one frame lift suffices for both the bound and simplicity. In the subgroup generated by that symmetry and $`C_G(z)`$, all frame lifts still occur by Conway's transitivity on frames and the commutator formula. The centralizer at each presentation in this smaller orbit is still the full one. Repeat both proofs verbatim there. This establishes a lower bound for what one extra change generates. Equality with the entire group would need an additional argument.

## Where the other orders of magnitude come from

There is an exact geometric answer if one admits [Höhn–Seysen's finite orbit counts, Propositions 3.1, 4.1 and Theorems 5.1, 5.7](https://arxiv.org/pdf/2508.01037). Start with a shortest Leech line in one presentation. It supplies a pair of axes (special weight-two vectors), whose associated involutions multiply to the marked sign. Order the pair. Count its orbit in two ways.

* In a given presentation there are $`2\cdot98280=196560`$ such markings. Indeed the sign centralizer acts transitively on the lines and interchanges the two lifts. Conversely any image pair giving that same sign came from its centralizer.
* There are $`97\,239\,461\,142\,009\,186\,000`$ possible first axes. With one fixed, there are $`11\,707\,448\,673\,375`$ possible partners in this particular ordered-pair orbit. These are the two substantial external enumerations. We count the stabilizer orbit of the chosen partner. This avoids needing any classification of perpendicular pairs.

Consequently


```math
P=\frac{97\,239\,461\,142\,009\,186\,000
  \cdot11\,707\,448\,673\,375}{196560}
=5\,791\,748\,068\,511\,982\,636\,944\,259\,375.
```


Multiplying by the presentation stabilizer gives $`8.0801742479\ldots\times10^{53}`$. More than half the decimal logarithm of the group order comes from the freedom to move the presentation.

The two-change bound and simplicity stand independently of these enumerations. To identify this simple group with an independently specified Monster one can invoke a finite-group characterization, as discussed by [Griess–Lam](https://arxiv.org/pdf/1103.1414#page=2), or compare explicit constructions. The orbit count provides the order without deducing it from an abstract uniqueness theorem. Its use here includes Höhn–Seysen's identification of the full automorphism group, beyond their enumeration for the generated group.

## Two controls

**Just removing currents can leave almost nothing.** For the rank-one lattice generated by a vector of squared norm ten, inversion kills the single current and the fixed theory has automorphism group of order two by [Dong–Griess, Theorem 3.1](https://arxiv.org/pdf/q-alg/9710017#page=9). This control stops at the fixed theory.

**Even a full holomorphic inversion orbifold can have just one presentation.** Take $`L=\Lambda\oplus\Lambda`$ and invert both factors at once. Again every current disappears. This time the twisted part starts at $`48/16=3`$. All weight-two states are old. They generate $`V_L^+`$, as checked below, so every symmetry preserves the old algebra and its orthogonal complement. The new sign is central. To check the weights directly, the inversion trace is $`(\eta(\tau)/\eta(2\tau))^{48}`$. Its modular transform starts at exponent one and has a nonzero term at $`3/2`$. Adding $`48/24`$ gives the two twisted bottoms. Thus the four modules start at $`0,1,3,7/2`$, so the same restriction and two-lift argument accounts for the entire group, of order $`2^{48}|O(L)|`$. It is enormous already, but the multiplier for changing presentation is exactly one.

Here is a verification of the generation claim. It works for any rootless even lattice of rank at least two generated by norm-four vectors, including this one by [Lam–Shimakura, Theorem 4.1 and following remarks](https://arxiv.org/pdf/0810.5395#page=9). Let $`B`$ be generated by weight two. In orthonormal oscillator coordinates $`h_i`$, it contains all cross fields $`:h_i h_j:`$ for $`i\ne j`$, and their independent derivatives on either factor by the separate rank-one translation operators, also available in $`B`$.

Consequently $`B`$ is stable under $`h_i(r)h_j(s)`$ for $`i\ne j`$. Indeed fix $`r+s`$ and take modes of $`:(\partial^k h_i) h_j:`$. Only finitely many index pairs act nontrivially on any given state, and the falling factorials in $`-r-1`$ interpolate any function on that finite set. For $`r,s\le0`$ even the same-index products preserve $`B`$. Choose $`j\ne i`$ and use


```math
[h_i(r)h_j(1),h_j(-1)h_i(s)]=h_i(r)h_i(s).
```


In particular all zero-mode quadratics are available. Their joint eigenvalues separate momentum pairs $`\{v,-v\}`$, so projection onto any such pair in a finite sum preserves $`B`$.

The invariant exponential sums for norm-four momenta lie in weight two. The product of two invariant sums has a nonzero leading term in the sum-momentum pair when both momenta and their sum are nonzero. Project to that pair to obtain its invariant sum. Iterating gives every momentum since the lattice is generated by the shortest shell. Paired creation operators supply all even oscillator descendants. For nonzero momentum, a creation operator paired with a zero mode nonzero on that momentum supplies the odd descendants with the required change of sign. This exhausts the invariants.

The contrast isolates a special feature of rank 24. The added states reach the first surviving nontrivial weight, and the frame calculation proves that the old part can actually move. Coincidence of weights alone would leave that last step unexplained.
